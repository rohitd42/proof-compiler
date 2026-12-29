//! Decides whether two functions behave the same.

use crate::compare::{Compared, whole};
use crate::exec::{Exec, Known, Outcome, Res, Setup, Unbounded, in_range};
use crate::float;
use crate::induct;
use crate::ir::*;
use crate::memory::{Access, Cell, Data, Kind, State, WRITABLE, aligned, valid_range, writes};
use crate::names;
use crate::replay::{self, Input, Native};
use crate::solver::ask;
use crate::sym::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use z3::ast::{Array, Ast, BV, Bool};
use z3::{Model, SatResult, Solver};

/// Second loop bound to try, in case it covers every input.
const DEEP_UNWIND: u32 = 65;
/// Pairs of accesses compared when enforcing non-overlap promises.
const MAX_PAIRS: usize = 40_000;

#[derive(Clone)]
pub struct Options {
    /// `None`: start small, then try a deeper bound.
    pub unwind: Option<u32>,
    pub timeout: Duration,
    pub ignore_undefined: bool,
    /// Assume no other thread touches the memory involved.
    pub single_thread: bool,
    /// Program used to run code natively; `None` skips confirmation.
    pub runner: Option<PathBuf>,
}

pub const DEFAULT_UNWIND: u32 = 8;
/// Loop bound for the first look, before trying induction.
const SHALLOW_UNWIND: u32 = 2;
/// Time for that first look.
const FIRST_LOOK: Duration = Duration::from_secs(2);
/// Extra time for a question that is almost always easy.
const SPARE: Duration = Duration::from_secs(1);
/// Longer limits than this are the same as none, and would overflow the clock.
const FOREVER: Duration = Duration::from_secs(365 * 24 * 60 * 60);

impl Default for Options {
    fn default() -> Self {
        Options { unwind: None, timeout: Duration::from_secs(30), ignore_undefined: false, single_thread: false, runner: None }
    }
}

/// Produces a shared library on demand; most checks never need one.
pub type Library<'a> = &'a (dyn Fn() -> Result<PathBuf, String> + Sync);

#[derive(Clone, Copy)]
pub struct Side<'a> {
    pub label: &'a str,
    pub module: &'a Module,
    pub function: &'a str,
    pub library: Option<Library<'a>>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Proved,
    ProvedUpTo(u32),
    Different(Counterexample),
    Unknown(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Counterexample {
    /// Argument name and value.
    pub inputs: Vec<(String, String)>,
    /// What each side does on these inputs.
    pub results: [String; 2],
    /// Exactly one side has undefined behaviour.
    pub undefined: bool,
    /// Why the result was not confirmed natively, if it was not.
    pub unconfirmed: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub verdict: Verdict,
    /// Restrictions on inputs that the signatures promise.
    pub assumptions: Vec<String>,
    /// Proven functions relied upon instead of being examined again.
    pub reused: BTreeSet<String>,
    /// Set when callers may rely on this proof instead of looking inside: neither
    /// function touches memory or makes a choice. Holds whether they are total.
    pub reusable: Option<bool>,
    /// Proven for any number of iterations, by induction.
    pub by_induction: bool,
    /// Why there is no proof beyond the bound.
    pub limit: Option<String>,
}

impl Report {
    fn unknown(why: impl Into<String>) -> Report {
        Report { verdict: Verdict::Unknown(why.into()), assumptions: vec![], reused: BTreeSet::new(), reusable: None, by_induction: false, limit: None }
    }
}

/// Functions proven equal so far, by each side's own name for them.
#[derive(Clone, Default)]
pub struct Proven {
    pub a: HashMap<String, Known>,
    pub b: HashMap<String, Known>,
}

pub fn check(a: Side, b: Side, proven: &Proven, opts: &Options) -> Report {
    let externals = &undefined_functions(a.module) & &undefined_functions(b.module);
    let globals = &changeable(a.module) & &changeable(b.module);
    let opts = &Options { timeout: opts.timeout.min(FOREVER), ..opts.clone() };
    let mut c = Checker { a, b, proven, opts, externals, globals, fresh: BTreeSet::new(), mentioned: Default::default(), alone: false, synced: std::cell::Cell::new(false), slow: std::cell::Cell::new(false), deadline: Instant::now() + opts.timeout };
    c.alone = opts.single_thread;
    let report = c.run();
    if c.alone || !c.synced.get() || matches!(report.verdict, Verdict::Proved) {
        return report;
    }
    // So far other threads could act at any atomic operation, which asks for the
    // same sequence of those on both sides. See what holds for one thread.
    c.alone = true;
    c.deadline = Instant::now() + opts.timeout;
    let second = c.run();
    match (&report.verdict, &second.verdict) {
        (_, Verdict::Different(_)) => second,
        (_, Verdict::Proved) => Report::unknown("equal for a single thread, but other threads might see a difference; --single-thread rules those out"),
        _ => report,
    }
}

impl Checker<'_> {
    fn run(&mut self) -> Report {
        self.fresh.clear();
        let mut report = self.attempt();
        // Between calls a variable can hold anything, and holds the same on both
        // sides as long as every function treats it the same. That needs a start.
        let used = self.mentioned.borrow().clone();
        if !matches!(report.verdict, Verdict::Proved | Verdict::ProvedUpTo(_)) {
            return report;
        }
        let (differ, unclear) = self.starting_values(&used);
        report.assumptions.extend(unclear.into_iter().map(|n| format!("{n} starts with the same contents on both sides")));
        if differ.is_empty() {
            return report;
        }
        self.fresh = differ;
        self.deadline = Instant::now() + self.opts.timeout;
        let first_call = self.attempt();
        let names = self.fresh.iter().cloned().collect::<Vec<_>>().join(", ");
        match first_call.verdict {
            Verdict::Proved => report,
            Verdict::Unknown(why) => Report::unknown(format!("equal, except that {names} may start with different values: {why}")),
            _ => first_call,
        }
    }

    /// Variables both sides define, but with different first values, and those
    /// where that is hard to tell.
    fn starting_values(&self, used: &BTreeSet<String>) -> (BTreeSet<String>, BTreeSet<String>) {
        let setups = self.setups(1, false);
        let bytes = |i: usize, name: &str| -> Option<Vec<Option<u8>>> {
            let m = [self.a.module, self.b.module][i];
            let (own, _) = m.globals.iter().find(|(n, g)| !g.constant && !g.external && m.plain_name(n) == name)?;
            let mut x = Exec::new(m, setups[i]);
            // Padding holds nothing, which any value agrees with.
            let byte = |c: Cell| match c.split() {
                Cell::Byte { undef, .. } if is_true(&undef) => Some(None),
                Cell::Byte { v, .. } => v.simplify().as_u64().map(|b| Some(b as u8)),
                _ => None,
            };
            Some(x.first_value(own).ok()?.into_iter().map(byte).collect::<Option<_>>().unwrap_or_default())
        };
        let (mut differ, mut unclear) = (BTreeSet::new(), BTreeSet::new());
        for name in self.globals.intersection(used) {
            let defined = |m: &Module| m.globals.iter().any(|(n, g)| !g.constant && !g.external && m.plain_name(n) == *name);
            if !defined(self.a.module) || !defined(self.b.module) {
                // One variable, defined in one place.
                continue;
            }
            match (bytes(0, name), bytes(1, name)) {
                (Some(x), Some(y)) if !x.is_empty() && x.len() == y.len() => {
                    if x.iter().zip(&y).any(|(x, y)| x.is_some() && y.is_some() && x != y) {
                        differ.insert(name.clone());
                    }
                }
                _ => {
                    unclear.insert(name.clone());
                }
            }
        }
        (differ, unclear)
    }

    fn attempt(&self) -> Report {
        let (c, opts) = (self, self.opts);
        // A shallow look finds most differences, and rules out claims about nothing.
        let wanted = opts.unwind.unwrap_or(DEFAULT_UNWIND);
        let shallow = wanted.min(SHALLOW_UNWIND);
        let (mut best, unbounded) = c.bounded(shallow, false, (opts.timeout / 6).min(FIRST_LOOK));
        if matches!(best.verdict, Verdict::Proved | Verdict::Different(_)) {
            return best;
        }
        let slow = c.slow.get();
        // Loops over a value's bits end within its width, so going deep covers them.
        let deep = |time| {
            let report = opts.unwind.is_none().then(|| c.bounded(DEEP_UNWIND, true, time).0);
            report.filter(|r| !matches!(r.verdict, Verdict::Unknown(_)))
        };
        // Against a function without loops that is likely the case.
        let one_sided = unbounded.iter().any(|u| !u.any()) && unbounded.iter().any(Unbounded::any);
        if one_sided && let Some(report) = deep(opts.timeout / 3) {
            return report;
        }
        let mut limit = None;
        if slow && unbounded.iter().any(Unbounded::any) || matches!(best.verdict, Verdict::ProvedUpTo(_)) {
            match c.by_induction(&unbounded) {
                Ok(r) => return r,
                Err(why) => limit = Some(why),
            }
        }
        // Whatever time is left goes into this then, not into looking deeper.
        if slow {
            best = c.bounded(shallow, false, opts.timeout).0;
        }
        if wanted > shallow && !c.slow.get() && !matches!(best.verdict, Verdict::Proved | Verdict::Different(_)) {
            let (report, _) = c.bounded(wanted, false, opts.timeout);
            match report.verdict {
                Verdict::Unknown(_) if matches!(best.verdict, Verdict::ProvedUpTo(_)) => {}
                _ => best = report,
            }
        }
        if matches!(best.verdict, Verdict::Proved | Verdict::Different(_)) {
            return best;
        }
        best.limit = limit;
        if opts.unwind.is_some() || matches!(best.verdict, Verdict::Unknown(_)) {
            return best;
        }
        deep(opts.timeout).unwrap_or(best)
    }
}

/// Variables that can change, by plain name. Streams the C library owns are left
/// out: they need not be declared by both sides.
fn changeable(m: &Module) -> BTreeSet<String> {
    let own = m.globals.iter().filter(|(_, g)| !g.constant).map(|(n, _)| m.plain_name(n));
    own.filter(|n| !names::is_stream(n)).collect()
}

fn undefined_functions(m: &Module) -> BTreeSet<String> {
    m.functions.values().filter(|f| f.blocks.is_empty()).map(|f| f.name.clone()).collect()
}

struct Checker<'a> {
    a: Side<'a>,
    b: Side<'a>,
    proven: &'a Proven,
    opts: &'a Options,
    /// Functions both sides call and neither defines.
    externals: BTreeSet<String>,
    globals: BTreeSet<String>,
    /// See `Setup::fresh`.
    fresh: BTreeSet<String>,
    /// Global variables that either function uses.
    mentioned: std::cell::RefCell<BTreeSet<String>>,
    /// Atomic operations count as events, as far as nothing else is assumed.
    alone: bool,
    synced: std::cell::Cell<bool>,
    /// The last bounded check ran out of time, though some input it covers has
    /// defined behaviour.
    slow: std::cell::Cell<bool>,
    deadline: Instant,
}

impl Checker<'_> {
    fn setups(&self, unwind: u32, exact_floats: bool) -> [Setup<'_>; 2] {
        let deadline = self.deadline;
        [&self.proven.a, &self.proven.b].map(|proven| Setup { unwind, proven, externals: &self.externals, globals: &self.globals, fresh: &self.fresh, alone: self.alone, deadline, exact_floats, opaque: false, summarize: None })
    }

    /// With `all_or_nothing`, stops early unless the bound covers every input.
    fn bounded(&self, unwind: u32, all_or_nothing: bool, time: Duration) -> (Report, [Unbounded; 2]) {
        // Treating rounding as an unknown function is fast and proves most equal
        // functions equal, but only exact arithmetic can show a difference.
        let deadline = self.deadline.min(Instant::now() + time);
        self.slow.set(false);
        for exact in [false, true] {
            let setups = self.setups(unwind, exact).map(|s| Setup { deadline: if all_or_nothing { deadline } else { s.deadline }, ..s });
            let mut q = match Query::new(self.a, self.b, setups) {
                Ok(q) => q,
                Err(why) => return (Report::unknown(why), Default::default()),
            };
            let loops = |q: &mut Query| [0, 1].map(|i| std::mem::take(&mut q.x[i].unbounded));
            if all_or_nothing && !q.covers_everything() {
                return (Report::unknown("some inputs need more iterations"), loops(&mut q));
            }
            let rounds = q.x.iter().any(|x| x.floats.used);
            if !exact && rounds {
                q.probing = true;
            }
            self.mentioned.borrow_mut().extend(q.x.iter().flat_map(|x| x.mentioned.iter().cloned()));
            self.synced.set(self.synced.get() || q.x.iter().any(|x| x.synced));
            q.deadline = deadline;
            let r = q.solve(self.opts, unwind);
            self.slow.set(q.slow);
            if exact || !rounds || matches!(r.verdict, Verdict::Proved | Verdict::ProvedUpTo(_)) {
                return (r, loops(&mut q));
            }
        }
        unreachable!("the exact round always answers")
    }

    fn by_induction(&self, unbounded: &[Unbounded; 2]) -> Res<Report> {
        if let Some(f) = unbounded.iter().find_map(|u| u.elsewhere.as_ref()) {
            return Err(format!("a loop or recursion inside {f}"));
        }
        let (funcs, args, pre, mut assumptions) = agree(&self.a, &self.b)?;
        let common = format!("{}={}", self.a.function, self.b.function);
        let mut setups = self.setups(DEFAULT_UNWIND, false);
        // Leaves time for a deeper look if this fails.
        let deadline = Instant::now() + self.deadline.saturating_duration_since(Instant::now()) / 2;
        for s in &mut setups {
            s.summarize = Some(&common);
            s.deadline = deadline;
        }
        let task = induct::Task {
            funcs,
            modules: [self.a.module, self.b.module],
            setups,
            labels: [self.a.label, self.b.label],
            args: &args,
            pre,
            heads: [&unbounded[0], &unbounded[1]].map(|u| u.heads.clone()),
            assumed: !assumptions.is_empty(),
            ignore_undefined: self.opts.ignore_undefined,
            deadline: setups[0].deadline,
        };
        let done = induct::prove(&task)?;
        self.mentioned.borrow_mut().extend(done.globals);
        let reusable = (done.pure && assumptions.is_empty() && done.notes.is_empty() && !self.opts.ignore_undefined).then_some(false);
        assumptions.extend(done.notes);
        assumptions.sort();
        assumptions.dedup();
        Ok(Report { verdict: Verdict::Proved, assumptions, reused: done.reused, reusable, by_induction: true, limit: None })
    }
}

pub fn signature(m: &Module, f: &Function) -> String {
    let params: Vec<_> = f.params.iter().map(|p| m.expand(&p.ty).to_string()).collect();
    format!("({}) -> {}", params.join(", "), m.expand(&f.ret))
}

struct Query<'a> {
    sides: [Side<'a>; 2],
    funcs: [&'a Function; 2],
    args: Vec<Val>,
    x: [Exec<'a>; 2],
    out: [Outcome; 2],
    /// Only a proof is of interest, so differences need no explanation.
    probing: bool,
    /// The difference found hangs on bits that an operation leaves open.
    open_bits: bool,
    /// See `Checker::slow`.
    slow: bool,
    deadline: Instant,
    /// What inputs must satisfy.
    pre: Bool,
    assumptions: Vec<String>,
}

/// Conditions under which one side returns, aborts or is undefined.
struct Kinds {
    ret: Bool,
    abort: Bool,
    diverge: Bool,
    undef: Bool,
}

/// What a side does on one concrete input.
#[derive(Clone, Debug, PartialEq)]
pub enum Predicted {
    Returned { value: Option<u128>, memory: Vec<u8> },
    Aborted,
    Undefined,
    /// Outside the bound or the model.
    Unknown,
}

fn param_name(f: &Function, i: usize) -> String {
    let n = &f.reg_names[f.params[i].reg];
    if n.bytes().all(|c| c.is_ascii_digit()) { format!("arg{i}") } else { n.clone() }
}

fn find<'a>(s: &Side<'a>) -> Res<&'a Function> {
    let f = s.module.function(s.function).ok_or_else(|| format!("{}: no function {}", s.label, s.function))?;
    if f.blocks.is_empty() {
        return Err(format!("{}: {} has no body", s.label, s.function));
    }
    if let Some(Inst { op: Op::Unsupported(why), .. }) = f.blocks[0].insts.first().filter(|_| f.reg_names.is_empty() && f.params.is_empty()) {
        return Err(format!("{}: {why} is not supported", s.label));
    }
    Ok(f)
}

/// Turns parameter attributes into input restrictions, described in words.
fn promises(side: &Side, f: &Function, args: &[Val], pre: &mut Bool, notes: &mut Vec<String>) -> Res<()> {
    for (i, (p, v)) in f.params.iter().zip(args).enumerate() {
        let name = param_name(f, i);
        let mut say = |what: String, c: Bool| {
            *pre = and(pre, &c);
            notes.push(format!("{name} {what} ({})", side.label));
        };
        match v {
            Val::Int(b, _) => {
                if let Some(r) = &p.attrs.range {
                    let text: Vec<_> = r.iter().map(|(lo, hi)| format!("{lo}..{hi}")).collect();
                    say(format!("is in {}", text.join(" or ")), in_range(&b.bv(), r)?);
                }
            }
            Val::Ptr(ptr) => {
                let addr = &ptr.targets[0].off;
                if let Some(t) = &p.attrs.byval {
                    // Where the caller put its copy; always valid.
                    let n = side.module.size_of(t)?;
                    let align = p.attrs.align.map_or_else(|| side.module.align_of(t), Ok)?;
                    if n > 1 << 12 {
                        return Err(format!("{}: argument {name} is {n} bytes long", side.label));
                    }
                    *pre = and(pre, &and(&valid_range(addr, n), &aligned(addr, align)));
                    continue;
                }
                let nonzero = not(&eq(addr, &u64c(0)));
                match p.attrs.dereferenceable {
                    Some(n) if n > 1 << 12 => return Err(format!("{}: argument {name} points to {n} bytes", side.label)),
                    Some(n) if n > 0 => say(format!("points to {n} valid bytes"), valid_range(addr, n)),
                    _ if p.attrs.nonnull => say("is not null".into(), nonzero),
                    _ => {}
                }
                if let Some(n) = p.attrs.align.filter(|n| *n > 1) {
                    say(format!("is aligned to {n}"), aligned(addr, n));
                }
            }
            Val::Agg(_) => {}
        }
    }
    Ok(())
}

pub fn overlap_note([x, y]: &[String; 2], label: &str) -> String {
    format!("{x} and {y} do not overlap ({label})")
}

/// `noalias` parameters: memory written through one pointer is not also used
/// through another. Returns the condition and the pairs of names it is about.
pub fn apart(f: &Function, accesses: &[Access]) -> Res<(Bool, BTreeSet<[String; 2]>)> {
    let noalias = |p: Option<usize>| p.is_some_and(|i| f.params[i].attrs.noalias);
    let name = |p: Option<usize>| p.map_or("other memory".into(), |i| param_name(f, i));
    let mut seen = BTreeSet::new();
    let mut pairs = 0;
    let mut all = tt();
    for w in accesses.iter().filter(|a| a.write) {
        for x in accesses {
            if w.param == x.param || !(noalias(w.param) || noalias(x.param)) {
                continue;
            }
            pairs += 1;
            if pairs > MAX_PAIRS {
                return Err("too many memory accesses to check for overlap".into());
            }
            let apart = or(&ule(&add(&w.addr, &w.len()), &x.addr), &ule(&add(&x.addr, &x.len()), &w.addr));
            all = and(&all, &implies(&and(&w.cond, &x.cond), &apart));
            let mut names = [name(w.param), name(x.param)];
            names.sort();
            seen.insert(names);
        }
    }
    Ok((all, seen))
}

fn heap_pointer(v: &Val, x: &Exec) -> bool {
    match v {
        Val::Ptr(p) => p.targets.iter().any(|t| matches!(t.base, Base::Object(i) if matches!(x.objects[i as usize].kind, Kind::Heap(_)))),
        Val::Agg(vs) => vs.iter().any(|v| heap_pointer(v, x)),
        Val::Int(..) => false,
    }
}

/// An unknown value of any type.
fn argument(m: &Module, ty: &Type, param: usize, name: &str) -> Res<Val> {
    let parts = |types: Vec<Type>| types.iter().enumerate().map(|(k, t)| argument(m, t, param, &format!("{name}.{k}"))).collect::<Res<_>>().map(Val::Agg);
    match m.resolve(ty).clone() {
        Type::Int(w) | Type::Float(w) => Ok(Val::int(BV::new_const(name, w))),
        Type::Ptr => Ok(Val::ptr(Ptr::new(Base::Caller(Some(param)), BV::new_const(name, 64)))),
        Type::Struct { fields, .. } => parts(fields),
        Type::Array(t, n) | Type::Vector(t, n) if n <= 256 => parts(vec![*t; n as usize]),
        t => Err(format!("parameter of type {t} is not supported")),
    }
}

type Agreed<'a> = ([&'a Function; 2], Vec<Val>, Bool, Vec<String>);

/// Checks that both functions take and return the same types, and makes up
/// arguments for them.
fn agree<'a>(a: &Side<'a>, b: &Side<'a>) -> Res<Agreed<'a>> {
    let (fa, fb) = (find(a)?, find(b)?);
    let (sa, sb) = (signature(a.module, fa), signature(b.module, fb));
    if sa != sb || fa.vararg || fb.vararg {
        return Err(format!("signatures differ: {} has {sa}, {} has {sb}", a.label, b.label));
    }
    let mut args = vec![];
    for (i, p) in fa.params.iter().enumerate() {
        args.push(argument(a.module, &p.ty, i, &format!("arg{i}"))?);
        let byval = |m: &Module, f: &Function| f.params[i].attrs.byval.as_ref().map(|t| m.size_of(t)).transpose();
        if byval(a.module, fa)? != byval(b.module, fb)? {
            return Err(format!("argument {} is passed in different ways", param_name(fa, i)));
        }
    }
    let mut pre = tt();
    let mut assumptions = vec![];
    promises(a, fa, &args, &mut pre, &mut assumptions)?;
    promises(b, fb, &args, &mut pre, &mut assumptions)?;
    Ok(([fa, fb], args, pre, assumptions))
}

impl<'a> Query<'a> {
    fn new(a: Side<'a>, b: Side<'a>, setups: [Setup<'a>; 2]) -> Res<Query<'a>> {
        let (funcs, args, mut pre, mut assumptions) = agree(&a, &b)?;
        let mut x = [Exec::new(a.module, setups[0]), Exec::new(b.module, setups[1])];
        let mut run = |i: usize, s: &Side| x[i].begin(funcs[i], args.clone()).map_err(|e| format!("{}: {e}", s.label));
        let out = [run(0, &a)?, run(1, &b)?];
        for (i, s) in [a, b].iter().enumerate() {
            let (cond, names) = apart(funcs[i], &out[i].accesses)?;
            pre = and(&pre, &cond);
            assumptions.extend(names.iter().map(|n| overlap_note(n, s.label)));
        }
        for ax in x.iter().flat_map(|x| &x.axioms) {
            pre = and(&pre, ax);
        }
        assumptions.extend(x.iter().flat_map(|x| x.notes.iter().cloned()));
        assumptions.sort();
        assumptions.dedup();
        Ok(Query { sides: [a, b], funcs, args, x, out, probing: false, open_bits: false, slow: false, deadline: setups[0].deadline, pre, assumptions })
    }

    fn kinds(&self, i: usize) -> Kinds {
        let o = &self.out[i];
        let ret = o.ret.as_ref().map_or_else(ff, |r| r.0.clone());
        let undef = not(&or(&ret, &or(&o.abort.cond, &o.diverge.cond)));
        Kinds { ret, abort: o.abort.cond.clone(), diverge: o.diverge.cond.clone(), undef }
    }

    fn touches_memory(&self) -> bool {
        self.out.iter().any(|o| !o.accesses.is_empty())
            || self.x.iter().any(|x| x.effects || x.allocations > 0)
            || self.assumptions.iter().any(|a| a.contains("valid bytes"))
    }

    fn nondet(&self) -> bool {
        self.open_bits || self.x.iter().any(|x| x.nondet_used)
    }

    fn ask(&self, deadline: Instant, conds: &[&Bool]) -> (SatResult, Option<Model>) {
        let functions = self.x.iter().any(|x| !x.reused.is_empty() || x.floats.used && !x.floats.exact || x.nondet_used);
        let exact = self.x.iter().any(|x| x.floats.used && x.floats.exact);
        let logic = match (self.touches_memory(), functions) {
            (false, false) if exact => Some("QF_FPBV"),
            _ if exact => None,
            (true, _) => Some("QF_AUFBV"),
            (false, true) => Some("QF_UFBV"),
            (false, false) => Some("QF_BV"),
        };
        ask(deadline, logic, conds)
    }

    fn covers_everything(&self) -> bool {
        let bound = or(&self.out[0].bound, &self.out[1].bound);
        self.ask(self.deadline, &[&self.pre, &bound]).0 == SatResult::Unsat
    }

    fn solve(&mut self, opts: &Options, unwind: u32) -> Report {
        let verdict = self.verdict(opts, unwind).unwrap_or_else(Verdict::Unknown);
        let plain = self.assumptions.is_empty() && !self.touches_memory() && !self.nondet();
        let reusable = (verdict == Verdict::Proved && !opts.ignore_undefined && plain).then(|| {
            // Both sides behave the same, so asking about one is enough.
            self.ask(self.deadline, &[&not(&self.kinds(0).ret)]).0 == SatResult::Unsat
        });
        Report {
            verdict,
            assumptions: self.assumptions.clone(),
            reused: self.x.iter().flat_map(|x| x.reused.iter().cloned()).collect(),
            reusable,
            by_induction: false,
            limit: None,
        }
    }

    fn verdict(&mut self, opts: &Options, unwind: u32) -> Res<Verdict> {
        let deadline = self.deadline;
        let too_slow = || format!("no answer within {:?}", opts.timeout);
        let [a, b] = [self.kinds(0), self.kinds(1)];
        let bound = or(&self.out[0].bound, &self.out[1].bound);
        let gave_up = any(self.out.iter().flat_map(|o| o.gave_up.iter().map(|g| &g.0)));
        let covered = not(&or(&bound, &gave_up));

        // Differences between two defined results, and definedness mismatches.
        let same_end = any([&and(&a.ret, &b.ret), &and(&a.abort, &b.abort), &and(&a.diverge, &b.diverge)]);
        let defined = and(&not(&a.undef), &not(&b.undef));
        let mut c = Compared::new();
        c.differ = and(&defined, &not(&same_end));
        c.undef = not(&ite_bool(&a.undef, &b.undef, &not(&b.undef)));
        if let (Some((_, va, sa)), Some((_, vb, sb))) = (&self.out[0].ret, &self.out[1].ret) {
            let both = and(&a.ret, &b.ret);
            if let (Some(va), Some(vb)) = (va, vb) {
                c.values(&mut self.x, &both, &self.funcs[0].ret, va, vb)?;
            }
            c.states(&mut self.x, &both, sa, sb)?;
            c.escaped(&mut self.x, &both)?;
            c.follow(&mut self.x, sa, sb)?;
        }
        for (x, y) in [(&self.out[0].abort, &self.out[1].abort), (&self.out[0].diverge, &self.out[1].diverge)] {
            let other = and(&and(&x.cond, &y.cond), &not(&eq(&x.history, &y.history)));
            c.differ = or(&c.differ, &other);
        }
        let Compared { differ, undef, problem, .. } = c;
        for (cond, why) in &problem {
            if self.ask(deadline, &[&self.pre, &covered, cond]).0 != SatResult::Unsat {
                return Err(format!("{why} is not supported"));
            }
        }

        let mut undecided = false;
        for (cond, only_undef) in [(&differ, false), (&undef, true)] {
            if only_undef && opts.ignore_undefined {
                continue;
            }
            match self.ask(deadline, &[&self.pre, &covered, cond]) {
                (SatResult::Unsat, _) => {}
                (SatResult::Unknown, _) => undecided = true,
                (SatResult::Sat, m) => {
                    if self.probing {
                        return Err("not proven with rounding left open".into());
                    }
                    let mut base = all([&self.pre, &covered, cond]);
                    // Which NaN or zero comes out can be up to the processor, so look
                    // for a difference that does not hang on it.
                    let plain = |v: &BV| eq(v, &constant("0", v.get_size()).unwrap());
                    let plain: Vec<Bool> = self.x.iter().flat_map(|x| &x.floats.open).map(plain).collect();
                    let mut m = m;
                    if !plain.is_empty() {
                        let usual = and(&base, &all(&plain));
                        match self.ask(deadline, &[&usual]) {
                            (SatResult::Sat, better) => (base, m) = (usual, better),
                            _ => self.open_bits = true,
                        }
                    }
                    let m = self.nicer_model(&base).or(m).ok_or("solver gave no model")?;
                    return self.explain(&m, only_undef, opts);
                }
            }
        }
        if undecided {
            let some = if opts.ignore_undefined { and(&not(&a.undef), &not(&b.undef)) } else { not(&a.undef) };
            let soon = Instant::now() + SPARE;
            self.slow = self.ask(soon, &[&self.pre, &covered, &some]).0 == SatResult::Sat;
            return Err(too_slow());
        }

        match self.ask(deadline, &[&self.pre, &gave_up]).0 {
            SatResult::Unsat => {}
            SatResult::Unknown => return Err(too_slow()),
            SatResult::Sat => {
                let mut why: Vec<String> = vec![];
                for (s, o) in self.sides.iter().zip(&self.out) {
                    why.extend(o.gave_up.iter().map(|g| format!("{}: {} is not supported", s.label, g.1)));
                }
                why.sort();
                why.dedup();
                return Err(why.join("; "));
            }
        }
        // A claim about no inputs at all would be worthless.
        let defined = if opts.ignore_undefined { and(&not(&a.undef), &not(&b.undef)) } else { not(&a.undef) };
        match self.ask(deadline, &[&self.pre, &covered, &defined]).0 {
            SatResult::Sat => {}
            SatResult::Unknown => return Err(too_slow()),
            SatResult::Unsat => {
                return Err(match self.ask(deadline, &[&self.pre, &bound]).0 {
                    SatResult::Unsat => "no input has defined behaviour".into(),
                    _ => format!("no input finishes within {unwind} loop iterations; raise --unwind"),
                });
            }
        }
        // Writing back what was there is harmless, if it can be written at all.
        if self.out.iter().any(|o| o.accesses.iter().any(|a| a.write)) {
            let at = BV::new_const("written", 64);
            let [x, y] = [0, 1].map(|i| writes(&self.out[i].accesses, &at));
            let one = or(&and(&x, &not(&y)), &and(&y, &not(&x)));
            let soon = deadline.min(Instant::now() + SPARE);
            if self.ask(soon, &[&self.pre, &covered, &a.ret, &b.ret, &one]).0 != SatResult::Unsat {
                self.assumptions.push(WRITABLE.into());
            }
        }
        match self.ask(deadline, &[&self.pre, &bound]).0 {
            SatResult::Unsat => Ok(Verdict::Proved),
            _ => Ok(Verdict::ProvedUpTo(unwind)),
        }
    }

    fn param_type(&self, i: usize) -> Type {
        self.sides[0].module.resolve(&self.funcs[0].params[i].ty).clone()
    }

    /// Looks for a counterexample with small numbers and tidy addresses.
    fn nicer_model(&self, base: &Bool) -> Option<Model> {
        let mut small = tt();
        let mut tidy = tt();
        for (i, a) in self.args.iter().enumerate() {
            match a {
                Val::Int(b, _) if matches!(self.param_type(i), Type::Float(_)) => {
                    // Few significant digits.
                    let v = b.bv();
                    let low = b.width() / 2;
                    small = and(&small, &and(&eq(&v.extract(low - 1, 0), &BV::from_u64(0, low)), &not(&float::is_nan(&v))));
                }
                Val::Int(b, _) if b.width() > 8 => {
                    let v = b.bv();
                    let c = |n: i64| constant(&n.to_string(), b.width()).unwrap();
                    small = and(&small, &and(&v.bvsge(c(-100)), &v.bvsle(c(100))));
                }
                Val::Ptr(p) => tidy = and(&tidy, &eq(&p.targets[0].off, &u64c(0x100000 * (i as u64 + 1)))),
                _ => {}
            }
        }
        // Little is mapped there yet in a new process, so it can be run natively.
        let mut low = tt();
        for a in &self.args {
            if let Val::Ptr(p) = a {
                low = and(&low, &ult(&p.targets[0].off, &u64c(1 << 46)));
            }
        }
        let quick = || Instant::now() + Duration::from_secs(2);
        [and(&small, &tidy), and(&small, &low), tidy.clone(), low]
            .iter()
            .find_map(|extra| self.ask(quick(), &[base, extra]).1)
    }

    /// Everything a native run needs to know about the solver's chosen input.
    fn input_memory(&self, m: &Model) -> Vec<(u64, u8)> {
        let memory = Array::new_const("memory", &z3::Sort::bitvector(64), &z3::Sort::bitvector(8));
        let mut bytes = BTreeMap::new();
        let mut take = |addr: &BV, n: u64| {
            let Some(at) = m.eval(addr, true).and_then(|a| a.as_u64()) else { return };
            for k in 0..n {
                let at = at.wrapping_add(k);
                let v = m.eval(&memory.select(&u64c(at)).as_bv().unwrap(), true).and_then(|v| v.as_u64());
                bytes.insert(at, v.unwrap_or(0) as u8);
            }
        };
        for acc in self.out.iter().flat_map(|o| &o.accesses) {
            if m.eval(&acc.cond, true).is_some_and(|c| is_true(&c)) {
                take(&acc.addr, acc.size);
            }
        }
        for f in self.funcs {
            for (p, v) in f.params.iter().zip(&self.args) {
                if let (Some(n), Val::Ptr(ptr)) = (p.attrs.dereferenceable, v) {
                    take(&ptr.targets[0].off, n);
                }
            }
        }
        bytes.into_iter().collect()
    }

    fn predict(&self, i: usize, m: &Model, memory: &[(u64, u8)]) -> Predicted {
        let holds = |b: &Bool| m.eval(b, true).is_some_and(|c| is_true(&c.simplify()));
        let o = &self.out[i];
        if holds(&o.bound) || o.gave_up.iter().any(|g| holds(&g.0)) {
            return Predicted::Unknown;
        }
        let k = self.kinds(i);
        if holds(&k.abort) {
            return Predicted::Aborted;
        }
        if holds(&k.diverge) {
            return Predicted::Unknown;
        }
        let Some((_, v, st)) = o.ret.as_ref().filter(|_| holds(&k.ret)) else { return Predicted::Undefined };
        let bits = v.as_ref().and_then(|v| match v {
            Val::Int(b, _) => number(m, &b.bv()),
            Val::Ptr(p) => number(m, &p.targets.iter().skip(1).fold(p.targets[0].off.clone(), |o, t| ite(&t.cond, &t.off, &o))),
            Val::Agg(_) => None,
        });
        // Joined into words so the formula is walked once per word, not per byte.
        let memory = memory
            .chunks(8)
            .flat_map(|chunk| {
                let word = chunk.iter().map(|(a, _)| st.byte_at(&u64c(*a))).reduce(|low, b| b.concat(&low)).unwrap();
                let n = number(m, &word).unwrap_or(0) as u64;
                n.to_le_bytes().into_iter().take(chunk.len())
            })
            .collect();
        Predicted::Returned { value: bits, memory }
    }

    fn explain(&self, m: &Model, undefined: bool, opts: &Options) -> Res<Verdict> {
        let memory = self.input_memory(m);
        let predicted = [self.predict(0, m, &memory), self.predict(1, m, &memory)];
        let mut results = [0, 1].map(|i| {
            let mut s = self.describe(&predicted[i], &memory);
            if let (Predicted::Returned { .. }, Some(new)) = (&predicted[i], self.new_memory(i, m)) {
                s = s.replacen(s.split(',').next().unwrap_or(""), &new, 1);
            }
            if let (Predicted::Returned { .. }, Some((_, Some(v @ Val::Agg(_)), _))) = (&predicted[i], &self.out[i].ret) {
                s = s.replacen("returns", &format!("returns {}", self.show_parts(&self.funcs[0].ret, v, m)), 1);
            }
            s + &self.trace(i, m)
        });
        let nondet = self.nondet();

        // Proven functions are opaque here, so their results are made up.
        let opaque = self.x.iter().any(|x| !x.reused.is_empty());
        let native = [0, 1].map(|i| {
            if predicted[i] == Predicted::Undefined {
                return Ok(None);
            }
            self.native(i, m, &memory, opts).map(Some)
        });
        let mut unconfirmed = None;
        match &native {
            _ if opaque => unconfirmed = Some("depends on functions that were not examined".into()),
            [Ok(Some(x)), Ok(Some(y))] => {
                if self.agree_natively(x, y) {
                    return Err(format!("the model predicts a difference on {}, but running both gave the same result", self.show_inputs(m, &memory)));
                }
                if nondet {
                    results = [x, y].map(|n| self.describe_native(n, &memory));
                }
            }
            [Err(e), _] | [_, Err(e)] => unconfirmed = Some(e.clone()),
            _ => {
                for (n, p) in native.iter().zip(&predicted) {
                    let Ok(Some(n)) = n else { continue };
                    if !nondet && !self.agrees(n, p) {
                        return Err(format!("the model and a native run disagree on {}", self.show_inputs(m, &memory)));
                    }
                }
            }
        }
        if let (Some(why), true) = (&unconfirmed, nondet) {
            let on = self.show_inputs(m, &memory);
            let on = if on.is_empty() { on } else { format!(" on {on}") };
            return Err(format!("possible difference{on}, but {why}"));
        }
        if undefined && nondet && !predicted.contains(&Predicted::Undefined) {
            return Err("results may differ in bits that are not initialised".into());
        }
        Ok(Verdict::Different(Counterexample { inputs: self.inputs(m, &memory), results, undefined, unconfirmed }))
    }

    fn native(&self, i: usize, m: &Model, memory: &[(u64, u8)], opts: &Options) -> Res<Native> {
        let (side, f) = (&self.sides[i], self.funcs[i]);
        if self.x.iter().any(|x| x.outside) {
            return Err("functions that do more than print are not run".into());
        }
        let returned = self.out[i].ret.as_ref().and_then(|r| r.1.as_ref());
        if !self.x[i].escaped.is_empty() || returned.is_some_and(|v| heap_pointer(v, &self.x[i])) {
            return Err("results in new memory cannot be compared by address".into());
        }
        let runner = opts.runner.as_ref().ok_or("native runs are turned off")?;
        let library = side.library.ok_or_else(|| format!("{} has no way to build a native library", side.label))?;
        let args: Vec<u64> = self.args.iter().map(|a| self.arg_bits(a, m).map_or(0, |n| n as u64)).collect();
        let input = native_input(side.module, f, &args, memory)?;
        let lib = library()?;
        let r = replay::run(runner, &lib, &f.name, &[input]).map_err(|e| format!("{}: {e}", side.label))?;
        Ok(narrow(side.module, f, r[0].clone()))
    }

    fn arg_bits(&self, a: &Val, m: &Model) -> Option<u128> {
        match a {
            Val::Int(b, _) => number(m, &b.bv()),
            Val::Ptr(p) => number(m, &p.targets[0].off),
            Val::Agg(_) => None,
        }
    }

    fn show_parts(&self, ty: &Type, v: &Val, m: &Model) -> String {
        let Val::Agg(vs) = v else {
            let ty = self.sides[0].module.resolve(ty);
            return self.arg_bits(v, m).map_or("?".into(), |n| if *ty == Type::Ptr { format!("{n:#x}") } else { show(ty, n, self.sides[0].module.bits(ty).unwrap_or(64) as u32) });
        };
        let types: Vec<Type> = match self.sides[0].module.resolve(ty).clone() {
            Type::Struct { fields, .. } => fields,
            Type::Array(t, _) | Type::Vector(t, _) => vec![*t; vs.len()],
            _ => return "?".into(),
        };
        format!("[{}]", vs.iter().zip(&types).map(|(v, t)| self.show_parts(t, v, m)).collect::<Vec<_>>().join(", "))
    }

    fn show_inputs(&self, m: &Model, memory: &[(u64, u8)]) -> String {
        self.inputs(m, memory).iter().map(|(n, v)| format!("{n}={v}")).collect::<Vec<_>>().join(", ")
    }

    fn inputs(&self, m: &Model, memory: &[(u64, u8)]) -> Vec<(String, String)> {
        let mut out = vec![];
        let bytes: BTreeMap<u64, u8> = memory.iter().copied().collect();
        for (i, a) in self.args.iter().enumerate() {
            // Prefer whichever side kept a readable parameter name.
            let names = self.funcs.map(|f| param_name(f, i));
            let name = names.iter().find(|n| !n.starts_with("arg")).unwrap_or(&names[0]).clone();
            if let Val::Agg(_) = a {
                out.push((name, self.show_parts(&self.param_type(i), a, m)));
                continue;
            }
            let Some(v) = self.arg_bits(a, m) else { continue };
            out.push(match a {
                Val::Int(b, _) => (name, show(&self.param_type(i), v, b.width())),
                _ => {
                    let what = self.pointee(i, m, &bytes);
                    (name, format!("{v:#x}{what}"))
                }
            });
        }
        for o in self.x.iter().flat_map(|x| &x.objects) {
            let (Kind::Global(n), Some(size)) = (&o.kind, o.size.as_u64().filter(|n| (1..=8).contains(n))) else { continue };
            let name = format!("{n} (global)");
            if out.iter().any(|(m, _)| *m == name) || names::is_stream(n) {
                continue;
            }
            if self.x[0].setup.fresh.contains(n) {
                let start = |i: usize| {
                    let o = self.x[i].objects.iter().find(|o| o.kind == Kind::Global(n.clone()))?;
                    let Data::Cells(c) = &o.initial.as_ref()?.data else { return None };
                    Some(format!("{} in {}", self.cells(c, m, 8).join(" "), self.sides[i].label))
                };
                let starts: Vec<String> = [0, 1].into_iter().filter_map(start).collect();
                out.push((name, format!("starts as {}", starts.join(", "))));
                continue;
            }
            let byte = |k: u64| number(m, &BV::new_const(format!("global {n} byte {k}"), 8)).unwrap_or(0);
            let v = (0..size).rev().fold(0, |v, k| v << 8 | byte(k));
            out.push((name, show_number(v, size as u32 * 8)));
        }
        out
    }

    /// What one side did to the outside world, in words.
    fn trace(&self, i: usize, m: &Model) -> String {
        let mut items: Vec<String> = vec![];
        let mut text: Option<(String, Vec<u8>)> = None;
        let flush = |text: &mut Option<(String, Vec<u8>)>, items: &mut Vec<String>| {
            if let Some((what, bytes)) = text.take() {
                items.push(format!("{what}\"{}\"", bytes.escape_ascii()));
            }
        };
        let hex = |v: u128| format!("{v:#x}");
        for e in &self.x[i].log {
            if !m.eval(&e.cond, true).is_some_and(|c| is_true(&c.simplify())) {
                continue;
            }
            let args: Vec<u128> = e.args.iter().map(|a| number(m, a).unwrap_or(0)).collect();
            if let "output" | "written byte" = e.what.as_str() {
                let label = if e.what == "output" { "prints " } else { "" };
                let (_, bytes) = text.get_or_insert_with(|| (label.into(), vec![]));
                bytes.push(args[args.len() - 1] as u8);
                continue;
            }
            flush(&mut text, &mut items);
            if let ("frees", [at]) = (e.what.as_str(), &args[..]) {
                items.push(format!("frees {}", hex(*at)));
                continue;
            }
            let args: Vec<String> = args.iter().zip(&e.args).map(|(v, a)| show_number(*v, a.get_size())).collect();
            items.push(match (e.what.as_str(), &args[..]) {
                ("write", [fd, n]) => format!("writes {n} bytes to file {fd}:"),
                ("read", [fd, n]) => format!("reads up to {n} bytes from file {fd}"),
                ("input", _) => "reads a character".into(),
                ("exit" | "quick exit" | "immediate exit", [code]) => format!("exits with code {code}"),
                (what, _) => format!("{what}({})", args.join(", ")),
            });
        }
        flush(&mut text, &mut items);
        items.extend(self.changed_globals(i, m));
        if items.is_empty() { String::new() } else { format!(" [{}]", items.join(", ")) }
    }

    fn changed_globals(&self, i: usize, m: &Model) -> Vec<String> {
        let x = &self.x[i];
        let holds = |b: &Bool| m.eval(b, true).is_some_and(|c| is_true(&c.simplify()));
        let Some((_, _, st)) = self.out[i].ret.as_ref().filter(|r| holds(&r.0)) else { return vec![] };
        let mut out = vec![];
        for (id, o) in x.objects.iter().enumerate() {
            let (Kind::Global(n), Some(now), Some(before)) = (&o.kind, st.objects.get(&(id as u32)), &o.initial) else { continue };
            let items = |d: &Data| if let Data::Cells(c) = d { Some(self.cells(c, m, 8)) } else { None };
            match (items(&now.data), items(&before.data)) {
                (Some(a), Some(b)) if a != b => out.push(format!("sets {n} to {}", a.join(" "))),
                (None, None) if now.data != before.data => out.push(format!("writes to {n}")),
                _ => {}
            }
        }
        out
    }

    /// Bytes in the units they were stored in, or in words of `word` bytes.
    fn cells(&self, cells: &[Cell], m: &Model, word: usize) -> Vec<String> {
        let mut out = vec![];
        let mut k = 0;
        while k < cells.len() && out.len() < 16 {
            if let Cell::Part(v, 0, n) = &cells[k]
                && whole(cells, k, *n) {
                    out.push(match &**v {
                        Val::Int(b, _) => number(m, &b.bv()).map_or("?".into(), |v| show_number(v, b.width())),
                        Val::Ptr(p) => p.targets.iter().map(|t| match t.base {
                            Base::Caller(_) => number(m, &t.off).map_or("?".into(), |v| format!("{v:#x}")),
                            Base::Object(_) => "a pointer".into(),
                        }).next().unwrap_or_default(),
                        Val::Agg(_) => "?".into(),
                    });
                    k += usize::from(*n);
                    continue;
                }
            let word = word.min(cells.len() - k);
            let byte = |c: &Cell| match c.clone().split() {
                Cell::Byte { v, .. } => number(m, &v).unwrap_or(0),
                _ => 0,
            };
            out.push(show_number(cells[k..k + word].iter().rev().fold(0, |v, c| v << 8 | byte(c)), word as u32 * 8));
            k += word;
        }
        out
    }

    /// Describes a freshly allocated result by what is in it.
    fn new_memory(&self, i: usize, m: &Model) -> Option<String> {
        let holds = |b: &Bool| m.eval(b, true).is_some_and(|c| is_true(&c.simplify()));
        let (_, Some(Val::Ptr(p)), st) = self.out[i].ret.as_ref()? else { return None };
        let st: &State = st;
        let t = p.targets.iter().find(|t| holds(&t.cond))?;
        let Base::Object(id) = t.base else { return None };
        let size = number(m, &self.x[i].objects[id as usize].size)?;
        let what = match st.content(id, &self.x[i].objects)?.data {
            Data::Cells(c) => format!(" holding [{}]", self.cells(&c, m, 4).join(", ")),
            Data::Bytes { .. } => String::new(),
        };
        Some(format!("returns {size} bytes of new memory{what}"))
    }

    /// Shows memory behind a pointer argument, split the way the code reads it.
    fn pointee(&self, param: usize, m: &Model, bytes: &BTreeMap<u64, u8>) -> String {
        let mut seen: BTreeMap<u64, u64> = BTreeMap::new();
        for acc in self.out.iter().flat_map(|o| &o.accesses).filter(|a| a.param == Some(param)) {
            if m.eval(&acc.cond, true).is_some_and(|c| is_true(&c))
                && let Some(at) = m.eval(&acc.addr, true).and_then(|a| a.as_u64()) {
                    let n = seen.entry(at).or_insert(acc.size);
                    *n = (*n).max(acc.size);
                }
        }
        if seen.is_empty() {
            return String::new();
        }
        let items: Vec<String> = seen
            .iter()
            .take(32)
            .map(|(at, n)| {
                if *n > 16 {
                    return format!("<{n} bytes>");
                }
                let v = (0..*n).rev().fold(0u128, |v, k| v << 8 | u128::from(bytes.get(&(at + k)).copied().unwrap_or(0)));
                show_number(v, *n as u32 * 8)
            })
            .collect();
        format!(" -> [{}]", items.join(", "))
    }

    fn describe(&self, p: &Predicted, memory: &[(u64, u8)]) -> String {
        match p {
            Predicted::Aborted => "panics/aborts".into(),
            Predicted::Undefined => "undefined behaviour".into(),
            Predicted::Unknown => "unknown".into(),
            Predicted::Returned { value, memory: after } => self.describe_return(*value, after, memory),
        }
    }

    fn describe_native(&self, n: &Native, memory: &[(u64, u8)]) -> String {
        match n {
            Native::Returned { value, memory: after, output } => {
                let s = self.describe_return(Some(u128::from(*value)), after, memory);
                if output.is_empty() { s } else { format!("{s}, printing {:?}", String::from_utf8_lossy(&output[..output.len().min(200)])) }
            }
            Native::Aborted => "panics/aborts".into(),
            Native::Crashed(s) => format!("crashes (signal {s})"),
            Native::TimedOut => "does not finish".into(),
        }
    }

    fn describe_return(&self, value: Option<u128>, after: &[u8], before: &[(u64, u8)]) -> String {
        let ret = self.sides[0].module.resolve(&self.funcs[0].ret);
        let mut s = match (ret, value) {
            (t @ (Type::Int(w) | Type::Float(w)), Some(v)) => format!("returns {}", show(t, v, *w)),
            (Type::Ptr, Some(v)) => format!("returns {v:#x}"),
            _ => "returns".into(),
        };
        let changed: Vec<String> = before
            .iter()
            .zip(after)
            .filter(|((_, old), new)| old != *new)
            .take(16)
            .map(|((a, _), new)| format!("{a:#x}={new:#04x}"))
            .collect();
        if !changed.is_empty() {
            s += &format!(", writes {}", changed.join(" "));
        }
        s
    }
}

fn number(m: &Model, v: &BV) -> Option<u128> {
    let v = m.eval(v, true)?.simplify();
    if let Some(n) = v.as_u64() {
        return Some(n.into());
    }
    let w = v.get_size();
    if w > 128 {
        return None;
    }
    let hi = v.extract(w - 1, 64).simplify().as_u64()?;
    let lo = v.extract(63, 0).simplify().as_u64()?;
    Some(u128::from(hi) << 64 | u128::from(lo))
}

fn show_number(v: u128, width: u32) -> String {
    if width == 1 {
        return if v == 0 { "false" } else { "true" }.into();
    }
    if width <= 128 && v >> (width - 1) & 1 == 1 {
        let signed = (v << (128 - width)) as i128 >> (128 - width);
        return format!("{v} ({signed})");
    }
    v.to_string()
}

/// Shows a floating-point number as such, and anything else as an integer.
fn show(ty: &Type, v: u128, width: u32) -> String {
    match ty {
        Type::Float(32) => format!("{:?}", f32::from_bits(v as u32)),
        Type::Float(64) => format!("{:?}", f64::from_bits(v as u64)),
        _ => show_number(v, width),
    }
}

impl Query<'_> {
    fn same_value(&self, x: u128, y: u128) -> bool {
        let nan = |v: u128| match self.sides[0].module.resolve(&self.funcs[0].ret) {
            Type::Float(32) => f32::from_bits(v as u32).is_nan(),
            Type::Float(64) => f64::from_bits(v as u64).is_nan(),
            _ => false,
        };
        x == y || nan(x) && nan(y)
    }

    fn agree_natively(&self, x: &Native, y: &Native) -> bool {
        match (x, y) {
            (Native::Returned { value: v, memory: m, output: o }, Native::Returned { value: w, memory: n, output: p }) => m == n && o == p && self.same_value((*v).into(), (*w).into()),
            _ => x == y,
        }
    }

    fn agrees(&self, n: &Native, p: &Predicted) -> bool {
        match (n, p) {
            (Native::Returned { value, memory, .. }, Predicted::Returned { value: v, memory: mem }) => {
                v.is_none_or(|v| self.same_value(v, u128::from(*value))) && memory == mem
            }
            (Native::Aborted, Predicted::Aborted) => true,
            _ => false,
        }
    }
}

/// Prepares registers for a call, or explains why it cannot be made this way.
pub fn native_input(m: &Module, f: &Function, args: &[u64], memory: &[(u64, u8)]) -> Res<Input> {
    let float = |t: &Type| matches!(m.resolve(t), Type::Float(32 | 64));
    let simple = |t: &Type| float(t) || matches!(m.resolve(t), Type::Int(1..=64) | Type::Ptr | Type::Void);
    let floats = f.params.iter().filter(|p| float(&p.ty)).count();
    let fits = args.len() - floats <= replay::MAX_ARGS && floats <= replay::MAX_FLOATS;
    if !fits || !f.params.iter().all(|p| simple(&p.ty) && p.attrs.byval.is_none()) || !simple(&f.ret) {
        return Err("this signature cannot be called natively yet".into());
    }
    if let Some(cc) = &f.ret_attrs.convention {
        return Err(format!("calling convention {cc} cannot be called natively"));
    }
    let mut input = Input { float_result: float(&f.ret), memory: memory.to_vec(), ..Input::default() };
    for (p, &v) in f.params.iter().zip(args) {
        match m.resolve(&p.ty) {
            Type::Float(_) => input.floats.push(v),
            Type::Int(w) if *w < 64 && p.attrs.signext => input.args.push(((v << (64 - w)) as i64 >> (64 - w)) as u64),
            _ => input.args.push(v),
        }
    }
    Ok(input)
}

/// Drops the return register's unspecified upper bits.
pub fn narrow(m: &Module, f: &Function, n: Native) -> Native {
    match (n, m.resolve(&f.ret)) {
        (Native::Returned { memory, output, .. }, Type::Void) => Native::Returned { value: 0, memory, output },
        (Native::Returned { value, memory, output }, Type::Int(w) | Type::Float(w)) if *w < 64 => Native::Returned { value: value & ((1 << w) - 1), memory, output },
        (n, _) => n,
    }
}

/// Predicts what one function does on concrete inputs. Used to test the model
/// against native execution.
pub struct Predictor<'a> {
    query: Query<'a>,
}

static NOTHING: std::sync::LazyLock<(HashMap<String, Known>, BTreeSet<String>)> = std::sync::LazyLock::new(Default::default);

impl<'a> Predictor<'a> {
    pub fn new(side: Side<'a>, unwind: u32) -> Res<Self> {
        let deadline = Instant::now() + Duration::from_secs(60);
        let setup = Setup { unwind, proven: &NOTHING.0, externals: &NOTHING.1, globals: &NOTHING.1, fresh: &NOTHING.1, alone: true, deadline, exact_floats: true, opaque: false, summarize: None };
        Ok(Predictor { query: Query::new(side, side, [setup, setup])? })
    }

    /// `None` when the inputs break a promise made by the signature.
    pub fn predict(&self, args: &[u64], memory: &[(u64, u8)]) -> Option<Predicted> {
        // Only the inputs are given to the solver; the function's formulas are
        // then evaluated under the resulting assignment, which is far cheaper.
        let q = &self.query;
        let s = Solver::new();
        for (a, &v) in q.args.iter().zip(args) {
            let bits = match a {
                Val::Int(b, _) => b.bv(),
                Val::Ptr(p) => p.targets[0].off.clone(),
                Val::Agg(_) => return None,
            };
            s.assert(eq(&bits, &trunc(&u64c(v), bits.get_size())));
        }
        let start = crate::memory::State::new();
        for &(a, v) in memory {
            s.assert(eq(&start.byte_at(&u64c(a)), &BV::from_u64(v.into(), 8)));
            s.assert(crate::memory::valid_byte().apply(&[&u64c(a)]).as_bool().unwrap());
        }
        // Where the function's own objects may live.
        for ax in q.x.iter().flat_map(|x| &x.axioms) {
            s.assert(ax);
        }
        s.check();
        let m = s.get_model()?;
        if !is_true(&m.eval(&q.pre, true)?) {
            return None;
        }
        Some(q.predict(0, &m, memory))
    }

    pub fn gave_up(&self) -> Vec<&str> {
        self.query.out[0].gave_up.iter().map(|g| g.1.as_str()).collect()
    }
}

pub fn runner_from_env() -> Option<PathBuf> {
    std::env::current_exe().ok().filter(|p: &PathBuf| Path::exists(p))
}
