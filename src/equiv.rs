//! Decides whether two functions behave the same.

use crate::exec::{self, Known, Outcome, Res, in_range};
use crate::ir::*;
use crate::memory::{aligned, valid_range};
use crate::replay::{self, Input, Native};
use crate::sym::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use z3::ast::{Array, Ast, BV, Bool};
use z3::{Model, Params, SatResult, Solver};

/// Second loop bound to try, in case it covers every input.
const DEEP_UNWIND: u32 = 65;
/// Time to find out whether the deeper bound covers every input.
const COVERAGE_TIMEOUT: Duration = Duration::from_secs(5);
/// Pairs of accesses compared when enforcing non-overlap promises.
const MAX_PAIRS: usize = 40_000;

#[derive(Clone)]
pub struct Options {
    /// `None`: start small, then try a deeper bound.
    pub unwind: Option<u32>,
    pub timeout: Duration,
    pub ignore_undefined: bool,
    /// Program used to run code natively; `None` skips confirmation.
    pub runner: Option<PathBuf>,
}

pub const DEFAULT_UNWIND: u32 = 8;

impl Default for Options {
    fn default() -> Self {
        Options { unwind: None, timeout: Duration::from_secs(30), ignore_undefined: false, runner: None }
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
}

impl Report {
    fn unknown(why: impl Into<String>) -> Report {
        Report { verdict: Verdict::Unknown(why.into()), assumptions: vec![], reused: BTreeSet::new(), reusable: None }
    }
}

/// Functions proven equal so far, by each side's own name for them.
#[derive(Clone, Default)]
pub struct Proven {
    pub a: HashMap<String, Known>,
    pub b: HashMap<String, Known>,
}

pub fn check(a: Side, b: Side, proven: &Proven, opts: &Options) -> Report {
    let first = opts.unwind.unwrap_or(DEFAULT_UNWIND);
    let report = check_bounded(a, b, proven, opts, first, false);
    if opts.unwind.is_some() || report.verdict != Verdict::ProvedUpTo(first) {
        return report;
    }
    // Loops over a value's bits end within its width; those can be fully proven.
    let better = check_bounded(a, b, proven, opts, DEEP_UNWIND, true);
    match better.verdict {
        Verdict::Unknown(_) => report,
        _ => better,
    }
}

pub fn signature(m: &Module, f: &Function) -> String {
    let params: Vec<_> = f.params.iter().map(|p| m.expand(&p.ty).to_string()).collect();
    format!("({}) -> {}", params.join(", "), m.expand(&f.ret))
}

/// With `all_or_nothing`, stops early unless the bound covers every input.
fn check_bounded(a: Side, b: Side, proven: &Proven, opts: &Options, unwind: u32, all_or_nothing: bool) -> Report {
    match Query::new(a, b, proven, unwind) {
        Ok(q) if all_or_nothing && !q.covers_everything(opts) => Report::unknown("some inputs need more iterations"),
        Ok(q) => q.solve(opts, unwind),
        Err(why) => Report::unknown(why),
    }
}

struct Query<'a> {
    sides: [Side<'a>; 2],
    funcs: [&'a Function; 2],
    args: Vec<Val>,
    out: [Outcome; 2],
    /// What inputs must satisfy.
    pre: Bool,
    assumptions: Vec<String>,
}

/// Conditions under which one side returns, aborts or is undefined.
struct Kinds {
    ret: Bool,
    abort: Bool,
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
        if p.attrs.passing.as_deref() == Some("byval") {
            return Err(format!("{}: argument {name} passed by value in memory is not supported", side.label));
        }
        match v {
            Val::Int(b, _) => {
                if let Some(r) = &p.attrs.range {
                    let text: Vec<_> = r.iter().map(|(lo, hi)| format!("{lo}..{hi}")).collect();
                    say(format!("is in {}", text.join(" or ")), in_range(&b.bv(), r)?);
                }
            }
            Val::Ptr(ptr) => {
                let addr = &ptr.targets[0].off;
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

/// `noalias` parameters: memory written through one pointer is not also used
/// through another.
fn no_overlap(side: &Side, f: &Function, out: &Outcome, pre: &mut Bool, notes: &mut Vec<String>) -> Res<()> {
    let noalias = |p: Option<usize>| p.is_some_and(|i| f.params[i].attrs.noalias);
    let name = |p: Option<usize>| p.map_or("other memory".into(), |i| param_name(f, i));
    let mut seen = BTreeSet::new();
    let mut pairs = 0;
    for w in out.accesses.iter().filter(|a| a.write) {
        for x in &out.accesses {
            if w.param == x.param || !(noalias(w.param) || noalias(x.param)) {
                continue;
            }
            pairs += 1;
            if pairs > MAX_PAIRS {
                return Err("too many memory accesses to check for overlap".into());
            }
            let apart = or(&ule(&add(&w.addr, &u64c(w.size)), &x.addr), &ule(&add(&x.addr, &u64c(x.size)), &w.addr));
            *pre = and(pre, &implies(&and(&w.cond, &x.cond), &apart));
            let mut names = [name(w.param), name(x.param)];
            names.sort();
            seen.insert(names);
        }
    }
    notes.extend(seen.into_iter().map(|[x, y]| format!("{x} and {y} do not overlap ({})", side.label)));
    Ok(())
}

fn conflict(a: &Val, b: &Val) -> (Bool, Bool) {
    match (a, b) {
        (Val::Int(x, p), Val::Int(y, q)) => value_conflict(&not(&x.eq(y)), p, q),
        (Val::Ptr(x), Val::Ptr(y)) => value_conflict(&not(&exec::eq_ptr(x, y)), &x.poison, &y.poison),
        (Val::Agg(x), Val::Agg(y)) => x.iter().zip(y).fold((ff(), ff()), |(d, u), (x, y)| {
            let (d2, u2) = conflict(x, y);
            (or(&d, &d2), or(&u, &u2))
        }),
        _ => (tt(), ff()),
    }
}

/// (both defined and different, defined on one side only)
fn value_conflict(differ: &Bool, p: &Bool, q: &Bool) -> (Bool, Bool) {
    (and(differ, &and(&not(p), &not(q))), not(&ite_bool(p, q, &not(q))))
}

fn returns_local(v: &Val) -> bool {
    match v {
        Val::Ptr(p) => p.targets.iter().any(|t| matches!(t.base, Base::Object(_))),
        Val::Agg(vs) => vs.iter().any(returns_local),
        Val::Int(..) => false,
    }
}

impl<'a> Query<'a> {
    fn new(a: Side<'a>, b: Side<'a>, proven: &Proven, unwind: u32) -> Res<Query<'a>> {
        let (fa, fb) = (find(&a)?, find(&b)?);
        let (sa, sb) = (signature(a.module, fa), signature(b.module, fb));
        if sa != sb || fa.vararg || fb.vararg {
            return Err(format!("signatures differ: {} has {sa}, {} has {sb}", a.label, b.label));
        }
        let mut args = vec![];
        for (i, p) in fa.params.iter().enumerate() {
            args.push(match a.module.resolve(&p.ty) {
                Type::Int(w) => Val::int(BV::new_const(format!("arg{i}"), *w)),
                Type::Ptr => Val::ptr(Ptr::new(Base::Caller(Some(i)), BV::new_const(format!("arg{i}"), 64))),
                t => return Err(format!("parameter of type {t} is not supported")),
            });
        }
        let mut pre = tt();
        let mut assumptions = vec![];
        promises(&a, fa, &args, &mut pre, &mut assumptions)?;
        promises(&b, fb, &args, &mut pre, &mut assumptions)?;
        let run = |s: &Side<'a>, f: &'a Function, proven| {
            let out = exec::run(s.module, f, args.clone(), unwind, proven).map_err(|e| format!("{}: {e}", s.label))?;
            if out.ret.as_ref().and_then(|r| r.1.as_ref()).is_some_and(returns_local) {
                return Err(format!("{}: returns the address of its own data", s.label));
            }
            Ok(out)
        };
        let out = [run(&a, fa, &proven.a)?, run(&b, fb, &proven.b)?];
        no_overlap(&a, fa, &out[0], &mut pre, &mut assumptions)?;
        no_overlap(&b, fb, &out[1], &mut pre, &mut assumptions)?;
        for ax in out.iter().flat_map(|o| &o.axioms) {
            pre = and(&pre, ax);
        }
        assumptions.sort();
        assumptions.dedup();
        Ok(Query { sides: [a, b], funcs: [fa, fb], args, out, pre, assumptions })
    }

    fn kinds(&self, i: usize) -> Kinds {
        let o = &self.out[i];
        let ret = o.ret.as_ref().map_or_else(ff, |r| r.0.clone());
        let undef = not(&or(&ret, &o.abort));
        Kinds { ret, abort: o.abort.clone(), undef }
    }

    fn touches_memory(&self) -> bool {
        self.out.iter().any(|o| !o.accesses.is_empty()) || self.assumptions.iter().any(|a| a.contains("valid bytes"))
    }

    fn solver(&self, timeout: Duration) -> Solver {
        let logic = match (self.touches_memory(), self.out.iter().any(|o| !o.reused.is_empty())) {
            (true, _) => "QF_AUFBV",
            (false, true) => "QF_UFBV",
            (false, false) => "QF_BV",
        };
        let s = Solver::new_for_logic(logic).unwrap_or_default();
        let mut p = Params::new();
        p.set_u32("timeout", timeout.as_millis().clamp(1, u32::MAX as u128) as u32);
        let _ = s.set_params(&p);
        s
    }

    fn ask(&self, deadline: Instant, conds: &[&Bool]) -> (SatResult, Option<Model>) {
        let all = all(conds.iter().copied()).simplify();
        match all.as_bool() {
            Some(false) => return (SatResult::Unsat, None),
            _ if Instant::now() >= deadline => return (SatResult::Unknown, None),
            _ => {}
        }
        let s = self.solver(deadline - Instant::now());
        s.assert(&all);
        let r = s.check();
        let m = if r == SatResult::Sat { s.get_model() } else { None };
        (r, m)
    }

    fn covers_everything(&self, opts: &Options) -> bool {
        let deadline = Instant::now() + opts.timeout.min(COVERAGE_TIMEOUT);
        let bound = or(&self.out[0].bound, &self.out[1].bound);
        self.ask(deadline, &[&self.pre, &bound]).0 == SatResult::Unsat
    }

    fn solve(&self, opts: &Options, unwind: u32) -> Report {
        let verdict = self.verdict(opts, unwind).unwrap_or_else(Verdict::Unknown);
        let plain = self.assumptions.is_empty() && !self.touches_memory() && self.out.iter().all(|o| !o.nondet);
        let reusable = (verdict == Verdict::Proved && !opts.ignore_undefined && plain).then(|| {
            // Both sides behave the same, so asking about one is enough.
            let deadline = Instant::now() + opts.timeout;
            self.ask(deadline, &[&not(&self.kinds(0).ret)]).0 == SatResult::Unsat
        });
        Report {
            verdict,
            assumptions: self.assumptions.clone(),
            reused: self.out.iter().flat_map(|o| o.reused.iter().cloned()).collect(),
            reusable,
        }
    }

    fn verdict(&self, opts: &Options, unwind: u32) -> Res<Verdict> {
        let deadline = Instant::now() + opts.timeout;
        let too_slow = || format!("no answer within {:?}", opts.timeout);
        let [a, b] = [self.kinds(0), self.kinds(1)];
        let bound = or(&self.out[0].bound, &self.out[1].bound);
        let gave_up = any(self.out.iter().flat_map(|o| o.gave_up.iter().map(|g| &g.0)));
        let covered = not(&or(&bound, &gave_up));

        // Differences between two defined results, and definedness mismatches.
        let mut differ = or(&and(&a.ret, &b.abort), &and(&a.abort, &b.ret));
        let mut undef = not(&ite_bool(&a.undef, &b.undef, &not(&b.undef)));
        if let (Some((_, va, sa)), Some((_, vb, sb))) = (&self.out[0].ret, &self.out[1].ret) {
            let both = and(&a.ret, &b.ret);
            if let (Some(va), Some(vb)) = (va, vb) {
                let (d, u) = conflict(va, vb);
                differ = or(&differ, &and(&both, &d));
                undef = or(&undef, &and(&both, &u));
            }
            if sa.caller != sb.caller || sa.caller_poison.is_some() || sb.caller_poison.is_some() {
                // Some address, chosen by the solver, whose final contents differ.
                let at = BV::new_const("where", 64);
                let bytes = not(&eq(&sa.byte_at(&at), &sb.byte_at(&at)));
                let (d, u) = value_conflict(&bytes, &sa.poison_at(&at), &sb.poison_at(&at));
                differ = or(&differ, &and(&both, &d));
                undef = or(&undef, &and(&both, &u));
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
                    let base = all([&self.pre, &covered, cond]);
                    let m = self.nicer_model(&base).or(m).ok_or("solver gave no model")?;
                    return self.explain(&m, only_undef, opts);
                }
            }
        }
        if undecided {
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
        match self.ask(deadline, &[&self.pre, &bound]).0 {
            SatResult::Unsat => Ok(Verdict::Proved),
            _ => Ok(Verdict::ProvedUpTo(unwind)),
        }
    }

    /// Looks for a counterexample with small numbers and tidy addresses.
    fn nicer_model(&self, base: &Bool) -> Option<Model> {
        let mut small = tt();
        let mut tidy = tt();
        for (i, a) in self.args.iter().enumerate() {
            match a {
                Val::Int(b, _) if b.width() > 8 => {
                    let v = b.bv();
                    let c = |n: i64| constant(&n.to_string(), b.width()).unwrap();
                    small = and(&small, &and(&v.bvsge(&c(-100)), &v.bvsle(&c(100))));
                }
                Val::Ptr(p) => tidy = and(&tidy, &eq(&p.targets[0].off, &u64c(0x100000 * (i as u64 + 1)))),
                _ => {}
            }
        }
        let quick = || Instant::now() + Duration::from_secs(2);
        [and(&small, &tidy), small.clone(), tidy.clone()]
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
        let mut results = [0, 1].map(|i| self.describe(&predicted[i], &memory, m));
        let nondet = self.out.iter().any(|o| o.nondet);

        // Proven functions are opaque here, so their results are made up.
        let opaque = self.out.iter().any(|o| !o.reused.is_empty());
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
                if x == y {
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
                    if !nondet && !agrees(n, p) {
                        return Err(format!("the model and a native run disagree on {}", self.show_inputs(m, &memory)));
                    }
                }
            }
        }
        if let (Some(why), true) = (&unconfirmed, nondet) {
            return Err(format!("possible difference on {} that could not be confirmed: {why}", self.show_inputs(m, &memory)));
        }
        if undefined && nondet && !predicted.contains(&Predicted::Undefined) {
            return Err("results may differ in bits that are not initialised".into());
        }
        Ok(Verdict::Different(Counterexample { inputs: self.inputs(m, &memory), results, undefined, unconfirmed }))
    }

    fn native(&self, i: usize, m: &Model, memory: &[(u64, u8)], opts: &Options) -> Res<Native> {
        let (side, f) = (&self.sides[i], self.funcs[i]);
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
            let Some(v) = self.arg_bits(a, m) else { continue };
            out.push(match a {
                Val::Int(b, _) => (name, show_number(v, b.width())),
                _ => {
                    let what = self.pointee(i, m, &bytes);
                    (name, format!("{v:#x}{what}"))
                }
            });
        }
        out
    }

    /// Shows memory behind a pointer argument, split the way the code reads it.
    fn pointee(&self, param: usize, m: &Model, bytes: &BTreeMap<u64, u8>) -> String {
        let mut seen: BTreeMap<u64, u64> = BTreeMap::new();
        for acc in self.out.iter().flat_map(|o| &o.accesses).filter(|a| a.param == Some(param)) {
            if m.eval(&acc.cond, true).is_some_and(|c| is_true(&c)) {
                if let Some(at) = m.eval(&acc.addr, true).and_then(|a| a.as_u64()) {
                    let n = seen.entry(at).or_insert(acc.size);
                    *n = (*n).max(acc.size);
                }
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

    fn describe(&self, p: &Predicted, memory: &[(u64, u8)], _m: &Model) -> String {
        match p {
            Predicted::Aborted => "panics/aborts".into(),
            Predicted::Undefined => "undefined behaviour".into(),
            Predicted::Unknown => "unknown".into(),
            Predicted::Returned { value, memory: after } => self.describe_return(*value, after, memory),
        }
    }

    fn describe_native(&self, n: &Native, memory: &[(u64, u8)]) -> String {
        match n {
            Native::Returned { value, memory: after } => self.describe_return(Some(u128::from(*value)), after, memory),
            Native::Aborted => "panics/aborts".into(),
            Native::Crashed(s) => format!("crashes (signal {s})"),
            Native::TimedOut => "does not finish".into(),
        }
    }

    fn describe_return(&self, value: Option<u128>, after: &[u8], before: &[(u64, u8)]) -> String {
        let ret = self.sides[0].module.resolve(&self.funcs[0].ret);
        let mut s = match (ret, value) {
            (Type::Int(w), Some(v)) => format!("returns {}", show_number(v, *w)),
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

fn agrees(n: &Native, p: &Predicted) -> bool {
    match (n, p) {
        (Native::Returned { value, memory }, Predicted::Returned { value: v, memory: mem }) => {
            v.is_none_or(|v| v == u128::from(*value)) && memory == mem
        }
        (Native::Aborted, Predicted::Aborted) => true,
        _ => false,
    }
}

/// Prepares registers for a call, or explains why it cannot be made this way.
pub fn native_input(m: &Module, f: &Function, args: &[u64], memory: &[(u64, u8)]) -> Res<Input> {
    let simple = |t: &Type| matches!(m.resolve(t), Type::Int(1..=64) | Type::Ptr | Type::Void);
    if args.len() > replay::MAX_ARGS || !f.params.iter().all(|p| simple(&p.ty)) || !simple(&f.ret) {
        return Err("this signature cannot be called natively yet".into());
    }
    if let Some(cc) = &f.ret_attrs.convention {
        return Err(format!("calling convention {cc} cannot be called natively"));
    }
    let args = f
        .params
        .iter()
        .zip(args)
        .map(|(p, &v)| match m.resolve(&p.ty) {
            Type::Int(w) if *w < 64 && p.attrs.signext => ((v << (64 - w)) as i64 >> (64 - w)) as u64,
            _ => v,
        })
        .collect();
    Ok(Input { args, memory: memory.to_vec() })
}

/// Drops the return register's unspecified upper bits.
pub fn narrow(m: &Module, f: &Function, n: Native) -> Native {
    match (n, m.resolve(&f.ret)) {
        (Native::Returned { memory, .. }, Type::Void) => Native::Returned { value: 0, memory },
        (Native::Returned { value, memory }, Type::Int(w)) if *w < 64 => Native::Returned { value: value & ((1 << w) - 1), memory },
        (n, _) => n,
    }
}

/// Predicts what one function does on concrete inputs. Used to test the model
/// against native execution.
pub struct Predictor<'a> {
    query: Query<'a>,
}

impl<'a> Predictor<'a> {
    pub fn new(side: Side<'a>, unwind: u32) -> Res<Self> {
        Ok(Predictor { query: Query::new(side, side, &Proven::default(), unwind)? })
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
