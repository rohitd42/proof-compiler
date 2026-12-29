//! Symbolic executor: turns a function into one formula covering all its paths.
//!
//! Loops are unrolled up to a bound and paths are joined with if-then-else. Every
//! input ends in exactly one outcome. Undefined behaviour is whatever is left
//! once all the other outcomes are accounted for.

use crate::cfg::{Cfg, Elem};
use crate::float::{self, Floats};
use crate::ir::*;
use crate::memory::*;
use crate::names;
use crate::print;
use crate::shared::Shared;
use crate::vector::{lane, map, zip};
use crate::sym::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::time::Instant;
use z3::ast::{BV, Bool};
use z3::ast::{Array, Ast};
use z3::{Params, SatResult, Solver};

/// `Err` says what could not be modelled; it ends the current path.
pub type Res<T> = Result<T, String>;

/// Limit on executed blocks, so nested loops cannot unroll without end.
const MAX_BLOCKS: usize = 30_000;

const ALONE: &str = "no other thread interferes";

/// A function already proven equal on both sides.
#[derive(Clone, Debug)]
pub struct Known {
    /// Name shared by both sides.
    pub common: String,
    /// Always returns: never panics, is never undefined and never runs forever.
    pub total: bool,
}

/// Everything that can happen between two points of a function.
pub struct Outcome {
    /// Condition, return value and final state of a normal return.
    pub ret: Option<(Bool, Option<Val>, State)>,
    pub abort: End,
    /// Runs forever inside a call.
    pub diverge: End,
    /// Needs more loop iterations than were unrolled.
    pub bound: Bool,
    /// Reached something the model does not cover.
    pub gave_up: Vec<(Bool, String)>,
    pub accesses: Vec<Access>,
    /// States in which a cut point was reached.
    pub arrivals: BTreeMap<usize, Frame>,
    /// Known to end in undefined behaviour, though a cut point comes first.
    pub doomed: Bool,
}

/// A way to stop without returning, and what was done to the world before that.
#[derive(Clone)]
pub struct End {
    pub cond: Bool,
    pub history: BV,
}

impl End {
    fn never() -> End {
        End { cond: ff(), history: State::new().history }
    }
    pub fn add(&mut self, st: &State, also: &Bool) {
        let c = and(&st.path.cond(), also);
        self.history = if is_false(&self.cond) { st.history.clone() } else { ite(&c, &st.history, &self.history) };
        self.cond = or(&self.cond, &c);
    }
}

/// What the executor needs to know besides the code.
#[derive(Clone, Copy)]
pub struct Setup<'m> {
    pub unwind: u32,
    pub proven: &'m HashMap<String, Known>,
    /// Functions that both sides call and neither defines.
    pub externals: &'m BTreeSet<String>,
    /// Changeable global variables that both sides have, by plain name.
    pub globals: &'m BTreeSet<String>,
    /// Global variables that start with the values their definitions give, because
    /// those differ between the sides.
    pub fresh: &'m BTreeSet<String>,
    /// Assume no other thread touches shared memory.
    pub alone: bool,
    pub deadline: Instant,
    pub exact_floats: bool,
    /// Treat products and quotients of two unknowns as unknown functions of the
    /// operands. What holds for every function holds for the real ones.
    pub opaque: bool,
    /// Treat recursive calls, given this common name, and memory operations of
    /// unknown length as unknown functions instead of unrolling them.
    pub summarize: Option<&'m str>,
}

/// Why a bound was needed.
#[derive(Default)]
pub struct Unbounded {
    /// Heads of loops in the function itself.
    pub heads: BTreeSet<usize>,
    /// A loop or recursion inside another function.
    pub elsewhere: Option<String>,
}

impl Unbounded {
    pub fn any(&self) -> bool {
        !self.heads.is_empty() || self.elsewhere.is_some()
    }
}

/// Something visible from outside, kept to explain differences.
pub struct Event {
    pub cond: Bool,
    /// The part of the condition that is not about the path taken.
    pub guard: Bool,
    pub what: String,
    pub args: Vec<BV>,
}

pub struct Exec<'m> {
    pub m: &'m Module,
    pub setup: Setup<'m>,
    pub objects: Vec<Object>,
    /// Facts about values the executor invented.
    pub axioms: Vec<Bool>,
    pub accesses: Vec<Access>,
    /// Some values were chosen arbitrarily, so a difference may not be real.
    pub nondet_used: bool,
    pub aborts: End,
    diverges: End,
    pub bounds: Bool,
    pub gave_up: Vec<(Bool, String)>,
    /// Proven functions that were used without looking inside.
    pub reused: BTreeSet<String>,
    pub floats: Floats,
    /// Heap objects whose address was stored where others can see it.
    pub escaped: BTreeSet<u32>,
    /// Local objects handed to outside code, in the order that happened.
    pub shared: Vec<Shared>,
    /// Atomic operations were treated as events other threads take part in.
    pub synced: bool,
    /// Paths on which a call threw, on their way to whoever catches it.
    pub thrown: Vec<State>,
    pub allocations: u32,
    pub log: Vec<Event>,
    /// Assumptions made along the way, in words.
    pub notes: BTreeSet<String>,
    /// Global variables, output, or freeing: effects besides memory accesses.
    pub effects: bool,
    /// Some of that was more than printing.
    pub outside: bool,
    /// Other code ran that could see or change global variables.
    pub called_out: bool,
    /// Global variables the code itself uses, not just code it calls.
    pub mentioned: BTreeSet<String>,
    /// Variables only this side has that it wrote to.
    pub changed_alone: BTreeSet<String>,
    /// The function calls itself and the call was summarised.
    pub recursed: bool,
    /// Some product or quotient was treated as an unknown function.
    pub opaque_used: bool,
    pub unbounded: Unbounded,
    /// Stack slots and allocations made since this was last cleared, and those a
    /// previous run made at the same places.
    pub made: Vec<u32>,
    pub replay: Vec<u32>,
    /// Blocks of the outermost function where execution pauses.
    pub cuts: BTreeSet<usize>,
    /// How many times to get to a cut before pausing there, if not once.
    pub limits: BTreeMap<usize, u32>,
    globals: HashMap<String, u32>,
    cfgs: HashMap<String, Rc<Cfg>>,
    calls: Vec<String>,
    blocks_run: usize,
    /// Name for arbitrary values. Those chosen after a cut are not fixed values.
    choices: &'static str,
}

pub type Env = Vec<Option<Val>>;

#[derive(Clone)]
pub struct Frame {
    pub st: State,
    pub env: Env,
}

struct Run<'f> {
    f: &'f Function,
    cfg: Rc<Cfg>,
    pending: Vec<Vec<Frame>>,
    arrivals: BTreeMap<usize, Vec<Frame>>,
    /// Times each cut block was executed, not counting where this run resumed.
    passed: BTreeMap<usize, i64>,
    returns: Option<(State, Option<Val>)>,
    /// Loops being executed, and whether leaving them depended on the input.
    loops: Vec<(Rc<BTreeSet<usize>>, bool)>,
}

enum Next {
    Continue,
    Stop,
}

/// Whether `v` lies in one of the half-open, possibly wrapping ranges.
pub fn in_range(v: &BV, range: &Range) -> Res<Bool> {
    let w = v.get_size();
    let mut out = ff();
    for (lo, hi) in range {
        let lo = constant(lo, w).ok_or("bad range")?;
        let hi = constant(hi, w).ok_or("bad range")?;
        // Shifting by `lo` turns a wrapping range into a plain comparison.
        let off = bv2(v, &lo, |a, b| a.bvsub(b));
        out = or(&out, &ult(&off, &bv2(&hi, &lo, |a, b| a.bvsub(b))));
    }
    Ok(out)
}

impl<'m> Exec<'m> {
    pub fn new(m: &'m Module, setup: Setup<'m>) -> Exec<'m> {
        Exec {
            m,
            setup,
            objects: vec![],
            axioms: vec![],
            accesses: vec![],
            nondet_used: false,
            aborts: End::never(),
            diverges: End::never(),
            bounds: ff(),
            gave_up: vec![],
            reused: BTreeSet::new(),
            floats: Floats::new(setup.exact_floats),
            escaped: BTreeSet::new(),
            shared: vec![],
            synced: false,
            thrown: vec![],
            allocations: 0,
            log: vec![],
            notes: BTreeSet::new(),
            effects: false,
            outside: false,
            called_out: false,
            mentioned: BTreeSet::new(),
            changed_alone: BTreeSet::new(),
            recursed: false,
            opaque_used: false,
            unbounded: Unbounded::default(),
            made: vec![],
            replay: vec![],
            cuts: BTreeSet::new(),
            limits: BTreeMap::new(),
            globals: HashMap::new(),
            cfgs: HashMap::new(),
            calls: vec![],
            blocks_run: 0,
            choices: "any",
        }
    }

    pub fn nondet(&mut self, width: u32) -> BV {
        self.nondet_used = true;
        BV::fresh_const(self.choices, width)
    }

    pub fn cfg(&mut self, f: &Function) -> Res<Rc<Cfg>> {
        if let Some(c) = self.cfgs.get(&f.name) {
            return Ok(c.clone());
        }
        let c = Rc::new(Cfg::new(f)?);
        self.cfgs.insert(f.name.clone(), c.clone());
        Ok(c)
    }

    /// Runs from the start of a function until it ends or reaches a cut point.
    pub fn begin(&mut self, f: &'m Function, args: Vec<Val>) -> Res<Outcome> {
        let mut env = vec![None; f.reg_names.len()];
        for (p, a) in f.params.iter().zip(args) {
            env[p.reg] = Some(a);
        }
        self.choices = "any";
        let mut st = State::new();
        for p in &f.params {
            if let (Some(t), Some(Val::Ptr(at))) = (&p.attrs.byval, env[p.reg].clone()) {
                env[p.reg] = Some(self.copy_of(t, p.attrs.align, &at, &mut st)?);
            }
        }
        self.segment(f, 0, Frame { st, env })
    }

    /// Runs from a cut point until the function ends or reaches a cut point again.
    pub fn resume(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Outcome> {
        self.choices = "cut any";
        self.segment(f, at, fr)
    }

    fn segment(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Outcome> {
        self.blocks_run = 0;
        let run = self.walk(f, at, fr)?;
        // Nobody here caught these. A caller might, so it is not the same as an abort.
        for mut st in std::mem::take(&mut self.thrown) {
            if !f.attrs.nounwind {
                let what = st.caught.clone();
                self.event(&mut st, "throws an exception", &[&what], &tt());
            }
            self.aborts.add(&st, &tt());
        }
        let live = self.cfg(f)?;
        let mut arrivals = BTreeMap::new();
        for (cut, frames) in run.arrivals {
            arrivals.insert(cut, self.merge(&live.live_in[cut], frames)?);
        }
        Ok(Outcome {
            ret: run.returns.map(|(st, v)| {
                // Returning poison as a plain value means the result is undefined.
                let bad = match &v {
                    Some(Val::Agg(_)) | None => ff(),
                    Some(v) => v.poison(),
                };
                (and(&st.path.cond(), &not(&bad)), v, st)
            }),
            abort: std::mem::replace(&mut self.aborts, End::never()),
            diverge: std::mem::replace(&mut self.diverges, End::never()),
            bound: std::mem::replace(&mut self.bounds, ff()),
            gave_up: std::mem::take(&mut self.gave_up),
            accesses: std::mem::take(&mut self.accesses),
            arrivals,
            doomed: ff(),
        })
    }

    fn walk(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Run<'m>> {
        let cfg = self.cfg(f)?;
        let mut run = Run { f, cfg: cfg.clone(), pending: vec![], arrivals: BTreeMap::new(), passed: BTreeMap::new(), returns: None, loops: vec![] };
        if self.calls.is_empty() && self.cuts.contains(&at) {
            run.passed.insert(at, -1);
        }
        run.pending.resize_with(f.blocks.len(), Vec::new);
        run.pending[at].push(fr);
        self.calls.push(f.name.clone());
        let done = self.elems(&mut run, &cfg.order);
        self.calls.pop();
        done.map(|()| run)
    }

    fn function(&mut self, f: &'m Function, args: Vec<Val>, st: State) -> Res<Option<(State, Option<Val>)>> {
        let mut env = vec![None; f.reg_names.len()];
        for (p, a) in f.params.iter().zip(args) {
            env[p.reg] = Some(a);
        }
        let first_local = self.made.len();
        let first_thrown = self.thrown.len();
        let run = self.walk(f, 0, Frame { st, env })?;
        let locals: BTreeSet<u32> = self.made[first_local..].iter().copied().collect();
        for &id in &locals {
            let o = &mut self.objects[id as usize];
            o.reused |= o.kind == Kind::Stack;
        }
        // Stack slots die with the function; using them later is undefined.
        let objects = &self.objects;
        let end = |st: &mut State| st.objects.retain(|id, _| !locals.contains(id) || objects[*id as usize].kind != Kind::Stack);
        self.thrown[first_thrown..].iter_mut().for_each(end);
        if f.attrs.nounwind {
            // Trying to leave a function that promised not to throw ends the program.
            for st in self.thrown.split_off(first_thrown) {
                self.aborts.add(&st, &tt());
            }
        }
        Ok(run.returns.map(|(mut st, v)| {
            end(&mut st);
            (st, v)
        }))
    }

    fn merge(&mut self, live: &BTreeSet<Reg>, frames: Vec<Frame>) -> Res<Frame> {
        let mut frames = frames.into_iter();
        let mut fr = frames.next().ok_or("nothing to merge")?;
        for other in frames {
            let (st, c) = State::join(&fr.st, &other.st, &self.objects);
            let mut env = vec![None; fr.env.len()];
            for &r in live {
                env[r] = match (&fr.env[r], &other.env[r]) {
                    (Some(x), Some(y)) => Some(Val::ite(&c, y, x)?),
                    // Defined on one path only: SSA guarantees the other cannot use it.
                    (x, y) => x.clone().or_else(|| y.clone()),
                };
            }
            fr = Frame { st, env };
        }
        Ok(fr)
    }

    fn elems(&mut self, run: &mut Run<'m>, elems: &[Elem]) -> Res<()> {
        for e in elems {
            match e {
                Elem::Block(b) => self.block(run, *b)?,
                Elem::Loop { head, body, blocks } => {
                    let mut spent = 0;
                    while blocks.iter().any(|&b| !run.pending[b].is_empty()) {
                        if spent > self.setup.unwind {
                            if run.f.name == self.calls[0] {
                                self.unbounded.heads.insert(*head);
                            } else {
                                self.unbounded.elsewhere = Some(run.f.name.clone());
                            }
                            for &b in blocks.iter() {
                                for fr in run.pending[b].drain(..) {
                                    self.bounds = or(&self.bounds, &fr.st.path.cond());
                                }
                            }
                            break;
                        }
                        run.loops.push((blocks.clone(), false));
                        self.block(run, *head)?;
                        self.elems(run, body)?;
                        // Iterations of a constant-length loop come for free.
                        spent += u32::from(run.loops.pop().unwrap().1);
                    }
                }
            }
        }
        Ok(())
    }

    fn block(&mut self, run: &mut Run<'m>, b: usize) -> Res<()> {
        let incoming = std::mem::take(&mut run.pending[b]);
        if incoming.is_empty() {
            return Ok(());
        }
        if self.calls.len() == 1 && self.cuts.contains(&b) {
            *run.passed.entry(b).or_default() += 1;
        }
        self.blocks_run += 1;
        if self.blocks_run > MAX_BLOCKS {
            return Err(format!("function too large to unroll ({MAX_BLOCKS} blocks)"));
        }
        if Instant::now() > self.setup.deadline {
            return Err("out of time while unrolling".into());
        }
        let cfg = run.cfg.clone();
        let mut fr = self.merge(&cfg.live_in[b], incoming)?;
        let f = run.f;
        for inst in &f.blocks[b].insts {
            if fr.st.path.dead() {
                return Ok(());
            }
            match self.inst(run, b, inst, &mut fr) {
                Ok(Next::Continue) => {}
                Ok(Next::Stop) => return Ok(()),
                Err(why) => {
                    self.gave_up.push((fr.st.path.cond(), why));
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    fn jump(&mut self, run: &mut Run<'m>, from: usize, to: &str, st: State, env: &Env) -> Res<()> {
        if st.path.dead() {
            return Ok(());
        }
        let to = run.cfg.index[to];
        let from = &run.f.blocks[from].name;
        let mut out = env.clone();
        let mut st = st;
        for inst in &run.f.blocks[to].insts {
            let Op::Phi(ty, incoming) = &inst.op else { break };
            let (v, _) = incoming.iter().find(|(_, b)| b == from).ok_or("phi without a matching edge")?;
            // Read from `env`, not `out`: phis take effect simultaneously.
            let v = self.value(ty, v, env, &mut st)?;
            out[inst.dst.ok_or("phi without a result")?] = Some(v);
        }
        let fr = Frame { st, env: out };
        let times = run.passed.get(&to).copied().unwrap_or(0) + 1;
        if self.calls.len() == 1 && self.cuts.contains(&to) && times >= self.limits.get(&to).copied().unwrap_or(1).into() {
            run.arrivals.entry(to).or_default().push(fr);
        } else {
            run.pending[to].push(fr);
        }
        Ok(())
    }

    fn mark_exits(&self, run: &mut Run<'m>, targets: &[&str]) {
        let ids: Vec<usize> = targets.iter().map(|t| run.cfg.index[*t]).collect();
        for (blocks, flag) in &mut run.loops {
            let inside = ids.iter().filter(|b| blocks.contains(b)).count();
            *flag |= inside != 0 && inside != ids.len();
        }
    }

    fn inst(&mut self, run: &mut Run<'m>, b: usize, inst: &'m Inst, fr: &mut Frame) -> Res<Next> {
        let set = |fr: &mut Frame, v: Val| {
            if let Some(r) = inst.dst {
                fr.env[r] = Some(v);
            }
            Ok(Next::Continue)
        };
        match &inst.op {
            Op::Phi(..) | Op::Nop => Ok(Next::Continue),
            Op::Unsupported(why) => Err(why.clone()),
            Op::Unreachable => Ok(Next::Stop),
            Op::Br(t) => {
                self.jump(run, b, t, fr.st.clone(), &fr.env)?;
                Ok(Next::Stop)
            }
            Op::CondBr(c, t, f) => {
                let c = self.value(&Type::Int(1), c, &fr.env, &mut fr.st)?;
                let Val::Int(bits, poison) = &c else { return Err("branch on a non-integer".into()) };
                fr.st.path.push(&not(poison));
                let c = bits.bool();
                if t != f && c.as_bool().is_none() {
                    self.mark_exits(run, &[t, f]);
                }
                for (cond, to) in [(c.clone(), t), (not(&c), f)] {
                    let mut st = fr.st.clone();
                    st.path.push(&cond);
                    self.jump(run, b, to, st, &fr.env)?;
                }
                Ok(Next::Stop)
            }
            Op::Switch((ty, v), default, cases) => {
                let v = self.value(ty, v, &fr.env, &mut fr.st)?;
                let Val::Int(bits, poison) = &v else { return Err("switch on a non-integer".into()) };
                fr.st.path.push(&not(poison));
                let x = bits.bv();
                if !is_num(&x) {
                    self.mark_exits(run, &run.f.blocks[b].successors());
                }
                // One edge per distinct target keeps the later join small.
                let mut edges: Vec<(&str, Bool)> = vec![];
                let mut rest = tt();
                for (k, to) in cases {
                    let Val::Int(k, _) = self.value(ty, k, &fr.env, &mut fr.st)? else { return Err("switch case".into()) };
                    let hit = eq(&x, &k.bv());
                    rest = and(&rest, &not(&hit));
                    match edges.iter_mut().find(|e| e.0 == to) {
                        Some(e) => e.1 = or(&e.1, &hit),
                        None => edges.push((to, hit)),
                    }
                }
                match edges.iter_mut().find(|e| e.0 == default) {
                    Some(e) => e.1 = or(&e.1, &rest),
                    None => edges.push((default, rest)),
                }
                for (to, cond) in edges {
                    let mut st = fr.st.clone();
                    st.path.push(&cond);
                    self.jump(run, b, to, st, &fr.env)?;
                }
                Ok(Next::Stop)
            }
            Op::Ret(v) => {
                let v = match v {
                    None => None,
                    Some((ty, v)) => {
                        let v = self.value(ty, v, &fr.env, &mut fr.st)?;
                        Some(self.promise(&v, &run.f.ret_attrs, &mut fr.st)?)
                    }
                };
                run.returns = Some(match run.returns.take() {
                    None => (fr.st.clone(), v),
                    Some((st, old)) => {
                        let (st, c) = State::join(&st, &fr.st, &self.objects);
                        let v = match (&old, &v) {
                            (Some(x), Some(y)) => Some(Val::ite(&c, y, x)?),
                            _ => None,
                        };
                        (st, v)
                    }
                });
                Ok(Next::Stop)
            }
            Op::Load { access, ty, ptr, align, noundef, nonnull, range } => {
                let p = self.pointer(ptr, fr)?;
                let n = self.m.store_size(ty)?;
                let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
                let mut cells = self.read_cells(&mut fr.st, &p, n, align, &tt())?;
                if self.is_symbolic(&p) {
                    // Using heap memory that was never written is undefined.
                    for c in &mut cells {
                        if let Cell::Byte { undef, .. } = c {
                            fr.st.path.push(&not(undef));
                            *undef = ff();
                        }
                    }
                }
                let v = match self.watched_load(access, &p, ty, &mut fr.st)? {
                    Some(v) => v,
                    None => self.decode(ty, &cells, *noundef)?,
                };
                let attrs = Attrs { noundef: *noundef, nonnull: *nonnull, range: range.clone(), ..Attrs::default() };
                let v = self.promise(&v, &attrs, &mut fr.st)?;
                set(fr, v)
            }
            Op::Store { access, ty, value, ptr, align } => {
                let p = self.pointer(ptr, fr)?;
                let v = self.value(ty, value, &fr.env, &mut fr.st)?;
                let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
                let cells = self.encode(ty, &v)?;
                if !self.watched_store(access, &p, ty, &v, align, &mut fr.st)? {
                    self.write_cells(&mut fr.st, &p, &cells, align, &tt())?;
                }
                Ok(Next::Continue)
            }
            Op::Fence(order) => {
                if self.setup.alone {
                    self.notes.insert(ALONE.into());
                } else {
                    self.synchronise(&format!("fence {order}"), None, &[], &mut fr.st)?;
                }
                Ok(Next::Continue)
            }
            Op::Alloca { ty, count, align } => {
                let count = match count {
                    None => u64c(1),
                    Some((t, v)) => match self.value(t, v, &fr.env, &mut fr.st)? {
                        Val::Int(b, p) => {
                            fr.st.path.push(&not(&p));
                            trunc(&zext(&b.bv(), 64), 64)
                        }
                        _ => return Err("stack allocation size".into()),
                    },
                };
                let one = self.m.size_of(ty)?;
                let size = bv2(&count, &u64c(one), |a, b| a.bvmul(b));
                if !is_num(&size) {
                    // Any larger and the stack overflows, which has no meaning.
                    fr.st.path.push(&ule(&count, &u64c((1 << 40) / one.max(1))));
                }
                let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
                let small = size.as_u64().filter(|n| *n <= MAX_BYTES);
                let id = self.new_object(Kind::Stack, size, align, None);
                // Slots that are needed at different times may share a place.
                let ends = |i: &Inst| matches!(&i.op, Op::Call(c) if matches!(&c.callee, Value::Global(n) if n.starts_with("llvm.lifetime.end")));
                self.objects[id as usize].reused |= run.f.blocks.iter().any(|b| b.insts.iter().any(ends));
                fr.st.objects.insert(id, Content { data: Data::blank(small, false), live: tt() });
                set(fr, Val::ptr(Ptr::new(Base::Object(id), u64c(0))))
            }
            Op::AtomicRmw { op, ptr, ty, value, order } => {
                let p = self.pointer(ptr, fr)?;
                let (n, align) = (self.m.store_size(ty)?, self.m.align_of(ty)?);
                let cells = self.read_cells(&mut fr.st, &p, n, align, &tt())?;
                let old = self.decode(ty, &cells, true)?;
                let v = self.value(ty, value, &fr.env, &mut fr.st)?;
                if self.others_watch(&p) {
                    self.check(&mut fr.st, &p, n, align, true, &tt())?;
                    self.synchronise(&format!("atomic {op:?} {order} {n}"), Some(&p), &[&v], &mut fr.st)?;
                    let old = self.answer_of("atomic value", ty, &fr.st)?;
                    return set(fr, old);
                }
                let new = match (op, &old, &v) {
                    (Rmw::Xchg, ..) => v,
                    (_, Val::Int(x, p), Val::Int(y, q)) => {
                        let (a, b) = (x.bv(), y.bv());
                        let min = |c: Bool| ite(&c, &a, &b);
                        let r = match op {
                            Rmw::Add => add(&a, &b),
                            Rmw::Sub => bv2(&a, &b, |a, b| a.bvsub(b)),
                            Rmw::And => bv2(&a, &b, |a, b| a.bvand(b)),
                            Rmw::Nand => bv1(&bv2(&a, &b, |a, b| a.bvand(b)), |v| v.bvnot()),
                            Rmw::Or => bv2(&a, &b, |a, b| a.bvor(b)),
                            Rmw::Xor => bv2(&a, &b, |a, b| a.bvxor(b)),
                            Rmw::Max => min(compare(Pred::Sge, x, y)),
                            Rmw::Min => min(compare(Pred::Sle, x, y)),
                            Rmw::UMax => min(compare(Pred::Uge, x, y)),
                            _ => min(compare(Pred::Ule, x, y)),
                        };
                        Val::int(r).add_poison(&or(p, q))
                    }
                    _ => return Err("atomic operation on this type".into()),
                };
                let cells = self.encode(ty, &new)?;
                self.write_cells(&mut fr.st, &p, &cells, align, &tt())?;
                self.assume_alone(&p);
                set(fr, old)
            }
            Op::CmpXchg { ptr, ty, expected, new, weak, order } => {
                let p = self.pointer(ptr, fr)?;
                let (n, align) = (self.m.store_size(ty)?, self.m.align_of(ty)?);
                let cells = self.read_cells(&mut fr.st, &p, n, align, &tt())?;
                let old = self.decode(ty, &cells, true)?;
                let expected = self.value(ty, expected, &fr.env, &mut fr.st)?;
                let new = self.value(ty, new, &fr.env, &mut fr.st)?;
                let watched = self.others_watch(&p);
                if watched {
                    self.check(&mut fr.st, &p, n, align, true, &tt())?;
                    let what = format!("atomic {}compare-exchange {order} {n}", if *weak { "weak " } else { "" });
                    self.synchronise(&what, Some(&p), &[&expected, &new], &mut fr.st)?;
                }
                let old = if watched { self.answer_of("atomic value", ty, &fr.st)? } else { old };
                let hit = match (&old, &expected) {
                    (Val::Int(x, _), Val::Int(y, _)) => x.eq(y),
                    (Val::Ptr(x), Val::Ptr(y)) => self.same_ptr(x, y),
                    _ => return Err("atomic operation on this type".into()),
                };
                if watched {
                    // The weak form may fail for no reason.
                    let hit = if *weak { and(&hit, &uf_bool("succeeds", &[&fr.st.history])) } else { hit };
                    return set(fr, Val::Agg(vec![old, Val::bool(hit)]));
                }
                let cells = self.encode(ty, &Val::ite(&hit, &new, &old)?)?;
                self.write_cells(&mut fr.st, &p, &cells, align, &tt())?;
                self.assume_alone(&p);
                set(fr, Val::Agg(vec![old, Val::bool(hit)]))
            }
            Op::Invoke(call, normal, unwind) => {
                let first = self.thrown.len();
                let r = self.call(call, fr, true);
                let caught = self.thrown.split_off(first.min(self.thrown.len()));
                let r = r?;
                if !caught.is_empty() && r.is_some() {
                    self.mark_exits(run, &[normal, unwind]);
                }
                let pad = &run.f.blocks[run.cfg.index[unwind.as_str()]];
                let clauses = pad.insts.iter().find_map(|i| if let Op::LandingPad(_, c) = &i.op { Some(c) } else { None });
                for mut st in caught {
                    if let Some(c) = clauses.filter(|c| !c.all) {
                        // Exceptions of other types pass by.
                        let takes = uf_bool(&format!("caught by {}", c.text), &[&st.caught]);
                        let mut by = st.clone();
                        by.path.push(&not(&takes));
                        self.thrown.push(by);
                        st.path.push(&takes);
                    }
                    self.jump(run, b, unwind, st, &fr.env)?;
                }
                if let Some(v) = r {
                    if let Some(v) = v {
                        let v = self.promise(&v, &call.ret_attrs, &mut fr.st)?;
                        set(fr, v)?;
                    }
                    self.jump(run, b, normal, fr.st.clone(), &fr.env)?;
                }
                Ok(Next::Stop)
            }
            Op::LandingPad(ty, clauses) => {
                let from = fr.st.caught.clone();
                let mut k = 0;
                let v = self.fill(ty, &mut |_, t| {
                    k += 1;
                    let w = if let Type::Int(w) = t { *w } else { 64 };
                    // Past the first field it says which clause applied.
                    let of = if k == 1 { "" } else { &clauses.text };
                    let v = uf_bv(&format!("exception {k} {of}"), &[&from], w);
                    Ok(if *t == Type::Ptr { Val::ptr(Ptr::new(Base::Caller(None), v)) } else { Val::int(v) })
                })?;
                set(fr, v)
            }
            Op::Resume => {
                self.thrown.push(fr.st.clone());
                Ok(Next::Stop)
            }
            Op::Call(call) => match self.call(call, fr, false)? {
                Some(Some(v)) => {
                    let v = self.promise(&v, &call.ret_attrs, &mut fr.st)?;
                    set(fr, v)
                }
                Some(None) => Ok(Next::Continue),
                None => Ok(Next::Stop),
            },
            op => {
                let v = self.pure(op, &fr.env, &mut fr.st)?;
                set(fr, v)
            }
        }
    }

    fn pointer(&mut self, v: &Value, fr: &mut Frame) -> Res<Rc<Ptr>> {
        match self.value(&Type::Ptr, v, &fr.env, &mut fr.st)? {
            Val::Ptr(p) => Ok(p),
            _ => Err("access through a non-pointer".into()),
        }
    }

    /// Applies attributes that make a value poison when broken, or, with
    /// `noundef`, make the program undefined.
    fn promise(&mut self, v: &Val, a: &Attrs, st: &mut State) -> Res<Val> {
        let mut v = v.clone();
        if let (Some(r), Val::Int(b, _)) = (&a.range, &v) {
            let ok = in_range(&b.bv(), r)?;
            v = v.add_poison(&not(&ok));
        }
        if a.nonnull
            && let Val::Ptr(p) = &v {
                let null = self.same_ptr(p, &Ptr::null());
                v = v.add_poison(&null);
            }
        if a.noundef {
            st.path.push(&not(&v.poison()));
            v = v.sound();
        }
        Ok(v)
    }

    /// `None`: control does not come back. `Some(None)`: returned nothing.
    fn call(&mut self, call: &'m Call, fr: &mut Frame, catching: bool) -> Res<Option<Option<Val>>> {
        if let Value::Global(name) = &call.callee {
            return self.call_named(name, call, fr, catching);
        }
        let Val::Ptr(p) = self.value(&Type::Ptr, &call.callee, &fr.env, &mut fr.st)? else { return Err("call of a non-pointer".into()) };
        fr.st.path.push(&not(&p.poison));
        let mut joined: Option<(State, Option<Val>)> = None;
        for t in &p.targets {
            let mut one = Frame { st: fr.st.clone(), env: fr.env.clone() };
            one.st.path.push(&t.cond);
            let done = match t.base {
                Base::Object(id) => {
                    // Calling something that is not a function is undefined.
                    let Kind::Function(name) = self.objects[id as usize].kind.clone() else { continue };
                    one.st.path.push(&eq(&t.off, &u64c(0)));
                    let name: &'m str = &self.m.function(&name).ok_or("unknown function")?.name;
                    self.call_named(name, call, &mut one, catching)
                }
                Base::Caller(_) => {
                    one.st.path.push(&not(&eq(&t.off, &u64c(0))));
                    self.call_pointer(&t.off, call, &mut one, catching)
                }
            };
            let done = match done {
                Ok(v) => v,
                Err(why) => {
                    self.gave_up.push((one.st.path.cond(), why));
                    continue;
                }
            };
            let Some(v) = done else { continue };
            joined = Some(match joined {
                None => (one.st, v),
                Some((st, old)) => {
                    let (st, c) = State::join(&st, &one.st, &self.objects);
                    let v = match (&old, &v) {
                        (Some(x), Some(y)) => Some(Val::ite(&c, y, x)?),
                        _ => None,
                    };
                    (st, v)
                }
            });
        }
        Ok(joined.map(|(st, v)| {
            fr.st = st;
            v
        }))
    }

    /// Calls a function the caller chose, of which only the address is known.
    fn call_pointer(&mut self, at: &BV, call: &'m Call, fr: &mut Frame, catching: bool) -> Res<Option<Option<Val>>> {
        let args = self.arguments(call, None, fr)?;
        let r = self.unknown_call("the function pointed to", Some(at.clone()), call, None, &args, &mut fr.st)?;
        if self.throws(call, None, catching) {
            self.may_throw(&mut fr.st);
        }
        Ok(Some(r))
    }

    fn throws(&self, call: &Call, callee: Option<&Function>, catching: bool) -> bool {
        let quiet = call.nounwind || callee.is_some_and(|f| f.attrs.nounwind) || !catching && self.calls.last().and_then(|n| self.m.function(n)).is_some_and(|f| f.attrs.nounwind);
        !quiet
    }

    /// A private copy of something passed by value in memory.
    fn copy_of(&mut self, ty: &Type, align: Option<u64>, at: &Ptr, st: &mut State) -> Res<Val> {
        let n = self.m.size_of(ty)?;
        let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
        let cells = self.read_cells(st, at, n, align, &tt())?;
        let id = self.new_object(Kind::Stack, u64c(n), align, None);
        st.objects.insert(id, Content { data: Data::Cells(Rc::new(cells)), live: tt() });
        Ok(Val::ptr(Ptr::new(Base::Object(id), u64c(0))))
    }

    fn arguments(&mut self, call: &'m Call, callee: Option<&Function>, fr: &mut Frame) -> Res<Vec<Val>> {
        let mut args = vec![];
        for (i, (ty, attrs, v)) in call.args.iter().enumerate() {
            let v = self.value(ty, v, &fr.env, &mut fr.st)?;
            let v = self.promise(&v, attrs, &mut fr.st)?;
            let v = match (&attrs.byval, &v) {
                (Some(t), Val::Ptr(p)) => self.copy_of(t, attrs.align, p, &mut fr.st)?,
                _ => v,
            };
            args.push(match callee.and_then(|f| f.params.get(i)) {
                Some(p) => self.promise(&v, &p.attrs, &mut fr.st)?,
                None => v,
            });
        }
        Ok(args)
    }

    fn call_named(&mut self, name: &'m str, call: &'m Call, fr: &mut Frame, catching: bool) -> Res<Option<Option<Val>>> {
        if names::matches(&self.m.ignored_calls, name) {
            return Ok(Some(None));
        }
        if let Some(r) = self.ignorable(name) {
            return Ok(Some(r));
        }
        let callee = self.m.function(name);
        if callee.is_some_and(|f| f.weak) {
            // Calling a function that does not exist is calling null.
            fr.st.path.push(&exists(name));
        }
        let args = self.arguments(call, callee, fr)?;
        if let Some(to) = print::rust_stream(name) {
            self.rust_print(to, &args, &mut fr.st)?;
            return Ok(Some(None));
        }
        if callee.is_some_and(|f| f.attrs.allockind.is_some())
            && let Some(v) = self.allocator(name, call, callee, &args, &mut fr.st)? {
                return Ok(Some(v));
            }
        let noreturn = call.noreturn || callee.is_some_and(|f| f.attrs.noreturn);
        // How a panic goes about ending the program is not compared.
        if noreturn && names::matches(&self.m.aborting_calls, name) || name == "llvm.trap" || name == "llvm.ubsantrap" {
            if !name.starts_with("llvm.") && self.throws(call, callee, catching) {
                let mut st = fr.st.clone();
                st.caught = uf_bv("panic", &[&st.history], 64);
                self.thrown.push(st);
            } else {
                self.aborts.add(&fr.st, &tt());
            }
            return Ok(None);
        }
        if noreturn && names::readable(name) == "std::process::exit" {
            self.notes.insert("both sides flush their output buffers at the same points".into());
            self.outside("exit", call, &args, &mut fr.st)?;
            return Ok(None);
        }
        if let Some(f) = callee.filter(|f| !f.blocks.is_empty()) {
            if args.len() != f.params.len() {
                return Err(format!("call to {name} with unexpected arguments"));
            }
            if let Some(known) = self.setup.proven.get(&f.name)
                // Its proof does not tell a panic that can be caught from other ends.
                && (known.total || !(catching && self.throws(call, callee, catching)))
                && let Some(r) = self.reuse(known, f, &args, &mut fr.st) {
                    return Ok(Some(r));
                }
            if f.name == self.calls[0]
                && let Some(common) = self.setup.summarize {
                    if catching && self.throws(call, callee, catching) {
                        return Err("catching what a recursive call throws".into());
                    }
                    return self.recursive_call(common, f, &args, &mut fr.st).map(Some);
                }
            let depth = self.calls.iter().filter(|c| **c == f.name).count();
            // Branching recursion grows exponentially unless dead ends are cut.
            if depth > 1 && !feasible(&fr.st.path.cond()) {
                return Ok(None);
            }
            if depth > self.setup.unwind as usize {
                if f.name != self.calls[0] {
                    self.unbounded.elsewhere = Some(f.name.clone());
                }
                self.bounds = or(&self.bounds, &fr.st.path.cond());
                return Ok(None);
            }
            return Ok(self.function(f, args, fr.st.clone())?.map(|(st, v)| {
                fr.st = st;
                v
            }));
        }
        if let Some(v) = self.allocator(name, call, callee, &args, &mut fr.st)? {
            return Ok(Some(v));
        }
        if let Some(r) = self.intrinsic(name, call, &args, &mut fr.st)? {
            return Ok(Some(r));
        }
        if let Some(r) = self.outside(name, call, &args, &mut fr.st)? {
            return Ok(Some(r));
        }
        if name == "longjmp" {
            return Err(format!("call to {name}"));
        }
        if name.starts_with("llvm.") {
            return Err(format!("intrinsic {name}"));
        }
        if !self.setup.externals.contains(name) {
            return Err(format!("call to external function {name}"));
        }
        let r = self.unknown_call(name, None, call, callee, &args, &mut fr.st)?;
        if self.throws(call, callee, catching) {
            self.may_throw(&mut fr.st);
        }
        if noreturn {
            // It ended the program, or stopped, in a way that depends on the call.
            self.aborts.add(&fr.st, &tt());
            return Ok(None);
        }
        Ok(Some(r))
    }

    /// Stands in for a function proven equal on both sides: the same unknown
    /// result for the same arguments.
    fn reuse(&mut self, known: &Known, f: &Function, args: &[Val], st: &mut State) -> Option<Option<Val>> {
        let common = &known.common;
        let mut bits = vec![];
        for a in args {
            match a {
                Val::Int(b, p) if is_false(p) => bits.push(b.bv()),
                _ => return None,
            }
        }
        let args: Vec<&dyn Ast> = bits.iter().map(|b| b as &dyn Ast).collect();
        let ret = match &f.ret {
            Type::Void => None,
            Type::Int(w) | Type::Float(w) => Some(Val::int(uf_bv(&format!("result {common}"), &args, *w))),
            _ => return None,
        };
        self.reused.insert(common.clone());
        if !known.total {
            self.may_end(common, &args, st);
        }
        Some(ret)
    }

    /// The ways a summarised call can fail to return, the same on both sides.
    fn may_end(&mut self, common: &str, args: &[&dyn Ast], st: &mut State) {
        let flag = |what: &str| uf_bool(&format!("{what} {common}"), args);
        st.path.push(&flag("defined"));
        for (what, abort) in [("aborts", true), ("diverges", false)] {
            let c = flag(what);
            if abort { self.aborts.add(st, &c) } else { self.diverges.add(st, &c) }
            st.path.push(&not(&c));
        }
    }

    /// A call of the function being checked to itself. Assuming both sides' calls
    /// agree is the induction hypothesis, by depth of recursion.
    fn recursive_call(&mut self, common: &str, f: &Function, args: &[Val], st: &mut State) -> Res<Option<Val>> {
        self.recursed = true;
        let mut bits = vec![];
        for a in args {
            match a {
                Val::Int(b, p) if is_false(p) => bits.push(b.bv()),
                Val::Ptr(p) if is_false(&p.poison) && p.targets.iter().all(|t| matches!(t.base, Base::Caller(_))) => bits.push(self.ptr_to_int(p)),
                _ => return Err("recursive call with these arguments".into()),
            }
        }
        let args: Vec<&dyn Ast> = bits.iter().map(|b| b as &dyn Ast).collect();
        let ret = match self.m.resolve(&f.ret) {
            Type::Void => None,
            Type::Int(w) | Type::Float(w) => Some(Val::int(uf_bv(&format!("result {common}"), &args, *w))),
            Type::Ptr => Some(Val::ptr(Ptr::new(Base::Caller(None), uf_bv(&format!("result {common}"), &args, 64)))),
            _ => return Err("recursive call with this result".into()),
        };
        self.may_end(common, &args, st);
        Ok(ret)
    }

    /// Whether atomic operations here are events that other threads respond to.
    fn others_watch(&self, p: &Ptr) -> bool {
        !self.setup.alone && self.contested(p)
    }

    fn assume_alone(&mut self, p: &Ptr) {
        if self.contested(p) {
            self.notes.insert(ALONE.into());
        }
    }

    /// The result of a load that is volatile or atomic, if that makes a difference.
    fn watched_load(&mut self, how: &How, p: &Ptr, ty: &Type, st: &mut State) -> Res<Option<Val>> {
        if how.volatile {
            return self.volatile(p, ty, None, st);
        }
        let Some(order) = &how.order else { return Ok(None) };
        if !self.others_watch(p) {
            self.assume_alone(p);
            return Ok(None);
        }
        let n = self.m.store_size(ty)?;
        self.synchronise(&format!("atomic load {order} {n}"), Some(p), &[], st)?;
        self.answer_of("atomic value", ty, st).map(Some)
    }

    /// Whether a store was dealt with as a volatile or atomic one.
    fn watched_store(&mut self, how: &How, p: &Ptr, ty: &Type, v: &Val, align: u64, st: &mut State) -> Res<bool> {
        if how.volatile {
            self.volatile(p, ty, Some(v), st)?;
            return Ok(false);
        }
        let Some(order) = &how.order else { return Ok(false) };
        if !self.others_watch(p) {
            self.assume_alone(p);
            return Ok(false);
        }
        let n = self.m.store_size(ty)?;
        self.check(st, p, n, align, true, &tt())?;
        self.synchronise(&format!("atomic store {order} {n}"), Some(p), &[v], st)?;
        Ok(true)
    }

    fn global(&mut self, name: &str) -> Res<Val> {
        let id = self.global_object(name)?;
        if let Kind::Global(plain) = &self.objects[id as usize].kind {
            self.mentioned.insert(plain.clone());
        }
        let p = Ptr::new(Base::Object(id), u64c(0));
        let weak = self.m.function(name).map_or_else(|| self.m.globals.get(name).is_some_and(|g| g.weak), |f| f.weak);
        Ok(Val::ptr(if weak { Ptr::ite(&exists(name), &p, &Ptr::null()) } else { p }))
    }

    /// Whether two pointers hold the same address.
    fn same_ptr(&mut self, a: &Ptr, b: &Ptr) -> Bool {
        let mut out = eq_ptr(a, b);
        for x in &a.targets {
            for y in &b.targets {
                let (id, own, other) = match (x.base, y.base) {
                    (Base::Object(i), Base::Object(j)) if i != j => {
                        // Two things in different places, unless a pointer is at the
                        // end of one, where the next may start.
                        let inside = and(&ult(&x.off, &self.room(i)), &ult(&y.off, &self.room(j)));
                        let may = and(&and(&x.cond, &y.cond), &if self.may_coincide(i, j) { tt() } else { not(&inside) });
                        if !is_false(&may) {
                            self.nondet_used = true;
                            let [a, b] = [(i, &x.off), (j, &y.off)].map(|(k, off)| add(&self.object_addr(k), off));
                            out = or(&out, &and(&may, &eq(&a, &b)));
                        }
                        continue;
                    }
                    (Base::Object(id), Base::Caller(_)) => (id, &x.off, &y.off),
                    (Base::Caller(_), Base::Object(id)) => (id, &y.off, &x.off),
                    _ => continue,
                };
                // The caller may have the address of a function or a constant too. It
                // cannot have that of something this function made, and that it has
                // none of a global variable is an assumption.
                let shared = matches!(self.objects[id as usize].kind, Kind::Function(_) | Kind::Constant);
                if !shared || other.as_u64().is_some_and(|n| n < MIN_ADDR) {
                    continue;
                }
                let same = eq(&add(&self.object_addr(id), own), other);
                out = or(&out, &and(&and(&x.cond, &y.cond), &same));
            }
        }
        out
    }

    pub fn global_object(&mut self, name: &str) -> Res<u32> {
        if let Some(&id) = self.globals.get(name) {
            return Ok(id);
        }
        if let Some(f) = self.m.function(name) {
            let own = f.name.clone();
            if let Some(&id) = self.globals.get(&own) {
                return Ok(id);
            }
            let code = Content { data: Data::blank(Some(0), false), live: tt() };
            let id = self.new_object(Kind::Function(own.clone()), u64c(0), 1, Some(code));
            self.objects[id as usize].reused = f.unnamed;
            self.globals.insert(own, id);
            return Ok(id);
        }
        let g = self.m.globals.get(name).ok_or_else(|| format!("unknown global {name}"))?;
        let align = g.align.map_or_else(|| self.m.align_of(&g.ty), Ok)?;
        let size = self.m.size_of(&g.ty)?;
        if size > MAX_BYTES && g.constant {
            return Err(format!("constant of {size} bytes"));
        }
        if !g.constant {
            let plain = self.m.plain_name(name);
            if self.m.globals.iter().any(|(n, o)| n != name && !o.constant && self.m.plain_name(n) == plain) {
                return Err(format!("several global variables called {plain}"));
            }
            if self.called_out && !self.setup.globals.contains(&plain) && !names::is_stream(&plain) {
                return Err(format!("variable {plain}, which only one side has and other code may have changed,"));
            }
            let id = self.new_object(Kind::Global(plain.clone()), u64c(size), align, Some(global_contents(&plain, size)));
            self.globals.insert(name.into(), id);
            if self.setup.fresh.contains(&plain) {
                let data = Data::Cells(Rc::new(self.first_value(name)?));
                let data = if size <= SMALL_GLOBAL { data } else { self.as_arrays(data)? };
                self.objects[id as usize].initial = Some(Content { data, live: tt() });
            }
            self.effects = true;
            self.outside = true;
            self.notes.insert("pointers from the caller do not point into global variables".into());
            return Ok(id);
        }
        if g.init.is_none() {
            return Err(format!("external constant {name}"));
        }
        // Register first, so constants may refer to each other.
        let blank = Content { data: Data::blank(Some(0), false), live: tt() };
        let unnamed = g.unnamed;
        let id = self.new_object(Kind::Constant, u64c(size), align, Some(blank));
        self.objects[id as usize].reused = unnamed;
        self.globals.insert(name.into(), id);
        let cells = self.first_value(name)?;
        self.objects[id as usize].initial = Some(Content { data: Data::Cells(Rc::new(cells)), live: tt() });
        Ok(id)
    }

    /// What the definition of a global variable says it holds at first.
    pub fn first_value(&mut self, name: &str) -> Res<Vec<Cell>> {
        let g = &self.m.globals[name];
        let init = g.init.as_ref().ok_or_else(|| format!("the first value of {name}"))?;
        let v = self.value(&g.ty, init, &vec![], &mut State::new())?;
        let mut cells = self.encode(&g.ty, &v)?;
        cells.resize(self.m.size_of(&g.ty)? as usize, Cell::undef());
        Ok(cells)
    }

    /// Builds a value of any type from a rule for integers and one for pointers.
    pub fn fill(&mut self, ty: &Type, leaf: &mut dyn FnMut(&mut Self, &Type) -> Res<Val>) -> Res<Val> {
        match self.m.resolve(ty).clone() {
            t @ (Type::Int(_) | Type::Float(_) | Type::Ptr) => leaf(self, &t),
            Type::Struct { fields, .. } => {
                fields.iter().map(|t| self.fill(t, leaf)).collect::<Res<Vec<_>>>().map(Val::Agg)
            }
            Type::Array(t, n) | Type::Vector(t, n) if n <= 1 << 14 => {
                (0..n).map(|_| self.fill(&t, leaf)).collect::<Res<Vec<_>>>().map(Val::Agg)
            }
            t => Err(format!("value of type {t}")),
        }
    }

    pub fn arbitrary(&mut self, ty: &Type) -> Res<Val> {
        self.fill(ty, &mut |x, t| {
            Ok(match t {
                Type::Int(w) | Type::Float(w) => Val::int(x.nondet(*w)),
                _ => Val::ptr(Ptr::new(Base::Caller(None), x.nondet(64))),
            })
        })
    }

    pub fn value(&mut self, ty: &Type, v: &Value, env: &Env, st: &mut State) -> Res<Val> {
        let zero = |_: &mut Self, t: &Type| {
            Ok(match t {
                Type::Int(w) | Type::Float(w) => Val::int(BV::from_u64(0, *w)),
                _ => Val::ptr(Ptr::null()),
            })
        };
        match v {
            Value::Reg(r) => env.get(*r).cloned().flatten().ok_or_else(|| "value used before it is set".into()),
            Value::Int(n) => match self.m.resolve(ty) {
                Type::Int(w) => constant(n, *w).map(Val::int).ok_or_else(|| format!("integer constant {n}")),
                t => Err(format!("constant of type {t}")),
            },
            Value::Double(b) => match self.m.resolve(ty) {
                Type::Float(w) => Ok(Val::int(float::constant_bits(*b, *w))),
                t => Err(format!("constant of type {t}")),
            },
            Value::FloatBits(b) => match self.m.resolve(ty) {
                Type::Float(w) => constant(&b.to_string(), *w).map(Val::int).ok_or_else(|| "float constant".into()),
                t => Err(format!("constant of type {t}")),
            },
            Value::Bool(b) => Ok(Val::bool(Bool::from_bool(*b))),
            Value::Null => Ok(Val::ptr(Ptr::null())),
            Value::Zero => self.fill(ty, &mut { zero }),
            Value::Poison => Ok(self.fill(ty, &mut { zero })?.add_poison(&tt())),
            Value::Undef => self.arbitrary(ty),
            Value::Bytes(b) => Ok(Val::Agg(b.iter().map(|&b| Val::int(BV::from_u64(b.into(), 8))).collect())),
            Value::Agg(vs) => {
                vs.iter().map(|(t, v)| self.value(t, v, env, st)).collect::<Res<Vec<_>>>().map(Val::Agg)
            }
            Value::Splat(v) => {
                let Type::Vector(_, n) = self.m.resolve(ty) else { return Err("splat of a scalar".into()) };
                let one = self.value(&v.0, &v.1, env, st)?;
                Ok(Val::Agg(vec![one; *n as usize]))
            }
            Value::Global(g) => self.global(g),
            Value::Expr(op) => self.pure(op, env, st),
            Value::Unsupported(why) => Err(why.clone()),
        }
    }

    fn pure(&mut self, op: &Op, env: &Env, st: &mut State) -> Res<Val> {
        match op {
            Op::Bin(op, fl, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                zip(&a, &b, &mut |a, b| {
                    let (Val::Int(x, p), Val::Int(y, q)) = (a, b) else { return Err(format!("arithmetic on type {ty}")) };
                    Ok(self.binary(*op, fl, x, y, q, st).add_poison(&or(p, q)))
                })
            }
            Op::FBin(op, fast, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                self.well_formed(&a, st);
                self.well_formed(&b, st);
                zip(&a, &b, &mut |a, b| {
                    let (Val::Int(x, p), Val::Int(y, q)) = (a, b) else { return Err(format!("arithmetic on type {ty}")) };
                    let (x, y) = (x.bv(), y.bv());
                    let r = self.float_binary(*op, &x, &y);
                    let bad = self.fast_poison(fast, &[&x, &y, &r])?;
                    Ok(Val::int(r).add_poison(&or(&bad, &or(p, q))))
                })
            }
            Op::FNeg(fast, ty, v) => {
                let v = self.value(ty, v, env, st)?;
                map(&v, &mut |v| {
                    let Val::Int(x, p) = v else { return Err(format!("arithmetic on type {ty}")) };
                    let bad = self.fast_poison(&Fast { loose: false, ..*fast }, &[&x.bv()])?;
                    Ok(Val::int(float::neg(&x.bv())).add_poison(&or(&bad, p)))
                })
            }
            Op::Fcmp(pred, fast, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                self.well_formed(&a, st);
                self.well_formed(&b, st);
                zip(&a, &b, &mut |a, b| {
                    let (Val::Int(x, p), Val::Int(y, q)) = (a, b) else { return Err(format!("comparison of type {ty}")) };
                    let (x, y) = (x.bv(), y.bv());
                    let bad = self.fast_poison(&Fast { loose: false, nsz: false, ..*fast }, &[&x, &y])?;
                    Ok(Val::bool(float::compare(*pred, &x, &y)).add_poison(&or(&bad, &or(p, q))))
                })
            }
            Op::Icmp(pred, fl, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                zip(&a, &b, &mut |a, b| self.compare_values(*pred, fl, a, b))
            }
            Op::Cast(Cast::BitCast, _, ty, v, to) => {
                let v = self.value(ty, v, env, st)?;
                let to = self.m.resolve(to).clone();
                match (&v, &to) {
                    (Val::Agg(_), _) | (_, Type::Vector(..)) => self.reinterpret(&v, &to),
                    _ => self.cast(Cast::BitCast, &Flags::default(), &v, &to),
                }
            }
            Op::Cast(c, fl, ty, v, to) => {
                let v = self.value(ty, v, env, st)?;
                let to = lane(self.m.resolve(to)).clone();
                if matches!(c, Cast::FpTrunc | Cast::FpExt | Cast::FpToSi | Cast::FpToUi) {
                    self.well_formed(&v, st);
                }
                map(&v, &mut |v| self.cast(*c, fl, v, &to))
            }
            Op::Select((ct, c), (ty, a), (_, b)) => {
                let c = self.value(ct, c, env, st)?;
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                self.select(&c, &a, &b)
            }
            Op::ExtractElement((ty, v), (it, i)) => {
                let v = self.value(ty, v, env, st)?;
                let i = self.value(it, i, env, st)?;
                self.extract_element(&v, &i)
            }
            Op::InsertElement((ty, v), (et, e), (it, i)) => {
                let v = self.value(ty, v, env, st)?;
                let e = self.value(et, e, env, st)?;
                let i = self.value(it, i, env, st)?;
                self.insert_element(&v, &e, &i)
            }
            Op::Shuffle((ty, a), (_, b), (mt, mask)) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                let Val::Agg(mask) = self.value(mt, mask, env, st)? else { return Err("shuffle mask".into()) };
                let lanes: Vec<Option<usize>> = mask.iter().map(|m| if let Val::Int(b, p) = m { b.bv().as_u64().filter(|_| is_false(p)).map(|i| i as usize) } else { None }).collect();
                self.shuffle(&a, &b, &lanes)
            }
            Op::Freeze((ty, v)) => {
                let v = self.value(ty, v, env, st)?;
                self.freeze(&v)
            }
            Op::Gep(fl, ty, base, idx) => self.gep(fl, ty, base, idx, env, st),
            Op::ExtractValue((ty, v), path) => {
                let mut v = self.value(ty, v, env, st)?;
                for &i in path {
                    let Val::Agg(vs) = v else { return Err("field of a scalar".into()) };
                    v = vs.get(i as usize).cloned().ok_or("field out of range")?;
                }
                Ok(v)
            }
            Op::InsertValue((ty, v), (et, e), path) => {
                let mut v = self.value(ty, v, env, st)?;
                let e = self.value(et, e, env, st)?;
                let mut slot = &mut v;
                for &i in path {
                    let Val::Agg(vs) = slot else { return Err("field of a scalar".into()) };
                    slot = vs.get_mut(i as usize).ok_or("field out of range")?;
                }
                *slot = e;
                Ok(v)
            }
            _ => Err("unexpected instruction".into()),
        }
    }

    fn compare_values(&mut self, pred: Pred, fl: &Flags, a: &Val, b: &Val) -> Res<Val> {
        let r = match (a, b) {
            (Val::Int(x, _), Val::Int(y, _)) => {
                let mut r = Val::bool(compare(pred, x, y));
                if fl.samesign {
                    let top = |b: &Bits| {
                        let v = b.bv();
                        let w = v.get_size();
                        bv1(&v, |v| v.extract(w - 1, w - 1))
                    };
                    r = r.add_poison(&not(&eq(&top(x), &top(y))));
                }
                r
            }
            (Val::Ptr(x), Val::Ptr(y)) => Val::bool(match pred {
                Pred::Eq => self.same_ptr(x, y),
                Pred::Ne => not(&self.same_ptr(x, y)),
                _ => {
                    let same = x.targets.len() == 1 && y.targets.len() == 1 && x.targets[0].base == y.targets[0].base;
                    let (x, y) = if same {
                        (x.targets[0].off.clone(), y.targets[0].off.clone())
                    } else {
                        (self.ptr_to_int(x), self.ptr_to_int(y))
                    };
                    compare(pred, &Bits::V(x), &Bits::V(y))
                }
            }),
            _ => return Err("comparison of these types".into()),
        };
        Ok(r.add_poison(&or(&a.poison(), &b.poison())))
    }

    fn freeze(&mut self, v: &Val) -> Res<Val> {
        Ok(match v {
            Val::Int(b, p) if !is_false(p) => {
                let any = Bits::new(self.nondet(b.width()));
                Val::Int(Bits::ite(p, &any, b), ff())
            }
            Val::Ptr(p) if !is_false(&p.poison) => {
                let any = Ptr::new(Base::Caller(None), self.nondet(64));
                let mut r = Ptr::ite(&p.poison, &any, p);
                r.poison = ff();
                Val::ptr(r)
            }
            Val::Agg(vs) => Val::Agg(vs.iter().map(|v| self.freeze(v)).collect::<Res<_>>()?),
            v => v.clone(),
        })
    }

    fn cast(&mut self, c: Cast, fl: &Flags, v: &Val, to: &Type) -> Res<Val> {
        let to = self.m.resolve(to).clone();
        match (c, v, &to) {
            (Cast::BitCast, Val::Ptr(_), Type::Ptr) => Ok(v.clone()),
            (Cast::BitCast, Val::Int(b, _), Type::Int(w) | Type::Float(w)) if b.width() == *w => Ok(v.clone()),
            (Cast::PtrToInt, Val::Ptr(p), Type::Int(w)) => {
                self.reveal(p);
                let a = self.ptr_to_int(p);
                Ok(Val::int(zext(&trunc(&a, *w), *w)).add_poison(&p.poison))
            }
            (Cast::IntToPtr, Val::Int(b, p), Type::Ptr) => {
                let a = trunc(&zext(&b.bv(), 64), 64);
                Ok(Val::ptr(self.int_to_ptr(&a)?).add_poison(p))
            }
            (Cast::FpTrunc | Cast::FpExt, Val::Int(b, p), Type::Float(w)) => Ok(Val::int(self.float_resize(&b.bv(), *w)).add_poison(p)),
            (Cast::SiToFp | Cast::UiToFp, Val::Int(b, p), Type::Float(w)) => {
                let x = b.bv();
                let bad = if fl.nneg { cmp(&x, &BV::from_u64(0, x.get_size()), |a, b| a.bvslt(b)) } else { ff() };
                Ok(Val::int(self.integer_to_float(&x, c == Cast::SiToFp, *w)).add_poison(&or(p, &bad)))
            }
            (Cast::FpToSi | Cast::FpToUi, Val::Int(b, p), Type::Int(w)) => {
                let (v, fits) = self.float_to_integer(&b.bv(), c == Cast::FpToSi, *w);
                Ok(Val::int(v).add_poison(&or(p, &not(&fits))))
            }
            (Cast::Trunc, Val::Int(b, p), Type::Int(w)) => {
                let x = b.bv();
                let r = trunc(&x, *w);
                let mut bad = p.clone();
                if fl.nuw {
                    bad = or(&bad, &not(&eq(&zext(&r, x.get_size()), &x)));
                }
                if fl.nsw {
                    bad = or(&bad, &not(&eq(&sext(&r, x.get_size()), &x)));
                }
                Ok(Val::int(r).add_poison(&bad))
            }
            (Cast::ZExt, Val::Int(b, p), Type::Int(w)) => {
                let x = b.bv();
                let mut bad = p.clone();
                if fl.nneg {
                    bad = or(&bad, &cmp(&x, &BV::from_u64(0, x.get_size()), |a, b| a.bvslt(b)));
                }
                Ok(Val::int(zext(&x, *w)).add_poison(&bad))
            }
            (Cast::SExt, Val::Int(b, p), Type::Int(w)) => Ok(Val::int(sext(&b.bv(), *w)).add_poison(p)),
            _ => Err(format!("conversion to {to}")),
        }
    }

    fn gep(&mut self, fl: &Flags, ty: &Type, base: &Typed, idx: &[Typed], env: &Env, st: &mut State) -> Res<Val> {
        let Val::Ptr(p) = self.value(&base.0, &base.1, env, st)? else { return Err("address of a vector".into()) };
        let signed = fl.inbounds || fl.nusw;
        let mut total = u64c(0);
        let mut bad = ff();
        let mut ty = ty.clone();
        for (i, (it, iv)) in idx.iter().enumerate() {
            let Val::Int(b, q) = self.value(it, iv, env, st)? else { return Err("vector index".into()) };
            bad = or(&bad, &q);
            let wide = b.bv();
            let x = trunc(&sext(&wide, 64), 64);
            let step = if i == 0 {
                self.m.size_of(&ty)?
            } else {
                match self.m.resolve(&ty).clone() {
                    Type::Array(t, _) => {
                        let s = self.m.size_of(&t)?;
                        ty = *t;
                        s
                    }
                    t @ Type::Struct { .. } => {
                        let k = x.as_u64().ok_or("variable struct field")? as usize;
                        let at = self.m.field_offset(&t, k)?;
                        let Type::Struct { fields, .. } = t else { unreachable!() };
                        ty = fields.get(k).cloned().ok_or("field out of range")?;
                        total = add(&total, &u64c(at));
                        continue;
                    }
                    t => return Err(format!("indexing into {t}")),
                }
            };
            let s = u64c(step);
            let scaled = if step == 1 { x.clone() } else { bv2(&x, &s, |a, b| a.bvmul(b)) };
            if step != 1 && !is_num(&x) {
                if signed {
                    bad = or(&bad, &not(&and(&x.bvmul_no_overflow(&s, true), &x.bvmul_no_underflow(&s))));
                }
                if fl.nuw {
                    bad = or(&bad, &not(&x.bvmul_no_overflow(&s, false)));
                }
            }
            let sum = add(&total, &scaled);
            if !is_num(&sum) && !is_num(&total) {
                if signed {
                    bad = or(&bad, &signed_add_overflows(&total, &scaled));
                }
                if fl.nuw {
                    bad = or(&bad, &ult(&sum, &total));
                }
            }
            total = sum;
        }
        let mut targets = vec![];
        for t in &p.targets {
            let off = add(&t.off, &total);
            let mut wrong = ff();
            if signed && total.as_u64() != Some(0) {
                let negative = cmp(&total, &u64c(0), |a, b| a.bvslt(b));
                wrong = match t.base {
                    Base::Object(id) if fl.inbounds => ult(&self.objects[id as usize].size, &off),
                    _ => ite_bool(&negative, &ule(&t.off, &off), &ult(&off, &t.off)),
                };
            }
            if fl.nuw {
                wrong = or(&wrong, &ult(&off, &t.off));
            }
            bad = or(&bad, &and(&t.cond, &wrong));
            targets.push(Target { cond: t.cond.clone(), base: t.base, off });
        }
        Ok(Val::ptr(Ptr { targets, poison: or(&p.poison, &bad) }))
    }
}

/// Whether something declared as possibly missing is there.
fn exists(name: &str) -> Bool {
    Bool::new_const(format!("{name} exists"))
}

/// Global variables up to this size are tracked byte by byte.
const SMALL_GLOBAL: u64 = 64;

/// What a global variable holds when the function starts: the same unknown bytes
/// on both sides.
pub fn global_contents(name: &str, size: u64) -> Content {
    let data = if size <= SMALL_GLOBAL {
        let byte = |k| Cell::Byte { v: BV::new_const(format!("global {name} byte {k}"), 8), poison: ff(), undef: ff() };
        Data::Cells(Rc::new((0..size).map(byte).collect()))
    } else {
        let data = Array::new_const(format!("global {name}"), &z3::Sort::bitvector(64), &z3::Sort::bitvector(8));
        Data::Bytes { data, init: flags(true) }
    };
    Content { data, live: tt() }
}

/// Quick check whether a path can be taken at all; `true` when unsure.
pub fn feasible(path: &Bool) -> bool {
    let s = Solver::new();
    let mut p = Params::new();
    p.set_u32("timeout", 250);
    let _ = s.set_params(&p);
    s.assert(path);
    s.check() != SatResult::Unsat
}

/// Whether two pointers are the same, going by what they point into.
pub fn eq_ptr(a: &Ptr, b: &Ptr) -> Bool {
    let mut out = ff();
    for x in &a.targets {
        for y in &b.targets {
            let same = match (x.base, y.base) {
                (Base::Caller(_), Base::Caller(_)) => eq(&x.off, &y.off),
                (p, q) if p == q => eq(&x.off, &y.off),
                _ => ff(),
            };
            out = or(&out, &and(&and(&x.cond, &y.cond), &same));
        }
    }
    out
}

pub fn compare(p: Pred, a: &Bits, b: &Bits) -> Bool {
    match p {
        Pred::Eq => return a.eq(b),
        Pred::Ne => return not(&a.eq(b)),
        _ => {}
    }
    let (a, b) = (a.bv(), b.bv());
    cmp(&a, &b, |a, b| match p {
        Pred::Ugt => a.bvugt(b),
        Pred::Uge => a.bvuge(b),
        Pred::Ult => a.bvult(b),
        Pred::Ule => a.bvule(b),
        Pred::Sgt => a.bvsgt(b),
        Pred::Sge => a.bvsge(b),
        Pred::Slt => a.bvslt(b),
        _ => a.bvsle(b),
    })
}

pub fn signed_add_overflows(a: &BV, b: &BV) -> Bool {
    not(&and(&cmp(a, b, |a, b| a.bvadd_no_overflow(b, true)), &cmp(a, b, |a, b| a.bvadd_no_underflow(b))))
}
pub fn signed_sub_overflows(a: &BV, b: &BV) -> Bool {
    not(&and(&cmp(a, b, |a, b| a.bvsub_no_overflow(b)), &cmp(a, b, |a, b| a.bvsub_no_underflow(b, true))))
}
pub fn signed_mul_overflows(a: &BV, b: &BV) -> Bool {
    not(&and(&cmp(a, b, |a, b| a.bvmul_no_overflow(b, true)), &cmp(a, b, |a, b| a.bvmul_no_underflow(b))))
}
pub fn unsigned_mul_overflows(a: &BV, b: &BV) -> Bool {
    not(&cmp(a, b, |a, b| a.bvmul_no_overflow(b, false)))
}

impl Exec<'_> {
    /// The operands an unknown function stands in for, if this operation gets one.
    fn stand_in(&mut self, a: &BV, b: &BV, commutes: bool) -> Option<[BV; 2]> {
        let easy = a.get_size() < 16 || a.as_u64().is_some() || b.as_u64().is_some();
        if !self.setup.opaque || easy {
            return None;
        }
        self.opaque_used = true;
        let swap = if commutes { ult(b, a) } else { ff() };
        Some([ite(&swap, b, a), ite(&swap, a, b)])
    }

    pub fn product(&mut self, a: &BV, b: &BV) -> BV {
        match self.stand_in(a, b, true) {
            Some([x, y]) => uf_bv("product", &[&x, &y], a.get_size()),
            None => bv2(a, b, |a, b| a.bvmul(b)),
        }
    }

    pub fn product_overflows(&mut self, a: &BV, b: &BV, signed: bool) -> Bool {
        match self.stand_in(a, b, true) {
            Some([x, y]) => uf_bool(if signed { "signed product overflows" } else { "product overflows" }, &[&x, &y]),
            None if signed => signed_mul_overflows(a, b),
            None => unsigned_mul_overflows(a, b),
        }
    }

    fn quotient(&mut self, op: BinOp, a: &BV, b: &BV) -> BV {
        if let Some([x, y]) = self.stand_in(a, b, false) {
            return uf_bv(&format!("{op:?}"), &[&x, &y], a.get_size());
        }
        bv2(a, b, |a, b| match op {
            BinOp::UDiv => a.bvudiv(b),
            BinOp::SDiv => a.bvsdiv(b),
            BinOp::URem => a.bvurem(b),
            _ => a.bvsrem(b),
        })
    }

    fn binary(&mut self, op: BinOp, fl: &Flags, x: &Bits, y: &Bits, y_poison: &Bool, st: &mut State) -> Val {
        if let (Bits::B(a), Bits::B(b)) = (x, y) {
            match op {
                BinOp::And => return Val::bool(and(a, b)),
                BinOp::Or => {
                    let r = Val::bool(or(a, b));
                    return if fl.disjoint { r.add_poison(&and(a, b)) } else { r };
                }
                BinOp::Xor => return Val::bool(ite_bool(a, &not(b), b)),
                _ => {}
            }
        }
        let (a, b) = (x.bv(), y.bv());
        let w = a.get_size();
        let zero = BV::from_u64(0, w);
        let mut bad = ff();
        let mut poison_if = |c: Bool| bad = or(&bad, &c);
        let r = match op {
            BinOp::Add => {
                let r = add(&a, &b);
                if fl.nsw {
                    poison_if(signed_add_overflows(&a, &b));
                }
                if fl.nuw {
                    poison_if(ult(&r, &a));
                }
                r
            }
            BinOp::Sub => {
                if fl.nsw {
                    poison_if(signed_sub_overflows(&a, &b));
                }
                if fl.nuw {
                    poison_if(ult(&a, &b));
                }
                bv2(&a, &b, |a, b| a.bvsub(b))
            }
            BinOp::Mul => {
                if fl.nsw {
                    poison_if(self.product_overflows(&a, &b, true));
                }
                if fl.nuw {
                    poison_if(self.product_overflows(&a, &b, false));
                }
                self.product(&a, &b)
            }
            BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => {
                st.path.push(&not(y_poison));
                st.path.push(&not(&eq(&b, &zero)));
                if matches!(op, BinOp::SDiv | BinOp::SRem) {
                    let ones = bv1(&zero, |z| z.bvnot());
                    let min = bv2(&BV::from_u64(1, w), &constant(&(w - 1).to_string(), w).unwrap(), |a, b| a.bvshl(b));
                    st.path.push(&not(&and(&eq(&a, &min), &eq(&b, &ones))));
                }
                if fl.exact {
                    let rem = self.quotient(if op == BinOp::SDiv { BinOp::SRem } else { BinOp::URem }, &a, &b);
                    poison_if(not(&eq(&rem, &zero)));
                }
                self.quotient(op, &a, &b)
            }
            BinOp::Shl | BinOp::LShr | BinOp::AShr => {
                if let Some(width) = constant(&w.to_string(), w).filter(|c| c.as_u64() == Some(w.into())) {
                    poison_if(not(&ult(&b, &width)));
                } else {
                    // One-bit shifts: the width itself does not fit in the type.
                    poison_if(not(&eq(&b, &zero)));
                }
                let r = bv2(&a, &b, |a, b| match op {
                    BinOp::Shl => a.bvshl(b),
                    BinOp::LShr => a.bvlshr(b),
                    _ => a.bvashr(b),
                });
                if fl.nuw {
                    poison_if(not(&eq(&bv2(&r, &b, |a, b| a.bvlshr(b)), &a)));
                }
                if fl.nsw {
                    poison_if(not(&eq(&bv2(&r, &b, |a, b| a.bvashr(b)), &a)));
                }
                if fl.exact {
                    poison_if(not(&eq(&bv2(&r, &b, |a, b| a.bvshl(b)), &a)));
                }
                r
            }
            BinOp::And => bv2(&a, &b, |a, b| a.bvand(b)),
            BinOp::Or => {
                if fl.disjoint {
                    poison_if(not(&eq(&bv2(&a, &b, |a, b| a.bvand(b)), &zero)));
                }
                bv2(&a, &b, |a, b| a.bvor(b))
            }
            BinOp::Xor => bv2(&a, &b, |a, b| a.bvxor(b)),
        };
        Val::int(r).add_poison(&bad)
    }
}
