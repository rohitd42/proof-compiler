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

/// Something visible from outside, kept to explain differences.
pub struct Event {
    pub cond: Bool,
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
    /// Some object's address was turned into a number.
    pub exposed: bool,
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
    pub allocations: u32,
    pub log: Vec<Event>,
    /// Assumptions made along the way, in words.
    pub notes: BTreeSet<String>,
    /// Global variables, output, or freeing: effects besides memory accesses.
    pub effects: bool,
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
            exposed: false,
            nondet_used: false,
            aborts: End::never(),
            diverges: End::never(),
            bounds: ff(),
            gave_up: vec![],
            reused: BTreeSet::new(),
            floats: Floats::new(setup.exact_floats),
            escaped: BTreeSet::new(),
            allocations: 0,
            log: vec![],
            notes: BTreeSet::new(),
            effects: false,
            recursed: false,
            opaque_used: false,
            unbounded: Unbounded::default(),
            made: vec![],
            replay: vec![],
            cuts: BTreeSet::new(),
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
        self.segment(f, 0, Frame { st: State::new(), env })
    }

    /// Runs from a cut point until the function ends or reaches a cut point again.
    pub fn resume(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Outcome> {
        self.choices = "cut any";
        self.segment(f, at, fr)
    }

    fn segment(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Outcome> {
        self.blocks_run = 0;
        let run = self.walk(f, at, fr)?;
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
        })
    }

    fn walk(&mut self, f: &'m Function, at: usize, fr: Frame) -> Res<Run<'m>> {
        let cfg = self.cfg(f)?;
        let mut run = Run { f, cfg: cfg.clone(), pending: vec![], arrivals: BTreeMap::new(), returns: None, loops: vec![] };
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
        let run = self.walk(f, 0, Frame { st, env })?;
        let locals: BTreeSet<u32> = self.made[first_local..].iter().copied().collect();
        Ok(run.returns.map(|(mut st, v)| {
            // Stack slots die with the function; using them later is undefined.
            st.objects.retain(|id, _| !locals.contains(id) || self.objects[*id as usize].kind != Kind::Stack);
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
        if self.calls.len() == 1 && self.cuts.contains(&to) {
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
            Op::Load { ty, ptr, align, noundef, nonnull, range, .. } => {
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
                let v = self.decode(ty, &cells, *noundef)?;
                let attrs = Attrs { noundef: *noundef, nonnull: *nonnull, range: range.clone(), ..Attrs::default() };
                let v = self.promise(&v, &attrs, &mut fr.st)?;
                set(fr, v)
            }
            Op::Store { ty, value, ptr, align, .. } => {
                let p = self.pointer(ptr, fr)?;
                let v = self.value(ty, value, &fr.env, &mut fr.st)?;
                let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
                let cells = self.encode(ty, &v)?;
                self.write_cells(&mut fr.st, &p, &cells, align, &tt())?;
                Ok(Next::Continue)
            }
            Op::Alloca { ty, count, align } => {
                let count = match count {
                    None => 1,
                    Some((t, v)) => match self.value(t, v, &fr.env, &mut fr.st)? {
                        Val::Int(b, _) => b.bv().as_u64().ok_or("stack allocation of variable size")?,
                        _ => return Err("stack allocation size".into()),
                    },
                };
                let size = self.m.size_of(ty)?.saturating_mul(count);
                let align = align.map_or_else(|| self.m.align_of(ty), Ok)?;
                if size > MAX_BYTES {
                    return Err(format!("object of {size} bytes"));
                }
                let id = self.new_object(Kind::Stack, u64c(size), align, None);
                fr.st.objects.insert(id, Content { data: Data::blank(Some(size), false), live: tt() });
                set(fr, Val::ptr(Ptr::new(Base::Object(id), u64c(0))))
            }
            Op::AtomicRmw { op, ptr, ty, value } => {
                let p = self.pointer(ptr, fr)?;
                let (n, align) = (self.m.store_size(ty)?, self.m.align_of(ty)?);
                let cells = self.read_cells(&mut fr.st, &p, n, align, &tt())?;
                let old = self.decode(ty, &cells, true)?;
                let v = self.value(ty, value, &fr.env, &mut fr.st)?;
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
                self.notes.insert("no other thread interferes".into());
                set(fr, old)
            }
            Op::CmpXchg { ptr, ty, expected, new } => {
                let p = self.pointer(ptr, fr)?;
                let (n, align) = (self.m.store_size(ty)?, self.m.align_of(ty)?);
                let cells = self.read_cells(&mut fr.st, &p, n, align, &tt())?;
                let old = self.decode(ty, &cells, true)?;
                let expected = self.value(ty, expected, &fr.env, &mut fr.st)?;
                let new = self.value(ty, new, &fr.env, &mut fr.st)?;
                let hit = match (&old, &expected) {
                    (Val::Int(x, _), Val::Int(y, _)) => x.eq(y),
                    (Val::Ptr(x), Val::Ptr(y)) => eq_ptr(x, y),
                    _ => return Err("atomic operation on this type".into()),
                };
                let cells = self.encode(ty, &Val::ite(&hit, &new, &old)?)?;
                self.write_cells(&mut fr.st, &p, &cells, align, &tt())?;
                self.notes.insert("no other thread interferes".into());
                set(fr, Val::Agg(vec![old, Val::bool(hit)]))
            }
            Op::Call(call) => match self.call(call, fr)? {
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
                let null = eq_ptr(p, &Ptr::null());
                v = v.add_poison(&null);
            }
        if a.noundef {
            st.path.push(&not(&v.poison()));
            v = v.sound();
        }
        Ok(v)
    }

    /// `None`: control does not come back. `Some(None)`: returned nothing.
    fn call(&mut self, call: &'m Call, fr: &mut Frame) -> Res<Option<Option<Val>>> {
        let Value::Global(name) = &call.callee else { return Err("call through a function pointer".into()) };
        if self.m.ignored_calls.iter().any(|n| name.contains(n.as_str())) {
            return Ok(Some(None));
        }
        if let Some(r) = self.ignorable(name) {
            return Ok(Some(r));
        }
        let callee = self.m.function(name);
        let mut args = vec![];
        for (i, (ty, attrs, v)) in call.args.iter().enumerate() {
            if attrs.passing.as_deref() == Some("byval") {
                return Err("argument passed by value in memory".into());
            }
            let v = self.value(ty, v, &fr.env, &mut fr.st)?;
            let v = self.promise(&v, attrs, &mut fr.st)?;
            args.push(match callee.and_then(|f| f.params.get(i)) {
                Some(p) => self.promise(&v, &p.attrs, &mut fr.st)?,
                None => v,
            });
        }
        if let Some(f) = callee.filter(|f| !f.blocks.is_empty()) {
            if args.len() != f.params.len() {
                return Err(format!("call to {name} with unexpected arguments"));
            }
            if let Some(known) = self.setup.proven.get(&f.name)
                && let Some(r) = self.reuse(known, f, &args, &mut fr.st) {
                    return Ok(Some(r));
                }
            if f.name == self.calls[0]
                && let Some(common) = self.setup.summarize {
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
        // Panics, `abort` and traps all look the same from outside: the call ends
        // the program abnormally.
        if call.noreturn || callee.is_some_and(|f| f.attrs.noreturn) || name == "llvm.trap" || name == "llvm.ubsantrap" {
            self.aborts.add(&fr.st, &tt());
            return Ok(None);
        }
        let pure = callee.is_some_and(|f| f.attrs.pure);
        self.external(name, pure, call, &args, &mut fr.st).map(Some)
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

    fn global(&mut self, name: &str) -> Res<Val> {
        if let Some(&id) = self.globals.get(name) {
            return Ok(Val::ptr(Ptr::new(Base::Object(id), u64c(0))));
        }
        if self.m.function(name).is_some() {
            return Err("function pointer".into());
        }
        let g = self.m.globals.get(name).ok_or_else(|| format!("unknown global {name}"))?;
        let align = g.align.map_or_else(|| self.m.align_of(&g.ty), Ok)?;
        let size = self.m.size_of(&g.ty)?;
        if size > MAX_BYTES && g.constant {
            return Err(format!("constant of {size} bytes"));
        }
        if !g.constant {
            let plain = names::plain(name);
            if self.m.globals.iter().any(|(n, o)| n != name && !o.constant && names::plain(n) == plain) {
                return Err(format!("several global variables called {plain}"));
            }
            let initial = global_contents(&plain, size);
            let id = self.new_object(Kind::Global(plain), u64c(size), align, Some(initial));
            self.globals.insert(name.into(), id);
            self.effects = true;
            self.notes.insert("pointers from the caller do not point into global variables".into());
            return Ok(Val::ptr(Ptr::new(Base::Object(id), u64c(0))));
        }
        let init = g.init.as_ref().ok_or_else(|| format!("external constant {name}"))?;
        // Register first, so constants may refer to each other.
        let blank = Content { data: Data::blank(Some(0), false), live: tt() };
        let id = self.new_object(Kind::Constant, u64c(size), align, Some(blank));
        self.globals.insert(name.into(), id);
        let v = self.value(&g.ty, init, &vec![], &mut State::new())?;
        let mut cells = self.encode(&g.ty, &v)?;
        cells.resize(size as usize, Cell::undef());
        self.objects[id as usize].initial = Some(Content { data: Data::Cells(Rc::new(cells)), live: tt() });
        Ok(Val::ptr(Ptr::new(Base::Object(id), u64c(0))))
    }

    /// Builds a value of any type from a rule for integers and one for pointers.
    fn fill(&mut self, ty: &Type, leaf: &mut dyn FnMut(&mut Self, &Type) -> Res<Val>) -> Res<Val> {
        match self.m.resolve(ty).clone() {
            t @ (Type::Int(_) | Type::Float(_) | Type::Ptr) => leaf(self, &t),
            Type::Struct { fields, .. } => {
                fields.iter().map(|t| self.fill(t, leaf)).collect::<Res<Vec<_>>>().map(Val::Agg)
            }
            Type::Array(t, n) if n <= 1 << 14 => {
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
                Type::Float(w) => Ok(Val::int(BV::from_u64(*b, *w))),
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
                let (Val::Int(x, p), Val::Int(y, q)) = (&a, &b) else {
                    return Err(format!("arithmetic on type {ty}"));
                };
                Ok(self.binary(*op, fl, x, y, q, st).add_poison(&or(p, q)))
            }
            Op::FBin(op, fast, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                let (Val::Int(x, p), Val::Int(y, q)) = (&a, &b) else {
                    return Err(format!("arithmetic on type {ty}"));
                };
                let (x, y) = (x.bv(), y.bv());
                let r = self.float_binary(*op, &x, &y);
                let bad = self.fast_poison(fast, &[&x, &y, &r])?;
                Ok(Val::int(r).add_poison(&or(&bad, &or(p, q))))
            }
            Op::FNeg(fast, ty, v) => {
                let v = self.value(ty, v, env, st)?;
                let Val::Int(x, p) = &v else { return Err(format!("arithmetic on type {ty}")) };
                let bad = self.fast_poison(&Fast { loose: false, ..*fast }, &[&x.bv()])?;
                Ok(Val::int(float::neg(&x.bv())).add_poison(&or(&bad, p)))
            }
            Op::Fcmp(pred, fast, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                let (Val::Int(x, p), Val::Int(y, q)) = (&a, &b) else {
                    return Err(format!("comparison of type {ty}"));
                };
                let (x, y) = (x.bv(), y.bv());
                let bad = self.fast_poison(&Fast { loose: false, ..*fast }, &[&x, &y])?;
                Ok(Val::bool(float::compare(*pred, &x, &y)).add_poison(&or(&bad, &or(p, q))))
            }
            Op::Icmp(pred, fl, ty, a, b) => {
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                let r = match (&a, &b) {
                    (Val::Int(x, _), Val::Int(y, _)) => {
                        let mut r = Val::bool(compare(*pred, x, y));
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
                        Pred::Eq => eq_ptr(x, y),
                        Pred::Ne => not(&eq_ptr(x, y)),
                        _ => {
                            let one = |p: &Ptr| p.targets.iter().all(|t| matches!(t.base, Base::Caller(_)));
                            let same = x.targets.len() == 1 && y.targets.len() == 1 && x.targets[0].base == y.targets[0].base;
                            if !same && !(one(x) && one(y)) {
                                return Err("ordering pointers into different objects".into());
                            }
                            let (x, y) = if same {
                                (x.targets[0].off.clone(), y.targets[0].off.clone())
                            } else {
                                (self.ptr_to_int(x), self.ptr_to_int(y))
                            };
                            compare(*pred, &Bits::V(x), &Bits::V(y))
                        }
                    }),
                    _ => return Err(format!("comparison of type {ty}")),
                };
                Ok(r.add_poison(&or(&a.poison(), &b.poison())))
            }
            Op::Cast(c, fl, ty, v, to) => {
                let v = self.value(ty, v, env, st)?;
                self.cast(*c, fl, &v, to)
            }
            Op::Select((ct, c), (ty, a), (_, b)) => {
                let c = self.value(ct, c, env, st)?;
                let Val::Int(c, p) = &c else { return Err("vector select".into()) };
                let a = self.value(ty, a, env, st)?;
                let b = self.value(ty, b, env, st)?;
                Ok(Val::ite(&c.bool(), &a, &b)?.add_poison(p))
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
                let a = self.ptr_to_int(p);
                Ok(Val::int(zext(&trunc(&a, *w), *w)).add_poison(&p.poison))
            }
            (Cast::IntToPtr, Val::Int(b, p), Type::Ptr) => {
                let a = trunc(&zext(&b.bv(), 64), 64);
                if self.exposed && !is_num(&a) {
                    return Err("integer turned back into a pointer".into());
                }
                Ok(Val::ptr(Ptr::new(Base::Caller(None), a)).add_poison(p))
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

/// What a global variable holds when the function starts: the same unknown bytes
/// on both sides.
pub fn global_contents(name: &str, size: u64) -> Content {
    let data = if size <= 64 {
        let byte = |k| Cell::Byte { v: BV::new_const(format!("global {name} byte {k}"), 8), poison: ff(), undef: ff() };
        Data::Cells(Rc::new((0..size).map(byte).collect()))
    } else {
        let data = Array::new_const(format!("global {name}"), &z3::Sort::bitvector(64), &z3::Sort::bitvector(8));
        Data::Bytes { data, init: flags(true) }
    };
    Content { data, live: tt() }
}

/// Quick check whether a path can be taken at all; `true` when unsure.
fn feasible(path: &Bool) -> bool {
    let s = Solver::new();
    let mut p = Params::new();
    p.set_u32("timeout", 250);
    let _ = s.set_params(&p);
    s.assert(path);
    s.check() != SatResult::Unsat
}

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
