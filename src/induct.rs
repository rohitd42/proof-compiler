//! Full proofs for loops and recursion, by induction.
//!
//! Loops are cut at a block that every trip around them passes, and the cuts of
//! both sides are paired. For each pair we look for a relation between the two
//! states that holds on arrival and is kept by every segment of code between cuts.
//! If the sides also always take the same next step, they behave the same for any
//! number of iterations: they finish together, equal, or run forever together.
//!
//! Relations are found, not guessed: start from everything true of one reachable
//! pair of states, ask the solver for a pair that breaks it, and drop what broke.
//! What remains is proven, since the last question has no answer. A relation that
//! turns out too weak proves nothing, which is a missed proof and never a wrong one.

use crate::affine::{Ring, equations};
use crate::cfg::Cfg;
use crate::compare::{Compared, whole};
use crate::equiv::{apart, ask};
use crate::exec::*;
use crate::ir::{Function, Module};
use crate::memory::*;
use crate::sym::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::time::Instant;
use z3::ast::{Array, Ast, BV, Bool, Dynamic};
use z3::{Model, SatResult, Sort};

/// Prefix of every variable that stands for a value at a cut.
const VAR: &str = "cut ";
const MAX_COLUMNS: usize = 60;
const MAX_ROUNDS: usize = 12;
const MAX_QUESTIONS: usize = 400;

pub struct Done {
    /// Assumptions made, in words.
    pub notes: BTreeSet<String>,
    pub reused: BTreeSet<String>,
    /// Neither side touches memory or anything else outside itself.
    pub pure: bool,
}

pub struct Task<'a> {
    pub funcs: [&'a Function; 2],
    pub modules: [&'a Module; 2],
    pub setups: [Setup<'a>; 2],
    pub args: &'a [Val],
    pub pre: Bool,
    /// The loops that did not finish within the bound.
    pub heads: [BTreeSet<usize>; 2],
    /// `pre` contains promises that a recursive call would have to keep.
    pub assumed: bool,
    pub ignore_undefined: bool,
    pub deadline: Instant,
}

/// Proves both functions equal for every number of iterations, or says what stood
/// in the way.
pub fn prove(t: &Task) -> Res<Done> {
    let cfgs = [Cfg::new(t.funcs[0])?, Cfg::new(t.funcs[1])?];
    let loops = [0, 1].map(|i| cfgs[i].loop_heads().into_iter().filter(|h| t.heads[i].contains(h)).collect::<Vec<_>>());
    if loops[0].len() != loops[1].len() {
        return Err("the loops do not pair up".into());
    }
    // Compilers put the exit test before or after the body, so where to cut varies.
    let place = |i: usize, style: usize| -> Vec<usize> {
        let at = |h: &usize| {
            let c = cfgs[i].cut_points(*h);
            c[style.min(c.len() - 1)]
        };
        loops[i].iter().map(at).collect()
    };
    let mut why: Option<Failed> = None;
    // The cheapest reading of arithmetic comes first; see `Setup::opaque`.
    for opaque in [true, false] {
        let mut tried = BTreeSet::new();
        let mut opaque_used = false;
        for (x, y) in [(0, 0), (0, 1), (1, 0), (1, 1), (9, 9), (0, 9), (9, 0), (1, 9), (9, 1)] {
            let cuts = [place(0, x), place(1, y)];
            if !tried.insert(cuts.clone()) {
                continue;
            }
            // Equations alone are often enough, and much easier on the solver.
            for ordered in [false, true] {
                let mut attempt = Attempt::new(t, &cfgs, cuts.clone(), ordered, opaque);
                let result = attempt.run();
                opaque_used |= attempt.x.iter().any(|x| x.opaque_used);
                let e = match result {
                    Ok(done) => return Ok(done),
                    Err(e) => e,
                };
                let hopeless = e.0 < 2;
                if why.as_ref().is_none_or(|w| e.0 > w.0) {
                    why = Some(e);
                }
                if hopeless {
                    break;
                }
            }
            if Instant::now() > t.deadline {
                break;
            }
        }
        if !opaque_used {
            break;
        }
    }
    Err(why.map_or("no way to cut the loops".into(), |w| w.1))
}

/// How far an attempt got, to report the most telling failure.
type Failed = (u8, String);

struct Shape {
    env: Env,
    objects: BTreeMap<u32, Content>,
}

/// State that must be the same on both sides at a cut.
#[derive(Clone, PartialEq)]
struct Shared {
    caller: Array,
    history: BV,
    freed: Option<Array>,
    globals: BTreeMap<String, Data>,
}

struct Column {
    term: BV,
    side: usize,
    var: bool,
}

#[derive(Default)]
struct Point {
    shape: [Option<Shape>; 2],
    shared: Option<Shared>,
    columns: Vec<Column>,
    seen: Vec<Vec<u64>>,
    seen_low: Vec<Vec<u64>>,
    /// Candidate facts that no arrival has broken yet.
    facts: Vec<Bool>,
    /// What is currently claimed; nothing is known to arrive while this is absent.
    relation: Option<Bool>,
    /// An equation with odd factors, most likely true only of the states seen so far.
    odd: Option<Bool>,
}

struct Segment {
    out: [Outcome; 2],
    /// Promised non-overlap of pointers used in this stretch.
    apart: Bool,
}

struct Attempt<'t, 'a> {
    t: &'t Task<'a>,
    cfgs: &'t [Cfg; 2],
    cuts: [Vec<usize>; 2],
    x: [Exec<'a>; 2],
    points: Vec<Point>,
    /// By starting point; the function's own start is the last one.
    segments: BTreeMap<usize, Segment>,
    /// Stack slots and allocations each segment made, so a rerun reuses them.
    made: BTreeMap<(usize, usize), Vec<u32>>,
    questions: usize,
    wrote: bool,
    touched: bool,
    /// Consider how variables are ordered, not just equations between them.
    ordered: bool,
}

fn is_var(a: &dyn Ast) -> bool {
    let a = Dynamic::from_ast(a);
    a.is_app() && a.num_children() == 0 && a.decl().name().starts_with(VAR)
}

fn fresh(a: &dyn Ast) -> bool {
    mentions(a, VAR)
}

fn val_varies(v: &Val) -> bool {
    match v {
        Val::Int(b, p) => fresh(p) || match b {
            Bits::B(b) => fresh(b),
            Bits::V(v) => fresh(v),
        },
        Val::Ptr(p) => fresh(&p.poison) || p.targets.iter().any(|t| fresh(&t.off) || fresh(&t.cond)),
        Val::Agg(vs) => vs.iter().any(val_varies),
    }
}

fn cell_varies(c: &Cell) -> bool {
    match c {
        Cell::Byte { v, poison, undef } => fresh(v) || fresh(poison) || fresh(undef),
        Cell::Part(v, ..) => val_varies(v),
        Cell::Mixed => false,
    }
}

fn data_varies(d: &Data) -> bool {
    match d {
        Data::Cells(c) => c.iter().any(cell_varies),
        Data::Bytes { data, init } => fresh(data) || fresh(init),
    }
}

/// A variable shaped like both values.
fn vague(name: &str, old: &Val, new: &Val) -> Res<Val> {
    let poison = Bool::new_const(format!("{name} poison"));
    Ok(match (old, new) {
        (Val::Int(a, _), Val::Int(b, _)) if a.width() == b.width() => {
            let bits = if a.width() == 1 { Bits::B(Bool::new_const(name)) } else { Bits::V(BV::new_const(name, a.width())) };
            Val::Int(bits, poison)
        }
        (Val::Ptr(p), Val::Ptr(q)) => {
            let mut bases: Vec<Base> = p.targets.iter().chain(&q.targets).map(|t| t.base).collect();
            bases.sort();
            bases.dedup();
            let base = match bases.as_slice() {
                [b] => *b,
                bs if bs.iter().all(|b| matches!(b, Base::Caller(_))) => Base::Caller(None),
                _ => return Err("a pointer moves between objects".into()),
            };
            let mut p = Ptr::new(base, BV::new_const(name, 64));
            p.poison = poison;
            Val::ptr(p)
        }
        (Val::Agg(a), Val::Agg(b)) if a.len() == b.len() => {
            Val::Agg(a.iter().zip(b).enumerate().map(|(i, (a, b))| vague(&format!("{name}.{i}"), a, b)).collect::<Res<_>>()?)
        }
        _ => return Err("a value changes shape".into()),
    })
}

/// Keeps a value that is the same on every arrival, and lets go of others.
fn widen(name: &str, old: Option<&Val>, new: &Val) -> Res<Val> {
    match old {
        None if !val_varies(new) => Ok(new.clone()),
        Some(o) if o == new => Ok(o.clone()),
        o => vague(name, o.unwrap_or(new), new),
    }
}

fn widen_data(name: &str, old: Option<&Data>, new: &Data) -> Res<Data> {
    match (old, new) {
        (None, d) if !data_varies(d) => return Ok(d.clone()),
        (Some(o), d) if o == d => return Ok(o.clone()),
        _ => {}
    }
    match (old.unwrap_or(new), new) {
        (Data::Bytes { data, init }, Data::Bytes { data: d, init: i }) => {
            let keep = |a: &Array, b: &Array| old.is_some() && a == b;
            Ok(Data::Bytes {
                data: if keep(data, d) { data.clone() } else { Array::new_const(format!("{name} bytes"), &Sort::bitvector(64), &Sort::bitvector(8)) },
                init: if keep(init, i) || is_all(init) && is_all(i) { init.clone() } else { Array::new_const(format!("{name} written"), &Sort::bitvector(64), &Sort::bool()) },
            })
        }
        (Data::Cells(a), Data::Cells(b)) if a.len() == b.len() => {
            let mut out: Vec<Cell> = vec![];
            while out.len() < a.len() {
                let k = out.len();
                let name = format!("{name}[{k}]");
                if a[k] == b[k] && (old.is_some() || !cell_varies(&a[k])) {
                    out.push(a[k].clone());
                    continue;
                }
                if let Some((v, n)) = common_value(&name, a, b, k)? {
                    let v = Rc::new(v);
                    out.extend((0..n).map(|i| Cell::Part(v.clone(), i, n)));
                    continue;
                }
                for c in [&a[k], &b[k]] {
                    if !matches!(c.clone().split(), Cell::Byte { .. }) {
                        return Err("memory changes between pointers and other data".into());
                    }
                }
                let flag = |what: &str| Bool::new_const(format!("{name} {what}"));
                out.push(Cell::Byte { v: BV::new_const(name.clone(), 8), poison: flag("poison"), undef: flag("undef") });
            }
            Ok(Data::Cells(Rc::new(out)))
        }
        _ => Err("an object changes its layout".into()),
    }
}

fn is_all(a: &Array) -> bool {
    *a == flags(true)
}

/// Whether a value was never written.
fn blank(cells: &[Cell], k: usize, n: u8) -> bool {
    (0..usize::from(n)).all(|i| matches!(cells.get(k + i), Some(Cell::Byte { undef, .. }) if is_true(undef)))
}

/// A variable for a whole number or pointer both sides store at `k`.
fn common_value(name: &str, a: &[Cell], b: &[Cell], k: usize) -> Res<Option<(Val, u8)>> {
    let at = |c: &[Cell]| match &c[k] {
        Cell::Part(v, 0, n) if whole(c, k, *n) => Some((v.clone(), *n)),
        _ => None,
    };
    let pointer = |v: &Val| matches!(v, Val::Ptr(_));
    Ok(match (at(a), at(b)) {
        (Some((v, n)), Some((w, m))) if n == m && (pointer(&v) == pointer(&w)) => match (&*v, &*w) {
            (Val::Int(x, _), Val::Int(y, _)) if x.width() != y.width() => None,
            _ => Some((vague(name, &v, &w)?, n)),
        },
        (Some((v, n)), None) if pointer(&v) && blank(b, k, n) => Some((vague(name, &v, &v)?, n)),
        (None, Some((v, n))) if pointer(&v) && blank(a, k, n) => Some((vague(name, &v, &v)?, n)),
        _ => None,
    })
}

/// What each variable of a cut is on one particular arrival.
#[derive(Default)]
struct Binding(Vec<(Dynamic, Dynamic)>);

impl Binding {
    /// Nothing is known about a value whose shape does not fit.
    fn unknown(&mut self, var: &dyn Ast) {
        if is_var(var) {
            self.0.push((Dynamic::from_ast(var), Dynamic::fresh_const("cut any", &var.get_sort())));
        }
    }
    fn unknown_val(&mut self, var: &Val) {
        match var {
            Val::Int(b, p) => {
                match b {
                    Bits::B(b) => self.unknown(b),
                    Bits::V(v) => self.unknown(v),
                }
                self.unknown(p);
            }
            Val::Ptr(p) => {
                p.targets.iter().for_each(|t| self.unknown(&t.off));
                self.unknown(&p.poison);
            }
            Val::Agg(vs) => vs.iter().for_each(|v| self.unknown_val(v)),
        }
    }
    fn add(&mut self, var: &dyn Ast, value: &dyn Ast) {
        if is_var(var) {
            self.0.push((Dynamic::from_ast(var), Dynamic::from_ast(value)));
        }
    }
    fn val(&mut self, var: &Val, value: &Val) -> Res<()> {
        match (var, value) {
            (Val::Int(a, p), Val::Int(b, q)) => {
                match (a, b) {
                    (Bits::B(a), b) => self.add(a, &b.bool()),
                    (Bits::V(a), b) => self.add(a, &b.bv()),
                }
                self.add(p, q);
            }
            (Val::Ptr(a), Val::Ptr(b)) => {
                if let [t] = a.targets.as_slice() {
                    let off = b.targets.iter().map(|t| (&t.cond, t.off.clone())).reduce(|x, y| (x.0, ite(y.0, &y.1, &x.1)));
                    self.add(&t.off, &off.ok_or("empty pointer")?.1);
                }
                self.add(&a.poison, &b.poison);
            }
            (Val::Agg(a), Val::Agg(b)) => {
                for (a, b) in a.iter().zip(b) {
                    self.val(a, b)?;
                }
            }
            _ => return Err("a value changes shape".into()),
        }
        Ok(())
    }
    fn data(&mut self, var: &Data, value: &Data) -> Res<()> {
        match (var, value) {
            (Data::Bytes { data, init }, Data::Bytes { data: d, init: i }) => {
                self.add(data, d);
                self.add(init, i);
            }
            (Data::Cells(a), Data::Cells(b)) => {
                for (k, (x, y)) in a.iter().zip(b.iter()).enumerate() {
                    match (x, y) {
                        (Cell::Part(v, 0, _), Cell::Part(w, 0, _)) => self.val(v, w)?,
                        (Cell::Part(v, 0, n), _) if blank(b, k, *n) => {
                            if let Val::Ptr(p) = &**v {
                                self.add(&p.targets[0].off, &u64c(0));
                                self.add(&p.poison, &tt());
                            }
                        }
                        (Cell::Part(v, 0, _), _) => self.unknown_val(v),
                        (Cell::Part(..), _) => {}
                        (Cell::Byte { v, poison, undef }, y) => {
                            if let Cell::Byte { v: w, poison: p, undef: u } = y.clone().split() {
                                self.add(v, &w);
                                self.add(poison, &p);
                                self.add(undef, &u);
                            } else {
                                self.unknown(v);
                                self.unknown(poison);
                                self.unknown(undef);
                            }
                        }
                        (Cell::Mixed, _) => {}
                    }
                }
            }
            _ => return Err("an object changes its layout".into()),
        }
        Ok(())
    }
    fn apply<T: Ast>(&self, a: &T) -> T {
        let pairs: Vec<(&Dynamic, &Dynamic)> = self.0.iter().map(|(a, b)| (a, b)).collect();
        a.substitute(&pairs)
    }
}

impl<'t, 'a> Attempt<'t, 'a> {
    fn new(t: &'t Task<'a>, cfgs: &'t [Cfg; 2], cuts: [Vec<usize>; 2], ordered: bool, opaque: bool) -> Self {
        let mut x = [0, 1].map(|i| Exec::new(t.modules[i], Setup { opaque, ..t.setups[i] }));
        for i in 0..2 {
            x[i].cuts = cuts[i].iter().copied().collect();
        }
        let points = cuts[0].iter().map(|_| Point::default()).collect();
        Attempt { t, cfgs, cuts, x, points, segments: BTreeMap::new(), made: BTreeMap::new(), questions: 0, wrote: false, touched: false, ordered }
    }

    fn start(&self) -> usize {
        self.points.len()
    }

    fn run(&mut self) -> Result<Done, Failed> {
        let early = |e: String| (1, e);
        self.run_segment(self.start()).map_err(early)?;
        // Cheap test that the loops are entered under the same conditions.
        self.in_step(self.start(), true).map_err(|e| (0, e))?;
        self.find_shapes().map_err(early)?;
        for p in 0..self.points.len() {
            self.columns(p).map_err(early)?;
        }
        self.find_relations().map_err(|e| (2, e))?;
        let mut from: Vec<usize> = (0..self.points.len()).filter(|&p| self.points[p].relation.is_some()).collect();
        from.push(self.start());
        for s in from {
            self.in_step(s, false).map_err(|e| (3, e))?;
        }
        if self.x.iter().any(|x| x.recursed) {
            let plain = |x: &Exec| !x.effects && x.allocations == 0 && !x.nondet_used;
            if self.wrote || self.t.assumed || !self.x.iter().all(plain) {
                return Err((3, "recursion with side effects".into()));
            }
        }
        Ok(Done {
            notes: self.x.iter().flat_map(|x| x.notes.iter().cloned()).collect(),
            reused: self.x.iter().flat_map(|x| x.reused.iter().cloned()).collect(),
            pure: !self.touched && self.x.iter().all(|x| !x.effects && x.allocations == 0 && !x.nondet_used),
        })
    }

    fn run_segment(&mut self, from: usize) -> Res<()> {
        // A global variable met for the first time starts from what is known about
        // it at the cut, which takes another run.
        let globals = |t: &Self| t.x.iter().flat_map(|x| &x.objects).filter(|o| matches!(o.kind, Kind::Global(_))).count();
        loop {
            let before = globals(self);
            self.run_once(from)?;
            if from == self.start() || globals(self) == before {
                return Ok(());
            }
        }
    }

    fn run_once(&mut self, from: usize) -> Res<()> {
        let mut outs = vec![];
        let mut apart_all = tt();
        for i in 0..2 {
            let f = self.t.funcs[i];
            let frame = (from != self.start()).then(|| self.frame(from, i)).transpose()?;
            let x = &mut self.x[i];
            x.replay = self.made.remove(&(from, i)).unwrap_or_default();
            x.made.clear();
            let out = match frame {
                None => x.begin(f, self.t.args.to_vec())?,
                Some(fr) => x.resume(f, self.cuts[i][from], fr)?,
            };
            self.made.insert((from, i), std::mem::take(&mut x.made));
            self.touched |= !out.accesses.is_empty();
            self.wrote |= out.accesses.iter().any(|a| a.write);
            apart_all = and(&apart_all, &apart(f, &out.accesses)?.0);
            outs.push(out);
        }
        let b = outs.pop().unwrap();
        let a = outs.pop().unwrap();
        self.segments.insert(from, Segment { out: [a, b], apart: apart_all });
        Ok(())
    }

    /// The state execution resumes from at a cut.
    fn frame(&self, p: usize, side: usize) -> Res<Frame> {
        let pt = &self.points[p];
        let (Some(shape), Some(shared)) = (&pt.shape[side], &pt.shared) else { return Err("a loop only one side reaches".into()) };
        let mut st = State::new();
        st.caller = shared.caller.clone();
        st.history = shared.history.clone();
        st.freed = shared.freed.clone();
        st.objects = shape.objects.clone();
        for (id, o) in self.x[side].objects.iter().enumerate() {
            if let Kind::Global(n) = &o.kind
                && let Some(d) = shared.globals.get(n) {
                    st.objects.insert(id as u32, Content { data: d.clone(), live: tt() });
                }
        }
        Ok(Frame { st, env: shape.env.clone() })
    }

    /// Runs every segment, letting go of values that change between arrivals, until
    /// the picture is stable.
    fn find_shapes(&mut self) -> Res<()> {
        let mut dirty = BTreeSet::from([self.start()]);
        for _ in 0..MAX_ROUNDS {
            let mut changed = BTreeSet::new();
            for s in std::mem::take(&mut dirty) {
                for p in 0..self.points.len() {
                    let seg = &self.segments[&s];
                    let both = [0, 1].map(|i| seg.out[i].arrivals.get(&self.cuts[i][p]).cloned());
                    match both {
                        [None, None] => {}
                        [Some(a), Some(b)] => {
                            for (i, fr) in [a, b].iter().enumerate() {
                                if self.absorb(p, i, fr)? {
                                    changed.insert(p);
                                }
                            }
                        }
                        [a, b] => {
                            // Fine as long as it never really happens; checked later.
                            let _ = (a, b);
                        }
                    }
                }
            }
            if changed.is_empty() {
                return Ok(());
            }
            for &p in &changed {
                self.run_segment(p)?;
            }
            dirty = changed;
        }
        Err("the loops' variables do not settle".into())
    }

    fn absorb(&mut self, p: usize, side: usize, fr: &Frame) -> Res<bool> {
        let x = &self.x[side];
        let live = &self.cfgs[side].live_in[self.cuts[side][p]];
        let pt = &mut self.points[p];
        let mut changed = false;

        // State both sides share.
        let globals: BTreeMap<String, Data> = x
            .objects
            .iter()
            .enumerate()
            .filter_map(|(id, o)| match &o.kind {
                Kind::Global(n) => fr.st.content(id as u32, &x.objects).map(|c| (n.clone(), c.data)),
                _ => None,
            })
            .collect();
        let old = pt.shared.as_ref();
        let bytes = |what: &str| Array::new_const(format!("{VAR}{p} {what}"), &Sort::bitvector(64), &Sort::bitvector(8));
        let mut new = Shared {
            caller: match old {
                Some(o) if o.caller == fr.st.caller => o.caller.clone(),
                None if !fresh(&fr.st.caller) => fr.st.caller.clone(),
                _ => bytes("memory"),
            },
            history: match old {
                Some(o) if o.history == fr.st.history => o.history.clone(),
                None if !fresh(&fr.st.history) => fr.st.history.clone(),
                _ => BV::new_const(format!("{VAR}{p} history"), 64),
            },
            freed: match (old.map(|o| &o.freed), &fr.st.freed) {
                (Some(o), n) if o == n => o.clone(),
                (None, None) => None,
                (None, Some(f)) if !fresh(f) => Some(f.clone()),
                _ => Some(Array::new_const(format!("{VAR}{p} freed"), &Sort::bitvector(64), &Sort::bool())),
            },
            globals: old.map(|o| o.globals.clone()).unwrap_or_default(),
        };
        for (n, d) in &globals {
            // Unmentioned so far means it still had its first value.
            let initial = x.objects.iter().find(|o| o.kind == Kind::Global(n.clone())).and_then(|o| o.initial.clone());
            let known = new.globals.get(n).cloned().or_else(|| old.is_some().then(|| initial.map(|c| c.data)).flatten());
            // Pointers cannot be shared as such, only as numbers.
            let mut w = widen_data(&format!("{VAR}{p} global {n}"), known.as_ref(), d)?;
            if w != *d
                && let Data::Cells(c) = &w {
                    let byte = |k| Cell::Byte { v: BV::new_const(format!("{VAR}{p} global {n}[{k}]"), 8), poison: ff(), undef: ff() };
                    w = Data::Cells(Rc::new(c.iter().enumerate().map(|(k, c)| if cell_varies(c) { byte(k) } else { c.clone() }).collect()));
                }
            new.globals.insert(n.clone(), w);
        }
        if old != Some(&new) {
            changed = true;
            pt.shared = Some(new);
        }

        // Each side's own registers and objects.
        let name = |what: String| format!("{VAR}{p} {} {what}", ["a", "b"][side]);
        let first = pt.shape[side].is_none();
        let shape = pt.shape[side].get_or_insert_with(|| Shape { env: vec![None; fr.env.len()], objects: BTreeMap::new() });
        for &r in live {
            let Some(v) = &fr.env[r] else { continue };
            let w = widen(&name(format!("r{r}")), shape.env[r].as_ref(), v)?;
            if shape.env[r].as_ref() != Some(&w) {
                shape.env[r] = Some(w);
                changed = true;
            }
        }
        let here: BTreeMap<u32, &Content> = fr
            .st
            .objects
            .iter()
            .filter(|(id, c)| !is_false(&c.live) && !matches!(x.objects[**id as usize].kind, Kind::Global(_)))
            .map(|(id, c)| (*id, c))
            .collect();
        if here.keys().any(|id| !first && !shape.objects.contains_key(id) && x.escaped.contains(id)) {
            return Err("each iteration allocates memory that stays reachable".into());
        }
        let before = shape.objects.len();
        shape.objects.retain(|id, _| here.contains_key(id));
        changed |= shape.objects.len() != before;
        for (id, c) in here {
            let old = shape.objects.get(&id);
            if old.is_none() && !first {
                continue;
            }
            let data = widen_data(&name(format!("object {id}")), old.map(|o| &o.data), &c.data)?;
            let live = match old {
                Some(o) if o.live == c.live => c.live.clone(),
                None if !fresh(&c.live) => c.live.clone(),
                _ => Bool::new_const(name(format!("object {id} live"))),
            };
            let new = Content { data, live };
            if old != Some(&new) {
                shape.objects.insert(id, new);
                changed = true;
            }
        }
        Ok(changed)
    }

    /// Lists the numbers a relation can talk about, and facts that might hold.
    fn columns(&mut self, p: usize) -> Res<()> {
        let mut columns: Vec<Column> = vec![];
        let mut facts = vec![];
        let mut add = |term: &BV, side: usize| {
            if !is_num(term) && term.get_size() <= 64 && !columns.iter().any(|c| c.term == *term) {
                let var = fresh(term);
                columns.push(Column { term: term.clone(), side, var });
            }
        };
        fn scalars(v: &Val, facts: &mut Vec<Bool>, add: &mut dyn FnMut(&BV)) {
            match v {
                Val::Int(b, q) => {
                    if is_var(q) {
                        facts.push(not(q));
                    }
                    match b {
                        Bits::B(b) if is_var(b) => facts.extend([b.clone(), not(b)]),
                        Bits::B(_) => {}
                        Bits::V(v) => add(v),
                    }
                }
                Val::Ptr(q) => {
                    if is_var(&q.poison) {
                        facts.push(not(&q.poison));
                    }
                    if let [t] = q.targets.as_slice() {
                        add(&t.off);
                    }
                }
                Val::Agg(vs) => vs.iter().for_each(|v| scalars(v, facts, add)),
            }
        }
        let pt = &self.points[p];
        for side in [1, 0] {
            let Some(shape) = &pt.shape[side] else { continue };
            for v in shape.env.iter().flatten() {
                scalars(v, &mut facts, &mut |t| add(t, side));
            }
            for c in shape.objects.values() {
                if is_var(&c.live) {
                    facts.push(c.live.clone());
                }
                let Data::Cells(cells) = &c.data else { continue };
                for cell in cells.iter() {
                    match cell {
                        Cell::Part(v, 0, _) if val_varies(v) => scalars(v, &mut facts, &mut |t| add(t, side)),
                        Cell::Byte { poison, undef, .. } => facts.extend([poison, undef].into_iter().filter(|b| is_var(*b)).map(not)),
                        _ => {}
                    }
                }
            }
        }
        for v in self.t.args {
            for side in [1, 0] {
                scalars(v, &mut facts, &mut |t| add(t, side));
            }
        }
        // Objects of one side that mirror an object of the other.
        if let [Some(a), Some(b)] = &pt.shape {
            for c in a.objects.values().filter(|c| data_varies(&c.data)) {
                for d in b.objects.values().filter(|d| data_varies(&d.data)) {
                    match (&c.data, &d.data) {
                        (Data::Bytes { data, init }, Data::Bytes { data: d, init: i }) => {
                            facts.push(Ast::eq(data, d));
                            facts.push(Ast::eq(init, i));
                        }
                        (Data::Cells(c), Data::Cells(d)) if c.len() == d.len() && c.len() <= 256 => {
                            for (c, d) in c.iter().zip(d.iter()) {
                                if let (Cell::Byte { v, undef, .. }, Cell::Byte { v: w, undef: u, .. }) = (c.clone().split(), d.clone().split())
                                    && (fresh(&v) || fresh(&w)) {
                                        facts.push(eq(&v, &w));
                                        facts.push(not(&ite_bool(&undef, &not(&u), &u)));
                                    }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if columns.len() > MAX_COLUMNS {
            return Err("too many variables in the loop".into());
        }
        // How the variables of one side are ordered.
        for (i, c) in columns.iter().enumerate().filter(|(_, c)| c.var && self.ordered) {
            let w = c.term.get_size();
            let zero = BV::from_u64(0, w);
            facts.push(not(&eq(&c.term, &zero)));
            facts.push(sle(&zero, &c.term));
            for (j, d) in columns.iter().enumerate() {
                if w == 64 && i != j && d.var && c.side == d.side && d.term.get_size() == 64 {
                    // A running total of small numbers is bounded by their count.
                    for bits in [8, 16, 32] {
                        // Count times the largest such number, without a multiplier.
                        let most = bv2(&bv2(&d.term, &u64c(bits), |a, b| a.bvshl(b)), &d.term, |a, b| a.bvsub(b));
                        facts.push(ule(&c.term, &most));
                    }
                }
                if i == j || c.var && d.var && (c.side != d.side || j < i) || d.term.get_size() < 16 || w < 16 {
                    continue;
                }
                let (x, y) = (zext(&c.term, 64), zext(&d.term, 64));
                facts.extend([ult(&x, &y), ule(&x, &y), ult(&y, &x), ule(&y, &x), not(&eq(&x, &y))]);
                if d.term.get_size() == w {
                    let (x, y) = (&c.term, &d.term);
                    facts.extend([not(&sle(y, x)), sle(x, y), not(&sle(x, y)), sle(y, x)]);
                }
            }
        }
        let pt = &mut self.points[p];
        pt.columns = columns;
        pt.facts = facts;
        Ok(())
    }

    fn assumptions(&self, from: usize) -> Vec<Bool> {
        let mut out = vec![self.t.pre.clone(), self.segments[&from].apart.clone()];
        out.extend(self.x.iter().flat_map(|x| x.axioms.iter().cloned()));
        if from != self.start() {
            out.push(self.points[from].relation.clone().unwrap_or_else(ff));
        }
        out
    }

    fn ask(&mut self, conds: &[&Bool]) -> Res<Option<Model>> {
        self.questions += 1;
        if self.questions > MAX_QUESTIONS {
            return Err("no relation between the loops was found".into());
        }
        match ask(self.t.deadline, Some("QF_AUFBV"), conds) {
            (SatResult::Unsat, _) => Ok(None),
            (SatResult::Sat, Some(m)) => Ok(Some(m)),
            _ => Err("the solver ran out of time on the loop".into()),
        }
    }

    fn bind(&self, p: usize, frames: [&Frame; 2]) -> Res<Binding> {
        let pt = &self.points[p];
        let mut b = Binding::default();
        for (shape, fr) in pt.shape.iter().zip(frames) {
            let shape = shape.as_ref().ok_or("a loop only one side reaches")?;
            for (v, w) in shape.env.iter().zip(&fr.env) {
                match (v, w) {
                    (Some(v), Some(w)) => b.val(v, w)?,
                    (Some(v), None) => b.unknown_val(v),
                    _ => {}
                }
            }
            for (id, c) in &shape.objects {
                let now = fr.st.objects.get(id).ok_or("an object disappears")?;
                b.data(&c.data, &now.data)?;
                b.add(&c.live, &now.live);
            }
        }
        // Checked separately to be the same on both sides, so either will do.
        let shared = pt.shared.as_ref().ok_or("a loop only one side reaches")?;
        let st = &frames[0].st;
        b.add(&shared.caller, &st.caller);
        b.add(&shared.history, &st.history);
        if let Some(f) = &shared.freed {
            b.add(f, &st.freed.clone().unwrap_or_else(|| flags(false)));
        }
        for (id, o) in self.x[0].objects.iter().enumerate() {
            if let Kind::Global(n) = &o.kind
                && let (Some(d), Some(c)) = (shared.globals.get(n), st.content(id as u32, &self.x[0].objects)) {
                    b.data(d, &c.data)?;
                }
        }
        Ok(b)
    }

    fn find_relations(&mut self) -> Res<()> {
        // Relations between which nothing is left to refute.
        let mut settled = BTreeMap::new();
        let mut again = true;
        while again {
            again = false;
            for from in std::iter::once(self.start()).chain(0..self.points.len()) {
                if from != self.start() && self.points[from].relation.is_none() {
                    continue;
                }
                for p in 0..self.points.len() {
                    let seg = &self.segments[&from];
                    let [Some(a), Some(b)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.cuts[i][p]).cloned()) else { continue };
                    let binding = self.bind(p, [&a, &b])?;
                    let there = and(&a.st.path.cond(), &b.st.path.cond());
                    if self.points[p].relation.is_none() {
                        // Conditions on the inputs alone stay true forever.
                        let mut lasting: Vec<Bool> = a.st.path.conds().iter().chain(b.st.path.conds()).cloned().collect();
                        if from != self.start() {
                            lasting.extend(self.points[from].facts.iter().cloned());
                        }
                        lasting.retain(|c| !fresh(c));
                        self.points[p].facts.extend(lasting);
                    }
                    let claims = |t: &Self| (t.points.get(from).map(|q| q.relation.clone()), t.points[p].relation.clone());
                    if settled.get(&(from, p)) == Some(&claims(self)) {
                        continue;
                    }
                    let mut whole = false;
                    loop {
                        // Refuting coincidences one by one is much easier for the
                        // solver than refuting everything at once.
                        let odd = self.points[p].odd.clone().filter(|_| !whole);
                        let broken = match (&self.points[p].relation, &odd) {
                            (None, _) => tt(),
                            (_, Some(e)) => not(&binding.apply(e)),
                            (Some(r), None) => not(&binding.apply(r)),
                        };
                        let mut conds = self.assumptions(from);
                        conds.extend([there.clone(), broken]);
                        let conds: Vec<&Bool> = conds.iter().collect();
                        match self.ask(&conds)? {
                            Some(m) => self.points[p].learn(&m, &binding),
                            None if odd.is_some() => {
                                whole = true;
                                continue;
                            }
                            None => break,
                        }
                        whole = false;
                        again = true;
                    }
                    settled.insert((from, p), claims(self));
                }
            }
        }
        Ok(())
    }

    /// Checks that from this point both sides always do the same thing next.
    fn in_step(&mut self, from: usize, quick: bool) -> Res<()> {
        let base = self.assumptions(from);
        let seg = &self.segments[&from];
        let [a, b] = &seg.out;
        let mut stuck = or(&a.bound, &b.bound);
        let mut reason = "a loop inside the loop, or in another function, has no pairing".to_string();
        for (c, why) in a.gave_up.iter().chain(&b.gave_up) {
            stuck = or(&stuck, c);
            reason = format!("{why} is not supported");
        }
        let ret = |o: &Outcome| o.ret.as_ref().map_or_else(ff, |r| r.0.clone());
        let mut steps = vec![(ret(a), ret(b)), (a.abort.cond.clone(), b.abort.cond.clone()), (a.diverge.cond.clone(), b.diverge.cond.clone())];
        for (x, y) in self.cuts[0].iter().zip(&self.cuts[1]) {
            let at = |o: &Outcome, cut: &usize| o.arrivals.get(cut).map_or_else(ff, |f| f.st.path.cond());
            steps.push((at(a, x), at(b, y)));
        }
        let undef = [0, 1].map(|i| not(&any(steps.iter().map(|s| if i == 0 { &s.0 } else { &s.1 }))));
        let mut same = and(&undef[0], &undef[1]);
        if self.t.ignore_undefined {
            same = or(&undef[0], &undef[1]);
        }
        for (x, y) in &steps {
            same = or(&same, &and(x, y));
        }
        let out_of_step = and(&not(&same), &not(&stuck));

        // Same kind of step: compare what it carries.
        let mut cmp = Compared::new();
        if !quick {
            if let (Some((c, v, sa)), Some((d, w, sb))) = (&a.ret, &b.ret) {
                let both = and(c, d);
                if let (Some(v), Some(w)) = (v, w) {
                    cmp.values(&mut self.x, &both, &self.t.funcs[0].ret, v, w)?;
                }
                cmp.states(&mut self.x, &both, sa, sb)?;
                cmp.escaped(&mut self.x, &both)?;
                cmp.follow(&mut self.x, sa, sb)?;
            }
            for (x, y) in [(&a.abort, &b.abort), (&a.diverge, &b.diverge)] {
                let c = and(&and(&x.cond, &y.cond), &not(&eq(&x.history, &y.history)));
                cmp.differ = or(&cmp.differ, &c);
            }
            for p in 0..self.points.len() {
                if let [Some(f), Some(g)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.cuts[i][p])) {
                    cmp.states(&mut self.x, &and(&f.st.path.cond(), &g.st.path.cond()), &f.st, &g.st)?;
                }
            }
        }
        let odd = any(cmp.problem.iter().map(|p| &p.0));
        let differ = or(&cmp.differ, &or(&odd, &if self.t.ignore_undefined { ff() } else { cmp.undef.clone() }));
        let differ = and(&differ, &not(&stuck));
        for (bad, why) in [
            (out_of_step, "the loops were not seen to stay in step".to_string()),
            (stuck, reason),
            (differ, "the relation found between the loops is too weak".to_string()),
        ] {
            if quick && why.contains("supported") {
                continue;
            }
            let mut conds: Vec<&Bool> = base.iter().collect();
            conds.push(&bad);
            if self.ask(&conds)?.is_some() {
                return Err(why);
            }
        }
        Ok(())
    }
}

fn sle(a: &BV, b: &BV) -> Bool {
    cmp(a, b, |a, b| a.bvsle(b))
}

impl Point {
    /// Drops everything a newly found arrival contradicts.
    fn learn(&mut self, m: &Model, binding: &Binding) {
        let number = |t: &BV| m.eval(&binding.apply(t), true).and_then(|v| v.simplify().as_u64()).unwrap_or(0);
        let values: Vec<u64> = self.columns.iter().map(|c| number(&c.term)).collect();
        // Narrow signed counters are often widened by one side only.
        let signed = self.columns.iter().zip(&values).filter(|(c, _)| c.var && c.term.get_size() == 32);
        let mut row = values.clone();
        row.extend(signed.map(|(_, v)| *v as u32 as i32 as i64 as u64));
        row.push(1);
        self.seen.push(row);
        let mut low = values;
        low.push(1);
        self.seen_low.push(low);
        // Equality of whole arrays is not always decided by the model; such facts
        // go only when nothing else explains the new arrival.
        let verdict = |f: &Bool| m.eval(&binding.apply(f), true).and_then(|v| v.simplify().as_bool());
        let before = (self.facts.len(), self.relation.clone());
        let mut open = BTreeSet::new();
        let mut kept = vec![];
        for f in std::mem::take(&mut self.facts) {
            match verdict(&f) {
                Some(false) => {}
                v => {
                    if v.is_none() {
                        open.insert(kept.len());
                    }
                    kept.push(f);
                }
            }
        }
        self.facts = kept;

        let mut terms: Vec<BV> = self.columns.iter().map(|c| zext(&c.term, 64)).collect();
        terms.extend(self.columns.iter().filter(|c| c.var && c.term.get_size() == 32).map(|c| sext(&c.term, 64)));
        let vars: Vec<usize> = (0..self.columns.len()).filter(|&i| self.columns[i].var).collect();
        let fixed = (0..self.columns.len()).filter(|&i| !self.columns[i].var);
        let mut order: Vec<usize> = (self.columns.len()..terms.len()).collect();
        order.extend(vars.iter().copied().chain(fixed.clone()));
        order.push(terms.len());
        let mut relation = tt();
        self.odd = None;
        // Real relations have small factors, up to sign; others are coincidences.
        let strange = |e: &[u64], bits: u32| e.iter().any(|&c| (c << (64 - bits)).min((c << (64 - bits)).wrapping_neg()) >> (64 - bits) > 1 << 16);
        for e in equations(Ring { bits: 64 }, &self.seen, &order) {
            let holds = equation(&e, &terms, &order, 64);
            if strange(&e[..terms.len()], 64) {
                self.odd = Some(holds.clone());
            }
            relation = and(&relation, &holds);
        }
        // Again for the low halves only, which survive wrap-around of 32-bit values.
        let wide = |i: &usize| self.columns[*i].term.get_size() >= 32;
        let order: Vec<usize> = vars.iter().copied().chain(fixed).filter(wide).collect();
        if vars.iter().any(|i| self.columns[*i].term.get_size() == 32) {
            let terms: Vec<BV> = order.iter().map(|&i| trunc(&self.columns[i].term, 32)).collect();
            let one = self.columns.len();
            let rows: Vec<Vec<u64>> = self.seen_low.iter().map(|r| order.iter().map(|&i| r[i]).chain([r[one]]).collect()).collect();
            let order: Vec<usize> = (0..=order.len()).collect();
            for e in equations(Ring { bits: 32 }, &rows, &order) {
                let holds = equation(&e, &terms, &order, 32);
                if strange(&e[..terms.len()], 32) {
                    self.odd = Some(holds.clone());
                }
                relation = and(&relation, &holds);
            }
        }
        let equations = relation.clone();
        for f in &self.facts {
            relation = and(&relation, f);
        }
        if before == (self.facts.len(), Some(relation.clone())) {
            let mut i = 0;
            self.facts.retain(|_| {
                i += 1;
                !open.contains(&(i - 1))
            });
            relation = self.facts.iter().fold(equations, |r, f| and(&r, f));
        }
        self.relation = Some(relation);
    }
}

/// `sum(c[i] * terms[i]) + c[last] == 0`, solved for its leading term.
fn equation(c: &[u64], terms: &[BV], order: &[usize], w: u32) -> Bool {
    let lead = order.iter().copied().find(|&i| c[i] == 1).unwrap_or(terms.len());
    let mut sum = BV::from_u64(c[terms.len()].wrapping_neg(), w);
    if lead == terms.len() {
        sum = BV::from_u64(0, w);
    }
    for (i, t) in terms.iter().enumerate().filter(|(i, _)| *i != lead && c[*i] != 0) {
        let k = BV::from_u64(c[i].wrapping_neg(), w);
        sum = add(&sum, &if k.as_u64() == Some(1) { t.clone() } else { bv2(t, &k, |t, k| t.bvmul(k)) });
    }
    if lead == terms.len() { eq(&sum, &BV::from_u64(c[lead], w)) } else { eq(&terms[lead], &sum) }
}
