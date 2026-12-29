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
use crate::equiv::{apart, overlap_note};
use crate::exec::*;
use crate::ir::{Function, Module};
use crate::memory::*;
use crate::solver::ask;
use crate::sym::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::time::{Duration, Instant};
use z3::ast::{Array, Ast, BV, Bool, Dynamic};
use z3::{DeclKind, Model, SatResult, Sort};

mod mirror;
mod rotate;

/// Puts two lanes together.
type Join<'a> = &'a dyn Fn(&BV, &BV) -> BV;

/// How many columns take part in the relation, and how a flag relates to them.
type Explained = (usize, Option<Bool>);

/// Prefix of every variable that stands for a value at a cut.
const VAR: &str = "cut ";
/// Names of values nothing is known about.
const ANY: &str = "cut any";
const MAX_COLUMNS: usize = 60;
/// Pairs of places in the two functions that one proof can relate.
const MAX_POINTS: usize = 8;
/// Most trips of one loop that are matched with a trip of the other.
const MAX_RATIO: u64 = 8;
/// Time for a question as a whole before it is split up.
const TOGETHER: Duration = Duration::from_millis(1500);
const MAX_ROUNDS: usize = 12;
const MAX_QUESTIONS: usize = 400;
/// Least and most runs on concrete inputs to learn from, and trips around loops
/// in each.
const WALKS: usize = 6;
const MAX_WALKS: usize = 40;
const STEPS: usize = 24;
/// Bytes behind each pointer argument that such a run may use.
const WALK_BYTES: u64 = 256;

pub struct Done {
    /// Assumptions made, in words.
    pub notes: BTreeSet<String>,
    pub reused: BTreeSet<String>,
    /// Global variables that either side uses.
    pub globals: BTreeSet<String>,
    /// Neither side touches memory or anything else outside itself.
    pub pure: bool,
}

pub struct Task<'a> {
    pub funcs: [&'a Function; 2],
    pub modules: [&'a Module; 2],
    pub setups: [Setup<'a>; 2],
    pub labels: [&'a str; 2],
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
    if loops.iter().all(Vec::is_empty) {
        return Err("no loop here".into());
    }
    // Compilers put the exit test before or after the body, so where to cut varies.
    let place = |i: usize, style: usize| -> Vec<usize> {
        let at = |h: &usize| {
            let c = cfgs[i].cut_points(*h);
            c[style.min(c.len() - 1)]
        };
        loops[i].iter().map(at).collect()
    };
    if let Some(held) = loops.iter().position(Vec::is_empty) {
        let mut why = None;
        for style in [0, 1, 9] {
            let mut cuts = [vec![], vec![]];
            cuts[1 - held] = place(1 - held, style);
            for ordered in [false, true] {
                let (result, _) = attempt(t, &cfgs, &cuts, Style { ordered, opaque: false, uneven: false, mirror: false, held: Some(held) });
                match result {
                    Ok(done) => return Ok(done),
                    Err(e) => why = why.filter(|w: &Failed| w.0 >= e.0).or(Some(e)),
                }
            }
        }
        return Err(why.unwrap().1);
    }
    let mut why: Option<Failed> = None;
    // Trip for trip first, then with several trips of one side for one of the other.
    // In between, the same trips in opposite order.
    let single = loops.iter().all(|l| l.len() == 1);
    for (uneven, mirror) in [(false, false), (false, true), (true, false)] {
        if mirror {
            if single {
                match backwards(t) {
                    Ok(done) => return Ok(done),
                    Err(e) => why = why.filter(|w| w.0 >= e.0).or(Some(e)),
                }
            }
            continue;
        }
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
                    if uneven && !ordered {
                        continue;
                    }
                    let (result, used) = attempt(t, &cfgs, &cuts, Style { ordered, opaque, uneven, mirror: false, held: None });
                    opaque_used |= used;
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
    }
    Err(why.map_or("no way to cut the loops".into(), |w| w.1))
}

/// Pairs the first side's loop with the second's running backwards.
fn backwards(t: &Task) -> Result<Done, Failed> {
    let early = |e: String| (0, e);
    let turned = t.funcs.map(rotate::test_first);
    let funcs = [0, 1].map(|i| turned[i].as_ref().unwrap_or(t.funcs[i]));
    let cfgs = [Cfg::new(funcs[0]).map_err(early)?, Cfg::new(funcs[1]).map_err(early)?];
    let heads = [0, 1].map(|i| cfgs[i].loop_heads());
    let task = Task {
        funcs,
        modules: t.modules,
        setups: t.setups,
        labels: t.labels,
        args: t.args,
        pre: t.pre.clone(),
        heads: [0, 1].map(|i| heads[i].iter().copied().collect()),
        assumed: t.assumed,
        ignore_undefined: t.ignore_undefined,
        deadline: t.deadline,
    };
    let mut last = early("no way to cut the loops".into());
    for ordered in [false, true] {
        match attempt(&task, &cfgs, &heads, Style { ordered, opaque: false, uneven: false, mirror: true, held: None }).0 {
            Ok(done) => return Ok(done),
            Err(e) => last = e,
        }
        if last.0 < 2 {
            break;
        }
    }
    Err(last)
}

/// Pairs up the places where the loops are cut and tries to relate them. Pairs
/// that turn out to be reached as well are added, starting over each time.
fn attempt(t: &Task, cfgs: &[Cfg; 2], cuts: &[Vec<usize>; 2], style: Style) -> (Result<Done, Failed>, bool) {
    let mut at: Vec<[usize; 2]> = if let Some(held) = style.held {
        // The other side stays at its first block.
        cuts[1 - held].iter().map(|&c| if held == 0 { [0, c] } else { [c, 0] }).collect()
    } else if cuts[0].len() == cuts[1].len() { cuts[0].iter().zip(&cuts[1]).map(|(a, b)| [*a, *b]).collect() } else { vec![] };
    loop {
        let mut attempt = Attempt::new(t, cfgs, cuts, at.clone(), style);
        let result = attempt.run();
        let used = attempt.x.iter().any(|x| x.opaque_used);
        match attempt.missing {
            Some(pair) if result.is_err() && at.len() < MAX_POINTS && Instant::now() < t.deadline => at.push(pair),
            _ => return (result, used),
        }
    }
}

#[derive(Clone, Copy)]
struct Style {
    /// Consider how variables are ordered, not just equations between them.
    ordered: bool,
    /// See `Setup::opaque`.
    opaque: bool,
    /// Several trips around one side's loop may match one of the other's.
    uneven: bool,
    /// The second side's loop runs backwards.
    mirror: bool,
    /// This side has no loop and waits at its start until the other is done.
    held: Option<usize>,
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
    /// The blocks each pair of places consists of.
    at: Vec<[usize; 2]>,
    /// How many trips around each side's loop go together.
    ratio: Vec<[u32; 2]>,
    /// A pair that is reached but was not considered.
    missing: Option<[usize; 2]>,
    x: [Exec<'a>; 2],
    points: Vec<Point>,
    /// By starting point; the function's own start is the last one.
    segments: BTreeMap<usize, Segment>,
    /// Stack slots and allocations each segment made, so a rerun reuses them.
    made: BTreeMap<(usize, usize), Vec<u32>>,
    questions: usize,
    wrote: bool,
    touched: bool,
    /// Promises about overlap that were relied on, in words.
    apart: BTreeSet<String>,
    style: Style,
    mirror: Option<mirror::Mirror>,
    deadline: Instant,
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
        Cell::Either(c, a, b) => fresh(c) || cell_varies(a) || cell_varies(b),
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
            self.0.push((Dynamic::from_ast(var), Dynamic::fresh_const(ANY, &var.get_sort())));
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
                        (Cell::Either(..), _) => {}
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
    fn new(t: &'t Task<'a>, cfgs: &'t [Cfg; 2], cuts: &[Vec<usize>; 2], at: Vec<[usize; 2]>, style: Style) -> Self {
        let mut x = [0, 1].map(|i| Exec::new(t.modules[i], Setup { opaque: style.opaque, ..t.setups[i] }));
        for i in 0..2 {
            x[i].cuts = cuts[i].iter().copied().collect();
        }
        let points = at.iter().map(|_| Point::default()).collect();
        let ratio = vec![[1, 1]; at.len()];
        Attempt { t, cfgs, at, ratio, missing: None, x, points, segments: BTreeMap::new(), made: BTreeMap::new(), questions: 0, wrote: false, touched: false, apart: BTreeSet::new(), style, mirror: None, deadline: t.deadline }
    }

    fn start(&self) -> usize {
        self.points.len()
    }

    fn run(&mut self) -> Result<Done, Failed> {
        let early = |e: String| (1, e);
        self.run_segment(self.start()).map_err(early)?;
        // Cheap test that the loops are entered under the same conditions.
        if let Err(e) = self.in_step(self.start(), true)
            && (!self.style.uneven || self.missing.is_some()) {
                return Err((0, e));
            }
        self.find_shapes().map_err(early)?;
        if self.style.mirror {
            if !self.opposite().map_err(early)? {
                return Err((0, "the loops do not run in opposite directions".into()));
            }
            self.turn_around().map_err(early)?;
            self.points = self.at.iter().map(|_| Point::default()).collect();
            self.run_segment(self.start()).map_err(early)?;
            self.in_step(self.start(), true).map_err(|e| (0, e))?;
            self.find_shapes().map_err(early)?;
        } else if self.style.held.is_none() && !self.style.uneven && self.match_steps().map_err(early)? {
            // Equal trips may still be right, say if one side counts bytes and the
            // other items, but probably are not.
            self.ratio.iter_mut().for_each(|r| *r = [1, 1]);
            if self.style.ordered {
                return Err((0, "the loops take steps of different sizes".into()));
            }
            let left = self.deadline.saturating_duration_since(Instant::now());
            self.deadline = Instant::now() + left / 12;
        }
        if self.style.uneven {
            if !self.match_steps().map_err(early)? {
                return Err((0, "every trip is matched already".into()));
            }
            // What was learnt about the variables came from other stretches of code.
            self.points = self.at.iter().map(|_| Point::default()).collect();
            self.run_segment(self.start()).map_err(early)?;
            self.in_step(self.start(), true).map_err(|e| (0, e))?;
            self.find_shapes().map_err(early)?;
        }
        for p in 0..self.points.len() {
            self.columns(p).map_err(early)?;
        }
        self.explore().map_err(early)?;
        self.find_relations().map_err(|e| (2, e))?;
        if self.style.held.is_some() {
            self.terminates().map_err(|e| (3, e))?;
        }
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
        let mut notes: BTreeSet<String> = self.x.iter().flat_map(|x| x.notes.iter().cloned()).collect();
        notes.append(&mut self.apart);
        if self.wrote && self.writes_differ() {
            notes.insert(WRITABLE.into());
        }
        Ok(Done {
            notes,
            reused: self.x.iter().flat_map(|x| x.reused.iter().cloned()).collect(),
            globals: self.x.iter().flat_map(|x| x.mentioned.iter().cloned()).collect(),
            pure: !self.touched && self.x.iter().all(|x| !x.effects && x.allocations == 0 && !x.nondet_used),
        })
    }

    /// The condition for promises about overlap to be kept, which goes on record.
    fn keep_apart(&mut self, side: usize, out: &Outcome) -> Res<Bool> {
        let (cond, names) = apart(self.t.funcs[side], &out.accesses)?;
        self.apart.extend(names.iter().map(|n| overlap_note(n, self.t.labels[side])));
        Ok(cond)
    }

    /// Whether, as far as is known, one side writes where the other does not.
    fn writes_differ(&self) -> bool {
        let at = BV::new_const("written", 64);
        self.segments.iter().any(|(&from, seg)| {
            let [a, b] = [0, 1].map(|i| writes(&seg.out[i].accesses, &at));
            let mut conds = self.assumptions(from);
            conds.push(or(&and(&a, &not(&b)), &and(&b, &not(&a))));
            let soon = self.deadline.min(Instant::now() + Duration::from_secs(1));
            ask(soon, Some("QF_AUFBV"), &conds.iter().collect::<Vec<_>>()).0 != SatResult::Unsat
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
            if i == 1 && self.mirror.is_some() {
                let out = self.mirrored(from, frame)?;
                self.touched |= !out.accesses.is_empty();
                self.wrote |= out.accesses.iter().any(|a| a.write);
                apart_all = and(&apart_all, &self.keep_apart(i, &out)?);
                outs.push(out);
                continue;
            }
            let block = self.at.get(from).map(|at| at[i]);
            let trips = self.ratio.get(from).map_or(1, |r| r[i]);
            let x = &mut self.x[i];
            let mut go = |run: usize, limits: BTreeMap<usize, u32>| {
                x.limits = limits;
                x.replay = self.made.remove(&(from, run)).unwrap_or_default();
                x.made.clear();
                let out = match &frame {
                    None => x.begin(f, self.t.args.to_vec()),
                    Some(fr) => x.resume(f, block.unwrap(), fr.clone()),
                };
                self.made.insert((from, run), std::mem::take(&mut x.made));
                out
            };
            if self.style.held == Some(i) {
                let mut out = go(i, BTreeMap::new())?;
                let ends = [&out.abort.cond, &out.diverge.cond, &out.bound].into_iter().chain(out.ret.iter().map(|r| &r.0)).chain(out.gave_up.iter().map(|g| &g.0));
                out.doomed = not(&any(ends));
                let waits = match frame {
                    Some(fr) => fr,
                    None => {
                        let mut env = vec![None; f.reg_names.len()];
                        f.params.iter().zip(self.t.args).for_each(|(p, a)| env[p.reg] = Some(a.clone()));
                        Frame { st: State::new(), env }
                    }
                };
                out.arrivals = BTreeMap::from([(0, waits)]);
                // What it does counts once, when it does it.
                self.touched |= !out.accesses.is_empty();
                self.wrote |= out.accesses.iter().any(|a| a.write);
                apart_all = and(&apart_all, &self.keep_apart(i, &out)?);
                outs.push(out);
                continue;
            }
            let mut out = go(i, block.map(|b| (b, trips)).into_iter().collect())?;
            // When the side with longer steps finishes, the other may have a few
            // short ones left.
            let most = self.ratio.iter().map(|r| r[i]).max().unwrap_or(1);
            if most > 1 {
                let late = match block {
                    Some(b) => BTreeMap::from([(b, 2 * trips)]),
                    None => self.at.iter().zip(&self.ratio).map(|(at, r)| (at[i], r[i] + 1)).collect(),
                };
                let to_end = go(i + 2, late)?;
                out.gave_up.extend(to_end.gave_up);
                let ends = [&to_end.abort.cond, &to_end.diverge.cond, &to_end.bound];
                let ends = any(ends.into_iter().chain(to_end.ret.iter().map(|r| &r.0)).chain(out.gave_up.iter().map(|g| &g.0)));
                let goes_on = to_end.arrivals.values().fold(ends, |c, f| or(&c, &f.st.path.cond()));
                out.doomed = not(&goes_on);
                out.bound = or(&out.bound, &to_end.bound);
                (out.ret, out.abort, out.diverge, out.accesses) = (to_end.ret, to_end.abort, to_end.diverge, to_end.accesses);
            }
            self.touched |= !out.accesses.is_empty();
            self.wrote |= out.accesses.iter().any(|a| a.write);
            apart_all = and(&apart_all, &self.keep_apart(i, &out)?);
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
                    let both = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[p][i]).cloned());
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

    /// How much the counters of each side move on a trip.
    fn steps(&self, p: usize) -> Res<[Vec<u64>; 2]> {
        let mut out = [vec![], vec![]];
        let Some(seg) = self.segments.get(&p) else { return Ok(out) };
        let [Some(a), Some(b)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[p][i])) else { return Ok(out) };
        let binding = self.bind(p, [a, b])?;
        for (side, out) in out.iter_mut().enumerate() {
            let mut vars = vec![];
            let shape = self.points[p].shape[side].as_ref();
            shape.iter().flat_map(|s| s.env.iter().flatten()).for_each(|v| numbers(v, &mut vars));
            for v in vars.iter().filter(|v| is_var(*v) && v.get_size() <= 64) {
                let d = sext(&bv2(&binding.apply(v), v, |a, b| a.bvsub(b)), 64).simplify();
                let Some(d) = d.as_u64() else { continue };
                if d != 0 && !out.contains(&d) {
                    out.push(d);
                }
            }
        }
        Ok(out)
    }

    /// Works out how many trips of each side cover the same ground, from how much
    /// their counters move. False if that is one and one everywhere.
    fn match_steps(&mut self) -> Res<bool> {
        for p in 0..self.points.len() {
            let steps = self.steps(p)?.map(|s| s.into_iter().map(|d| d.min(d.wrapping_neg())).collect::<Vec<u64>>());
            let mut votes: BTreeMap<[u32; 2], usize> = BTreeMap::new();
            for &x in &steps[0] {
                for &y in &steps[1] {
                    let g = gcd(x, y);
                    let r = [y / g, x / g];
                    if r != [1, 1] && r.iter().all(|n| *n <= MAX_RATIO) {
                        *votes.entry(r.map(|n| n as u32)).or_default() += 1;
                    }
                }
            }
            let even = steps[0].iter().any(|x| steps[1].contains(x));
            if !self.style.uneven && even {
                continue;
            }
            if let Some((r, _)) = votes.into_iter().max_by_key(|(r, n)| (*n, std::cmp::Reverse(r[0] + r[1]))) {
                self.ratio[p] = r;
            }
        }
        for x in self.x.iter_mut().filter(|_| self.style.uneven) {
            x.setup.unwind = x.setup.unwind.max(2 * MAX_RATIO as u32 + 1);
        }
        Ok(self.ratio.iter().any(|r| *r != [1, 1]))
    }

    fn absorb(&mut self, p: usize, side: usize, fr: &Frame) -> Res<bool> {
        let x = &self.x[side];
        let live = &self.cfgs[side].live_in[self.at[p][side]];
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
        // Formulas for what a loop adds up.
        if self.style.held.is_some() {
            let plain: Vec<(BV, usize, bool)> = columns.iter().filter(|c| c.term.get_size() >= 32).map(|c| (c.term.clone(), c.side, c.var)).collect();
            for (i, (x, side, var)) in plain.iter().enumerate() {
                let w = x.get_size();
                let mut more = vec![choose_two(x)];
                more.extend(plain[..=i].iter().filter(|(y, ..)| y.get_size() == w).map(|(y, ..)| bv2(x, y, |x, y| x.bvmul(y))));
                more.truncate(MAX_COLUMNS.saturating_sub(columns.len()));
                for term in more {
                    let var = *var || fresh(&term);
                    columns.push(Column { term, side: *side, var });
                }
            }
        }
        if columns.len() > MAX_COLUMNS {
            return Err("too many variables in the loop".into());
        }
        // Steps of several trips stop while there is still room for a whole one.
        let mut sizes: Vec<u64> = self.ratio[p].iter().map(|&r| r.into()).filter(|&r| r > 1).collect();
        sizes.dedup();
        for (i, c) in columns.iter().enumerate().filter(|(_, c)| c.var && c.term.get_size() >= 32) {
            let w = c.term.get_size();
            for &k in &sizes {
                let k = BV::from_u64(k, w);
                facts.push(eq(&bv2(&c.term, &k, |a, b| a.bvurem(b)), &BV::from_u64(0, w)));
                facts.push(ule(&k, &c.term));
                for (j, d) in columns.iter().enumerate() {
                    if i != j && d.term.get_size() == w && (!d.var || c.side == d.side) {
                        let room = |x: &BV, y: &BV| and(&ule(x, y), &ule(&k, &bv2(y, x, |a, b| a.bvsub(b))));
                        facts.extend([room(&c.term, &d.term), room(&d.term, &c.term)]);
                    }
                }
            }
        }
        // With the test moved ahead, a flag says how a counter compared.
        for side in [0, 1].into_iter().filter(|_| self.style.mirror) {
            let Some(shape) = &pt.shape[side] else { continue };
            let flags = shape.env.iter().flatten().filter_map(|v| match v {
                Val::Int(Bits::B(b), _) if is_var(b) => Some(b),
                _ => None,
            });
            for flag in flags {
                let mut same = |b: Bool| facts.extend([Ast::eq(flag, &b), Ast::eq(flag, not(&b))]);
                for (i, c) in columns.iter().enumerate().filter(|(_, c)| c.var && c.side == side) {
                    same(eq(&c.term, &BV::from_u64(0, c.term.get_size())));
                    let others = columns.iter().enumerate().filter(|(j, d)| i != *j && d.term.get_size() == c.term.get_size() && (!d.var || d.side == side));
                    for (_, d) in others {
                        same(eq(&c.term, &d.term));
                        same(ult(&c.term, &d.term));
                        same(not(&sle(&d.term, &c.term)));
                    }
                }
            }
        }
        // A vector holds partial results, one per lane, that make up the other
        // side's when put together. Sums are found as equations.
        for side in [0, 1] {
            let (Some(one), Some(other)) = (&pt.shape[side], &pt.shape[1 - side]) else { continue };
            for v in other.env.iter().flatten() {
                let mut lanes = vec![];
                let Val::Agg(_) = v else { continue };
                numbers(v, &mut lanes);
                let same = |x: &BV| x.get_size() == lanes[0].get_size();
                if lanes.len() < 2 || !lanes.iter().all(same) {
                    continue;
                }
                let mut scalars = vec![];
                one.env.iter().flatten().filter(|v| matches!(v, Val::Int(..))).for_each(|v| numbers(v, &mut scalars));
                for x in scalars.iter().filter(|x| is_var(*x) && same(x)) {
                    let pick = |less: fn(&BV, &BV) -> Bool| move |a: &BV, b: &BV| ite(&less(a, b), a, b);
                    let ways: [Join; 7] = [
                        &|a, b| bv2(a, b, |a, b| a.bvxor(b)),
                        &|a, b| bv2(a, b, |a, b| a.bvor(b)),
                        &|a, b| bv2(a, b, |a, b| a.bvand(b)),
                        &pick(ule),
                        &pick(|a, b| ule(b, a)),
                        &pick(sle),
                        &pick(|a, b| sle(b, a)),
                    ];
                    for way in ways {
                        facts.push(eq(x, &lanes[1..].iter().fold(lanes[0].clone(), |a, b| way(&a, b))));
                    }
                }
            }
        }
        // How the variables of one side are ordered.
        for (i, c) in columns.iter().enumerate().filter(|(_, c)| c.var && self.style.ordered) {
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
        match ask(self.deadline, Some("QF_AUFBV"), conds) {
            (SatResult::Unsat, _) => Ok(None),
            (SatResult::Sat, Some(m)) => Ok(Some(m)),
            _ => Err("the solver ran out of time on the loop".into()),
        }
    }

    /// Whether any of the alternatives is possible. Together they share much, but
    /// are sometimes too much for the solver, when one by one they are not.
    fn ask_any(&mut self, base: &[Bool], alternatives: &Bool) -> Res<Option<Model>> {
        let mut parts = vec![];
        choices(alternatives, false, &mut parts);
        let with = |b: &Bool| base.iter().cloned().chain([b.clone()]).collect::<Vec<_>>();
        if parts.len() > 1 {
            let all = with(alternatives);
            let limit = self.deadline.min(Instant::now() + TOGETHER);
            match ask(limit, Some("QF_AUFBV"), &all.iter().collect::<Vec<_>>()) {
                (SatResult::Unsat, _) => return Ok(None),
                (SatResult::Sat, Some(m)) => return Ok(Some(m)),
                _ => {}
            }
        }
        for part in &parts {
            let one = with(part);
            let m = self.ask(&one.iter().collect::<Vec<_>>())?;
            if m.is_some() {
                return Ok(m);
            }
        }
        Ok(None)
    }

    fn bind(&self, p: usize, frames: [&Frame; 2]) -> Res<Binding> {
        // Shared state is checked separately to be the same, so either will do.
        let mut b = self.bind_side(p, 0, frames[0])?;
        self.bind_own(p, 1, frames[1], &mut b)?;
        Ok(b)
    }

    /// What one side's variables and the shared state become.
    fn bind_side(&self, p: usize, side: usize, fr: &Frame) -> Res<Binding> {
        let mut b = Binding::default();
        self.bind_own(p, side, fr, &mut b)?;
        let shared = self.points[p].shared.as_ref().ok_or("a loop only one side reaches")?;
        let st = &fr.st;
        b.add(&shared.caller, &st.caller);
        b.add(&shared.history, &st.history);
        if let Some(f) = &shared.freed {
            b.add(f, &st.freed.clone().unwrap_or_else(|| flags(false)));
        }
        let objects = &self.x[side].objects;
        for (id, o) in objects.iter().enumerate() {
            if let Kind::Global(n) = &o.kind
                && let (Some(d), Some(c)) = (shared.globals.get(n), st.content(id as u32, objects)) {
                    b.data(d, &c.data)?;
                }
        }
        Ok(b)
    }

    fn bind_own(&self, p: usize, side: usize, fr: &Frame, b: &mut Binding) -> Res<()> {
        let shape = self.points[p].shape[side].as_ref().ok_or("a loop only one side reaches")?;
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
        Ok(())
    }

    /// Conditions on the inputs alone stay true forever.
    fn add_lasting(&mut self, from: usize, p: usize, frames: [&Frame; 2]) {
        let mut lasting: Vec<Bool> = frames.iter().flat_map(|f| f.st.path.conds()).cloned().collect();
        if from != self.start() {
            lasting.extend(self.points[from].facts.iter().cloned());
        }
        lasting.retain(|c| !fresh(c));
        self.points[p].facts.extend(lasting);
    }

    /// Follows both sides on concrete inputs and records the states met at the
    /// cuts. Whatever relation is true must hold for these, so they rule out
    /// coincidences without asking the solver about each.
    fn explore(&mut self) -> Res<()> {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut visited = BTreeSet::new();
        for walk in 0..MAX_WALKS {
            // With fewer arrivals than unknowns, nonsense fits as well.
            let plenty = |p: &usize| self.points[*p].seen.len() > 2 * self.points[*p].columns.len();
            if walk >= WALKS && visited.iter().all(plenty) {
                break;
            }
            let (mut inputs, mut wishes) = (tt(), tt());
            fn leaves<'v>(v: &'v Val, out: &mut Vec<&'v Val>) {
                match v {
                    Val::Agg(vs) => vs.iter().for_each(|v| leaves(v, out)),
                    v => out.push(v),
                }
            }
            let mut args = vec![];
            self.t.args.iter().for_each(|v| leaves(v, &mut args));
            for (i, a) in args.into_iter().enumerate() {
                match a {
                    // Small enough for loops to end, large enough to tell apart.
                    Val::Int(b, _) => {
                        let v = b.bv();
                        let n = random() % [6, 9, 17, 40, 60][walk % 5] + u64::from(walk % 2 == 0);
                        inputs = and(&inputs, &eq(&v, &trunc(&u64c(n), v.get_size())));
                    }
                    Val::Ptr(p) => {
                        let at = u64c(0x10_0000 * (i as u64 + 1));
                        inputs = and(&inputs, &eq(&p.targets[0].off, &at));
                        inputs = and(&inputs, &valid_range(&at, WALK_BYTES));
                        let start = State::new();
                        for k in 0..WALK_BYTES {
                            // Small bytes, any bytes, or small 32-bit numbers.
                            let r = random();
                            let b = match walk % 3 {
                                0 => r % 5,
                                1 => r & 0xff,
                                _ if k % 4 == 0 => r % 100,
                                _ => 0,
                            };
                            wishes = and(&wishes, &eq(&start.byte_at(&add(&at, &u64c(k))), &BV::from_u64(b, 8)));
                        }
                    }
                    Val::Agg(_) => {}
                }
            }
            let mut base = self.assumptions(self.start());
            base.push(inputs);
            let mut found = None;
            for extra in [wishes, tt()] {
                let conds: Vec<&Bool> = base.iter().chain([&extra]).collect();
                if let (SatResult::Sat, Some(m)) = ask(self.deadline, Some("QF_AUFBV"), &conds) {
                    found = Some(m);
                    break;
                }
            }
            let Some(m) = found else { continue };
            self.follow(&m, &mut visited)?;
        }
        for p in visited {
            self.points[p].settle(None);
        }
        Ok(())
    }

    fn follow(&mut self, m: &Model, visited: &mut BTreeSet<usize>) -> Res<()> {
        let mut now = Binding::default();
        let mut at = self.start();
        for _ in 0..STEPS {
            let holds = |b: &Bool| m.eval(&now.apply(b), true).and_then(|v| v.simplify().as_bool()) == Some(true);
            // Beyond a broken promise anything goes, and nothing can be learnt.
            if !holds(&self.t.pre) || !holds(&self.segments[&at].apart) || !self.x.iter().flat_map(|x| &x.axioms).all(&holds) {
                return Ok(());
            }
            let mut next = None;
            for p in 0..self.points.len() {
                let seg = &self.segments[&at];
                let [Some(a), Some(b)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[p][i])) else { continue };
                if holds(&a.st.path.cond()) && holds(&b.st.path.cond()) {
                    next = Some((p, a.clone(), b.clone()));
                    break;
                }
            }
            let Some((p, a, b)) = next else { return Ok(()) };
            let binding = self.bind(p, [&a, &b])?;
            if visited.insert(p) {
                self.add_lasting(at, p, [&a, &b]);
            }
            let mut values = vec![];
            for (var, v) in &binding.0 {
                let Some(v) = m.eval(&now.apply(v), true) else { return Ok(()) };
                values.push((var.clone(), v.simplify()));
            }
            now = Binding(values);
            self.points[p].observe(m, &now);
            at = p;
        }
        Ok(())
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
                    let [Some(a), Some(b)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[p][i]).cloned()) else { continue };
                    let binding = self.bind(p, [&a, &b])?;
                    let there = and(&a.st.path.cond(), &b.st.path.cond());
                    if self.points[p].relation.is_none() {
                        self.add_lasting(from, p, [&a, &b]);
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
                        conds.push(there.clone());
                        match self.ask_any(&conds, &broken)? {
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

    /// Nothing the waiting side does shows that the other's loop ends, so look for
    /// a number that keeps getting smaller.
    fn terminates(&mut self) -> Res<()> {
        let side = 1 - self.style.held.unwrap_or(1);
        'points: for from in 0..self.points.len() {
            let ways: Vec<usize> = (0..self.points.len()).filter(|&p| self.segments[&from].out[side].arrivals.contains_key(&self.at[p][side])).collect();
            // Loops within loops would need more than one number.
            if ways.iter().any(|&p| p != from) {
                return Err("nested loops on one side only are not supported".into());
            }
            if ways.is_empty() || self.points[from].relation.is_none() {
                continue;
            }
            let seg = &self.segments[&from];
            let [Some(a), Some(b)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[from][i])) else { continue };
            let binding = self.bind(from, [a, b])?;
            let mut base = self.assumptions(from);
            base.push(and(&a.st.path.cond(), &b.st.path.cond()));
            let columns = &self.points[from].columns;
            let mut measures = vec![];
            for c in columns.iter().filter(|c| is_var(&c.term)) {
                measures.push(c.term.clone());
                let same = columns.iter().filter(|d| !d.var && d.term.get_size() == c.term.get_size());
                measures.extend(same.map(|d| bv2(&d.term, &c.term, |d, c| d.bvsub(c))));
                measures.push(c.term.bvneg());
            }
            for m in measures {
                let grows = not(&ult(&binding.apply(&m), &m));
                let conds: Vec<&Bool> = base.iter().chain([&grows]).collect();
                if self.ask(&conds)?.is_none() {
                    continue 'points;
                }
            }
            return Err("the loop was not seen to end".into());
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
        let at = |o: &Outcome, cut: &usize| o.arrivals.get(cut).map_or_else(ff, |f| f.st.path.cond());
        for [x, y] in &self.at {
            steps.push((at(a, x), at(b, y)));
        }
        let others: Vec<([usize; 2], Bool)> = a
            .arrivals
            .keys()
            .flat_map(|x| b.arrivals.keys().map(|y| [*x, *y]))
            .filter(|pair| !self.at.contains(pair))
            .map(|[x, y]| ([x, y], and(&at(a, &x), &at(b, &y))))
            .collect();
        for (pair, reached) in others {
            let mut conds: Vec<&Bool> = base.iter().collect();
            conds.push(&reached);
            if self.ask(&conds)?.is_some() {
                self.missing = Some(pair);
                return Err("the loops do not pair up".into());
            }
        }
        let seg = &self.segments[&from];
        let [a, b] = &seg.out;
        let undef = [0, 1].map(|i| not(&any(steps.iter().map(|s| if i == 0 { &s.0 } else { &s.1 }))));
        let undef = [or(&undef[0], &a.doomed), or(&undef[1], &b.doomed)];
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
                if let [Some(f), Some(g)] = [0, 1].map(|i| seg.out[i].arrivals.get(&self.at[p][i])) {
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
            if self.ask_any(&base, &bad)?.is_some() {
                return Err(why);
            }
        }
        Ok(())
    }
}

/// Splits a condition, or its opposite, into alternatives.
fn choices(b: &Bool, negated: bool, out: &mut Vec<Bool>) {
    let kind = b.decl().kind();
    match (kind, negated) {
        (DeclKind::Not, _) => choices(&b.children()[0].as_bool().unwrap(), !negated, out),
        (DeclKind::Or, false) | (DeclKind::And, true) => b.children().iter().for_each(|c| choices(&c.as_bool().unwrap(), negated, out)),
        // One condition that applies to several alternatives.
        (DeclKind::And, false) => {
            let children: Vec<Bool> = b.children().iter().map(|c| c.as_bool().unwrap()).collect();
            let mut split = vec![];
            children.iter().map(|c| { let mut o = vec![]; choices(c, false, &mut o); o }).enumerate().for_each(|(i, o)| {
                if o.len() > 1 && split.is_empty() {
                    split = o.iter().map(|alt| children.iter().enumerate().fold(tt(), |all, (j, c)| and(&all, if i == j { alt } else { c }))).collect();
                }
            });
            if split.is_empty() { out.push(b.clone()) } else { out.extend(split) }
        }
        _ => out.push(if negated { not(b) } else { b.clone() }),
    }
}

/// `x * (x - 1) / 2`: the sum of all numbers below `x`.
fn choose_two(x: &BV) -> BV {
    let w = x.get_size();
    let wide = zext(x, 2 * w);
    let twice = bv2(&wide, &bv2(&wide, &BV::from_u64(1, 2 * w), |a, b| a.bvsub(b)), |a, b| a.bvmul(b));
    trunc(&bv2(&twice, &BV::from_u64(1, 2 * w), |a, b| a.bvlshr(b)), w)
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The numbers a value consists of.
fn numbers(v: &Val, out: &mut Vec<BV>) {
    match v {
        Val::Int(Bits::V(v), _) => out.push(v.clone()),
        Val::Int(..) => {}
        Val::Ptr(p) => out.extend(p.targets.iter().map(|t| t.off.clone())),
        Val::Agg(vs) => vs.iter().for_each(|v| numbers(v, out)),
    }
}

fn sle(a: &BV, b: &BV) -> Bool {
    cmp(a, b, |a, b| a.bvsle(b))
}

impl Point {
    /// Drops everything a newly found arrival contradicts.
    fn learn(&mut self, m: &Model, binding: &Binding) {
        let before = (self.facts.len(), self.relation.clone());
        let open = self.observe(m, binding);
        self.settle(Some((before, open)));
    }

    /// Records one arrival, and drops the facts it contradicts. Returns the places
    /// of facts the model does not decide.
    fn observe(&mut self, m: &Model, binding: &Binding) -> BTreeSet<usize> {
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
        open
    }

    /// Works out what holds for every arrival recorded so far. Facts left open by
    /// the last one go if nothing else explains it.
    fn settle(&mut self, last: Option<(Explained, BTreeSet<usize>)>) {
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
        if let Some((before, open)) = last
            && before == (self.facts.len(), Some(relation.clone())) {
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
