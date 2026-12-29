//! Path conditions and byte-level symbolic memory.

use crate::exec::{Exec, Res, feasible};
use crate::ir::Type;
use crate::shared::separate;
use crate::sym::*;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::ast::{Array, Ast, BV, Bool};
use z3::{FuncDecl, Sort};

/// Addresses a caller may legitimately pass: all that Linux gives to programs on
/// 64-bit x86 and Arm unless they ask for more. Stacks are near the upper end.
pub const MIN_ADDR: u64 = 0x10000;
pub const MAX_ADDR: u64 = 1 << 47;
/// Largest object or copy that is tracked byte by byte.
pub const MAX_BYTES: u64 = 1 << 14;
/// Objects outside code may point to before integers stop being turned into
/// pointers.
const MAX_KNOWN: usize = 8;
/// Heap objects up to this size are tracked byte by byte.
pub const MAX_CELLS: u64 = 1 << 12;

/// Conditions that all hold on the current path, oldest first.
#[derive(Clone, Default)]
pub struct Path(Vec<Bool>);

impl Path {
    pub fn push(&mut self, c: &Bool) {
        if !is_true(c) && self.0.last() != Some(c) {
            self.0.push(c.clone());
        }
    }
    pub fn dead(&self) -> bool {
        self.0.last().is_some_and(is_false)
    }
    pub fn conds(&self) -> &[Bool] {
        &self.0
    }
    pub fn cond(&self) -> Bool {
        match self.0.as_slice() {
            [] => tt(),
            [c] => c.clone(),
            cs => Bool::and(cs),
        }
    }
    /// Joins two exclusive paths. Returns the joined path and a condition that is
    /// true exactly when `b` was the one taken, given the joined path holds.
    fn join(a: &Path, b: &Path) -> (Path, Bool) {
        let same = a.0.iter().zip(&b.0).take_while(|(x, y)| x == y).count();
        let (ra, rb) = (Path(a.0[same..].to_vec()), Path(b.0[same..].to_vec()));
        let split = match (ra.0.first(), rb.0.first()) {
            (Some(x), Some(y)) if *x == not(y) => y.clone(),
            _ => rb.cond(),
        };
        let mut out = Path(a.0[..same].to_vec());
        out.push(&or(&ra.cond(), &rb.cond()));
        (out, split)
    }
}

#[derive(Clone, PartialEq)]
pub enum Cell {
    Byte { v: BV, poison: Bool, undef: Bool },
    /// Byte `k` of an `n`-byte integer or pointer.
    Part(Rc<Val>, u8, u8),
    /// One thing if the condition holds and another if not, such as a pointer on
    /// one path and a number on the other.
    Either(Bool, Rc<Cell>, Rc<Cell>),
}

impl Cell {
    pub fn undef() -> Cell {
        Cell::Byte { v: BV::from_u64(0, 8), poison: ff(), undef: tt() }
    }
    fn is_undef(&self) -> bool {
        matches!(self, Cell::Byte { undef, .. } if is_true(undef))
    }
    pub fn split(self) -> Cell {
        match self {
            Cell::Part(v, k, n) => match &*v {
                Val::Int(b, p) => {
                    let wide = zext(&b.bv(), u32::from(n) * 8);
                    let lo = u32::from(k) * 8;
                    Cell::Byte { v: bv1(&wide, |w| w.extract(lo + 7, lo)), poison: p.clone(), undef: ff() }
                }
                _ => Cell::Part(v, k, n),
            },
            c => c,
        }
    }
    fn ite(c: &Bool, a: &Cell, b: &Cell) -> Cell {
        if a == b || is_true(c) {
            return a.clone();
        }
        if is_false(c) {
            return b.clone();
        }
        let either = || Cell::Either(c.clone(), Rc::new(a.clone()), Rc::new(b.clone()));
        if let (Cell::Part(x, i, n), Cell::Part(y, j, m)) = (a, b) {
            let same_width = match (&**x, &**y) {
                (Val::Int(p, _), Val::Int(q, _)) => p.width() == q.width(),
                (Val::Ptr(_), Val::Ptr(_)) => true,
                _ => false,
            };
            if i == j && n == m && same_width {
                return match Val::ite(c, x, y) {
                    Ok(v) => Cell::Part(Rc::new(v), *i, *n),
                    Err(_) => either(),
                };
            }
        }
        // A pointer that is uninitialised on one side cannot be split into bytes, so
        // it is kept whole and poisoned there. Integers must not be: a word read
        // over a partly uninitialised struct is still defined.
        let pointer = |v: &Val| matches!(v, Val::Ptr(_));
        match (a, b) {
            (Cell::Part(v, i, n), u) if pointer(v) && u.is_undef() => {
                return Cell::Part(Rc::new(v.add_poison(&not(c))), *i, *n);
            }
            (u, Cell::Part(v, i, n)) if pointer(v) && u.is_undef() => {
                return Cell::Part(Rc::new(v.add_poison(c)), *i, *n);
            }
            _ => {}
        }
        match (a.clone().split(), b.clone().split()) {
            (Cell::Byte { v, poison, undef }, Cell::Byte { v: v2, poison: p2, undef: u2 }) => Cell::Byte {
                v: ite(c, &v, &v2),
                poison: ite_bool(c, &poison, &p2),
                undef: ite_bool(c, &undef, &u2),
            },
            _ => either(),
        }
    }
}

/// What an object holds.
#[derive(Clone, PartialEq)]
pub enum Data {
    Cells(Rc<Vec<Cell>>),
    /// Used when the size is not a small constant. Bytes without `init` were never
    /// written.
    Bytes { data: Array, init: Array },
}

impl Data {
    pub fn blank(size: Option<u64>, zeroed: bool) -> Data {
        match size {
            Some(n) => {
                let cell = if zeroed { Cell::Byte { v: BV::from_u64(0, 8), poison: ff(), undef: ff() } } else { Cell::undef() };
                Data::Cells(Rc::new(vec![cell; n as usize]))
            }
            None => Data::Bytes { data: Array::const_array(&Sort::bitvector(64), &BV::from_u64(0, 8)), init: flags(zeroed) },
        }
    }
    pub fn ite(c: &Bool, a: &Data, b: &Data) -> Data {
        match (a, b) {
            (Data::Cells(x), Data::Cells(y)) if Rc::ptr_eq(x, y) => a.clone(),
            (Data::Cells(x), Data::Cells(y)) => Data::Cells(Rc::new(x.iter().zip(y.iter()).map(|(x, y)| Cell::ite(c, x, y)).collect())),
            (Data::Bytes { data, init }, Data::Bytes { data: d2, init: i2 }) => Data::Bytes { data: ite(c, data, d2), init: ite(c, init, i2) },
            _ => a.clone(),
        }
    }
}

#[derive(Clone, PartialEq)]
pub struct Content {
    pub data: Data,
    /// False once the object has been freed.
    pub live: Bool,
}

#[derive(Clone)]
pub struct State {
    pub path: Path,
    /// Memory reachable by the caller, by absolute address.
    pub caller: Array,
    /// Which caller bytes hold poison; absent while none do.
    pub caller_poison: Option<Array>,
    /// Heap blocks of the caller that were freed; absent while none were.
    pub freed: Option<Array>,
    /// Everything done to the outside world so far.
    pub history: BV,
    /// Identifies the exception being handled.
    pub caught: BV,
    pub objects: BTreeMap<u32, Content>,
}

/// Identifies the heap block a caller address belongs to.
pub fn block_of(addr: &BV) -> BV {
    uf_bv("heap block", &[addr], 64)
}

pub fn join_flags(c: &Bool, a: &Option<Array>, b: &Option<Array>) -> Option<Array> {
    match (a, b) {
        (None, None) => None,
        (x, y) => Some(ite(c, &x.clone().unwrap_or_else(|| flags(false)), &y.clone().unwrap_or_else(|| flags(false)))),
    }
}

impl State {
    pub fn new() -> State {
        State {
            path: Path::default(),
            caller: Array::new_const("memory", &Sort::bitvector(64), &Sort::bitvector(8)),
            caller_poison: None,
            freed: None,
            history: BV::new_const("history", 64),
            caught: u64c(0),
            objects: BTreeMap::new(),
        }
    }

    pub fn poison_at(&self, addr: &BV) -> Bool {
        self.caller_poison.as_ref().map_or_else(ff, |a| flag_of(a, addr))
    }

    pub fn freed_at(&self, addr: &BV) -> Bool {
        self.freed.as_ref().map_or_else(ff, |f| flag_of(f, &block_of(addr)))
    }

    pub fn byte_at(&self, addr: &BV) -> BV {
        byte_of(&self.caller, addr)
    }

    /// An object's contents now; `None` before it exists.
    pub fn content(&self, id: u32, objects: &[Object]) -> Option<Content> {
        self.objects.get(&id).or(objects[id as usize].initial.as_ref()).cloned()
    }

    /// Joins two exclusive states; the returned condition selects `b`'s values.
    pub fn join(a: &State, b: &State, known: &[Object]) -> (State, Bool) {
        let (path, c) = Path::join(&a.path, &b.path);
        let mut objects = BTreeMap::new();
        for id in a.objects.keys().chain(b.objects.keys()) {
            if objects.contains_key(id) {
                continue;
            }
            let joined = match (a.content(*id, known), b.content(*id, known)) {
                (Some(x), Some(y)) => Content { data: Data::ite(&c, &y.data, &x.data), live: ite_bool(&c, &y.live, &x.live) },
                (Some(x), None) => Content { live: and(&not(&c), &x.live), ..x },
                (None, Some(y)) => Content { live: and(&c, &y.live), ..y },
                (None, None) => continue,
            };
            objects.insert(*id, joined);
        }
        let st = State {
            path,
            caller: ite(&c, &b.caller, &a.caller),
            caller_poison: join_flags(&c, &b.caller_poison, &a.caller_poison),
            freed: join_flags(&c, &b.freed, &a.freed),
            history: ite(&c, &b.history, &a.history),
            caught: ite(&c, &b.caught, &a.caught),
            objects,
        };
        (st, c)
    }
}

impl Default for State {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Stack,
    Constant,
    /// A variable that outlives the call, by its plain name.
    Global(String),
    /// The n-th allocation.
    Heap(u32),
    /// Code: has an address, but nothing can be read or written there.
    Function(String),
}

pub struct Object {
    pub kind: Kind,
    pub size: BV,
    pub align: u64,
    pub addr: Option<BV>,
    /// Others of its kind may have the same address: it no longer exists, or may
    /// have been merged with an equal one.
    pub reused: bool,
    /// The address was turned into a number, so numbers may point here.
    pub known: bool,
    /// Contents before anything is written, for objects that exist from the start.
    pub initial: Option<Content>,
}

/// One touch of caller-visible memory.
pub struct Access {
    pub cond: Bool,
    pub param: Option<usize>,
    pub addr: BV,
    pub size: u64,
    /// The size, if it is not a constant.
    pub long: Option<BV>,
    pub write: bool,
}

impl Access {
    pub fn len(&self) -> BV {
        self.long.clone().unwrap_or_else(|| u64c(self.size))
    }
}

/// Whether the byte at `at` is written.
pub fn writes(accesses: &[Access], at: &BV) -> Bool {
    let one = |a: &Access| and(&a.cond, &ult(&bv2(at, &a.addr, |x, y| x.bvsub(y)), &a.len()));
    let all: Vec<Bool> = accesses.iter().filter(|a| a.write).map(one).collect();
    any(&all)
}

/// Said when one side writes where the other does not, but changes nothing by it.
pub const WRITABLE: &str = "memory that only one side writes, with what it already held, may also be written";

pub fn valid_byte() -> FuncDecl {
    FuncDecl::new("valid", &[&Sort::bitvector(64)], &Sort::bool())
}

/// All `n` bytes at `addr` belong to memory the caller handed over.
pub fn valid_range(addr: &BV, n: u64) -> Bool {
    let valid = valid_byte();
    let mut ok = and(&ule(&u64c(MIN_ADDR), addr), &ule(addr, &u64c(MAX_ADDR - n)));
    for k in 0..n {
        ok = and(&ok, &valid.apply(&[&add(addr, &u64c(k))]).as_bool().unwrap());
    }
    ok
}

pub fn aligned(addr: &BV, align: u64) -> Bool {
    if align <= 1 {
        return tt();
    }
    let bits = align.trailing_zeros();
    eq(&bv1(addr, |a| a.extract(bits - 1, 0)), &BV::from_u64(0, bits))
}

/// Whether `n` bytes at `off` lie inside an object.
pub fn within(off: &BV, n: &BV, size: &BV) -> Bool {
    let room = bv2(size, n, |a, b| a.bvsub(b));
    and(&ule(n, size), &ule(off, &room))
}

impl Exec<'_> {
    pub fn new_object(&mut self, kind: Kind, size: BV, align: u64, initial: Option<Content>) -> u32 {
        let local = matches!(kind, Kind::Stack | Kind::Heap(_));
        let again = self.replay.get(self.made.len()).copied().filter(|&id| {
            let o = &self.objects[id as usize];
            local && std::mem::discriminant(&o.kind) == std::mem::discriminant(&kind) && o.size == size && o.align == align
        });
        let id = again.unwrap_or(self.objects.len() as u32);
        if again.is_none() {
            self.objects.push(Object { kind, size, align, addr: None, reused: false, known: false, initial });
        }
        if local {
            self.made.push(id);
        }
        id
    }

    /// The numeric address of an object, invented the first time it matters. Both
    /// sides give their n-th allocation, and globals of the same name, one address.
    pub fn object_addr(&mut self, id: u32) -> BV {
        if let Some(a) = &self.objects[id as usize].addr {
            return a.clone();
        }
        let shared = self.shared.iter().position(|s| s.id == id);
        let name = match &self.objects[id as usize].kind {
            Kind::Global(n) => Some(format!("global {n}")),
            Kind::Heap(n) => Some(format!("allocation {n}")),
            Kind::Function(n) => self.common_name(n).map(|n| format!("function {n}")),
            Kind::Constant => self.fixed_text(id).map(|t| format!("constant {t}")),
            Kind::Stack => None,
        };
        let a = match (name, shared) {
            (Some(mut n), _) => {
                let named = |n: &str| BV::new_const(format!("address of {n}"), 64);
                while self.objects.iter().any(|o| o.addr == Some(named(&n))) {
                    n += " again";
                }
                self.nondet_used |= !n.starts_with("global");
                BV::new_const(format!("address of {n}"), 64)
            }
            (None, Some(k)) => {
                self.nondet_used = true;
                BV::new_const(format!("address of shared object {k}"), 64)
            }
            _ => self.nondet(64),
        };
        for (other, o) in self.objects.iter().enumerate() {
            if let Some(b) = o.addr.as_ref().filter(|_| !self.may_coincide(id, other as u32)) {
                self.axioms.push(separate((&a, &self.room(id)), (b, &self.room(other as u32))));
            }
        }
        let o = &mut self.objects[id as usize];
        o.addr = Some(a.clone());
        self.axioms.push(aligned(&a, o.align));
        self.axioms.push(and(&ule(&u64c(MIN_ADDR), &a), &ule(&a, &u64c(1 << 62))));
        a
    }

    /// How many addresses an object takes up. Code and empty allocations have an
    /// address of their own too.
    pub fn room(&self, id: u32) -> BV {
        let o = &self.objects[id as usize];
        match o.kind {
            Kind::Function(_) => u64c(1),
            Kind::Heap(_) => ite(&eq(&o.size, &u64c(0)), &u64c(1), &o.size),
            _ => o.size.clone(),
        }
    }

    /// Whether two objects may be found at the same place.
    pub fn may_coincide(&self, x: u32, y: u32) -> bool {
        let [a, b] = [x, y].map(|i| &self.objects[i as usize]);
        match (&a.kind, &b.kind) {
            (Kind::Stack, Kind::Stack) | (Kind::Heap(_), Kind::Heap(_)) => a.reused || b.reused,
            (Kind::Function(_), Kind::Function(_)) => a.reused && b.reused,
            // Linkers also let a text be the end of a longer one.
            (Kind::Constant, Kind::Constant) if a.reused && b.reused => match (self.fixed_text(x), self.fixed_text(y)) {
                (Some(s), Some(t)) => s.ends_with(&t) || t.ends_with(&s),
                _ => true,
            },
            _ => false,
        }
    }

    /// The bytes of a constant without pointers, which identify it on both sides.
    fn fixed_text(&self, id: u32) -> Option<String> {
        let Some(Content { data: Data::Cells(cells), .. }) = &self.objects[id as usize].initial else { return None };
        let byte = |c: &Cell| match c.clone().split() {
            Cell::Byte { v, undef, .. } if is_false(&undef) => v.simplify().as_u64().map(|b| format!("{b:02x}")),
            _ => None,
        };
        cells.iter().map(byte).collect()
    }

    /// Numbers may refer to these objects from now on.
    pub fn reveal(&mut self, p: &Ptr) {
        for t in &p.targets {
            if let Base::Object(id) = t.base {
                self.objects[id as usize].known = true;
            }
        }
    }

    /// What a number points to: an object whose address got out, or else memory of
    /// the caller.
    pub fn int_to_ptr(&mut self, a: &BV) -> Res<Ptr> {
        let mut out = Ptr::new(Base::Caller(None), a.clone());
        if is_num(a) {
            return Ok(out);
        }
        let known: Vec<u32> = (0..self.objects.len() as u32).filter(|&i| self.objects[i as usize].known).collect();
        let addrs: Vec<BV> = known.iter().map(|&i| self.object_addr(i)).collect();
        for (k, &id) in known.iter().enumerate() {
            let off = bv2(a, &addrs[k], |a, b| a.bvsub(b)).simplify();
            if contains(a, &addrs[k]) && !addrs.iter().any(|b| contains(&off, b)) {
                return Ok(Ptr::new(Base::Object(id), off));
            }
        }
        if known.len() > MAX_KNOWN {
            return Err("integer turned back into a pointer".into());
        }
        // The end of one object may be the start of the next, which then counts.
        for end in [true, false] {
            for (&id, addr) in known.iter().zip(&addrs) {
                let off = bv2(a, addr, |a, b| a.bvsub(b));
                let size = &self.objects[id as usize].size;
                let here = if end { eq(&off, size) } else { ult(&off, size) };
                out = Ptr::ite(&here, &Ptr::new(Base::Object(id), off), &out);
            }
        }
        Ok(out)
    }

    pub fn ptr_to_int(&mut self, p: &Ptr) -> BV {
        let mut out: Option<BV> = None;
        for t in &p.targets {
            let v = match t.base {
                Base::Caller(_) => t.off.clone(),
                Base::Object(id) => add(&self.object_addr(id), &t.off),
            };
            out = Some(match out {
                None => v,
                Some(o) => ite(&t.cond, &v, &o),
            });
        }
        out.unwrap_or_else(|| u64c(0))
    }

    pub fn is_symbolic(&self, p: &Ptr) -> bool {
        p.targets.iter().any(|t| matches!(t.base, Base::Object(id) if self.objects[id as usize].size.as_u64().is_none_or(|n| n > MAX_CELLS)))
    }

    /// Restricts the path to states where this access is defined, and logs it.
    pub fn check(&mut self, st: &mut State, p: &Ptr, n: u64, align: u64, write: bool, guard: &Bool) -> Res<()> {
        let mut ok = not(&p.poison);
        for t in &p.targets {
            let fine = match t.base {
                Base::Caller(_) => {
                    let owned = and(&aligned(&t.off, align), &valid_range(&t.off, n));
                    and(&owned, &not(&st.freed_at(&t.off)))
                }
                Base::Object(id) => {
                    let o = &self.objects[id as usize];
                    let live = st.content(id, &self.objects).map_or_else(ff, |c| c.live);
                    if is_false(&live) || write && o.kind == Kind::Constant {
                        ff()
                    } else {
                        and(&live, &and(&aligned(&t.off, align.min(o.align)), &within(&t.off, &u64c(n), &o.size)))
                    }
                }
            };
            ok = and(&ok, &implies(&t.cond, &fine));
        }
        st.path.push(&implies(guard, &ok));
        let path = st.path.cond();
        for t in &p.targets {
            if let Base::Caller(param) = t.base {
                let cond = and(&path, &and(guard, &t.cond));
                self.accesses.push(Access { cond, param, addr: t.off.clone(), size: n, long: None, write });
            }
        }
        Ok(())
    }

    /// Start positions a symbolic offset can take inside an object of `size` bytes.
    fn positions(&self, id: u32, size: u64, off: &BV, n: u64, align: u64) -> Vec<u64> {
        if size < n {
            return vec![];
        }
        match off.as_u64() {
            Some(k) if k <= size - n => vec![k],
            Some(_) => vec![],
            None => (0..=size - n).step_by(align.clamp(1, self.objects[id as usize].align) as usize).collect(),
        }
    }

    pub fn read_cells(&mut self, st: &mut State, p: &Ptr, n: u64, align: u64, guard: &Bool) -> Res<Vec<Cell>> {
        if n > MAX_BYTES {
            return Err(format!("access of {n} bytes"));
        }
        self.check(st, p, n, align, false, guard)?;
        let mut out: Option<Vec<Cell>> = None;
        for t in &p.targets {
            let cells: Vec<Cell> = match t.base {
                Base::Caller(_) => (0..n)
                    .map(|k| {
                        let a = add(&t.off, &u64c(k));
                        Cell::Byte { v: st.byte_at(&a), poison: st.poison_at(&a), undef: ff() }
                    })
                    .collect(),
                Base::Object(id) => match st.content(id, &self.objects).map(|c| c.data) {
                    None => continue,
                    Some(Data::Bytes { data, init }) => (0..n)
                        .map(|k| {
                            let a = add(&t.off, &u64c(k));
                            Cell::Byte { v: byte_of(&data, &a), poison: ff(), undef: not(&flag_of(&init, &a)) }
                        })
                        .collect(),
                    Some(Data::Cells(all)) => {
                        let mut acc: Option<Vec<Cell>> = None;
                        for s in self.positions(id, all.len() as u64, &t.off, n, align) {
                            let here = &all[s as usize..(s + n) as usize];
                            acc = Some(match acc {
                                None => here.to_vec(),
                                Some(acc) => {
                                    let c = eq(&t.off, &u64c(s));
                                    here.iter().zip(&acc).map(|(x, y)| Cell::ite(&c, x, y)).collect()
                                }
                            });
                        }
                        match acc {
                            Some(a) => a,
                            None => continue,
                        }
                    }
                },
            };
            out = Some(match out {
                None => cells,
                Some(o) => cells.iter().zip(&o).map(|(x, y)| Cell::ite(&t.cond, x, y)).collect(),
            });
        }
        let mut out = out.unwrap_or_else(|| vec![Cell::undef(); n as usize]);
        // Often the path taken already says which alternative this is.
        while let Some(c) = out.iter().find_map(|x| if let Cell::Either(c, ..) = x { Some(c.clone()) } else { None }) {
            let path = and(&st.path.cond(), guard);
            let known = if !feasible(&and(&path, &not(&c))) {
                true
            } else if !feasible(&and(&path, &c)) {
                false
            } else {
                break;
            };
            for x in &mut out {
                if let Cell::Either(d, a, b) = x
                    && *d == c {
                        *x = if known { (**a).clone() } else { (**b).clone() };
                    }
            }
        }
        Ok(out)
    }

    pub fn write_cells(&mut self, st: &mut State, p: &Ptr, cells: &[Cell], align: u64, guard: &Bool) -> Res<()> {
        self.check(st, p, cells.len() as u64, align, true, guard)?;
        self.put_cells(st, p, cells, align, guard)
    }

    /// Writes without asking whether that is allowed.
    pub fn put_cells(&mut self, st: &mut State, p: &Ptr, cells: &[Cell], align: u64, guard: &Bool) -> Res<()> {
        let n = cells.len() as u64;
        for t in &p.targets {
            let cond = and(guard, &t.cond);
            match t.base {
                Base::Caller(_) => {
                    for (k, cell) in cells.iter().enumerate() {
                        let a = add(&t.off, &u64c(k as u64));
                        let (v, poison) = self.plain_byte(cell)?;
                        if !is_false(&poison) || st.caller_poison.is_some() {
                            let old = st.caller_poison.clone().unwrap_or_else(|| flags(false));
                            st.caller_poison = Some(old.store(&a, &ite_bool(&cond, &poison, &st.poison_at(&a))));
                        }
                        let v = if is_true(&cond) { v } else { ite(&cond, &v, &st.byte_at(&a)) };
                        st.caller = st.caller.store(&a, &v);
                    }
                }
                Base::Object(id) => {
                    self.changes(id)?;
                    let Some(mut content) = st.content(id, &self.objects) else { continue };
                    match &mut content.data {
                        Data::Cells(obj) => {
                            let positions = self.positions(id, obj.len() as u64, &t.off, n, align);
                            let obj = Rc::make_mut(obj);
                            for s in positions {
                                let c = and(&cond, &eq(&t.off, &u64c(s)));
                                for (k, cell) in cells.iter().enumerate() {
                                    let slot = &mut obj[s as usize + k];
                                    *slot = Cell::ite(&c, cell, slot);
                                }
                            }
                        }
                        Data::Bytes { data, init } => {
                            for (k, cell) in cells.iter().enumerate() {
                                let a = add(&t.off, &u64c(k as u64));
                                let (v, bad) = match cell.clone().split() {
                                    Cell::Byte { v, poison, undef } => (v, or(&poison, &undef)),
                                    c => self.plain_byte(&c)?,
                                };
                                let (v, good) = if is_true(&cond) { (v, not(&bad)) } else { (ite(&cond, &v, &byte_of(data, &a)), ite_bool(&cond, &not(&bad), &flag_of(init, &a))) };
                                *data = data.store(&a, &v);
                                *init = init.store(&a, &good);
                            }
                        }
                    }
                    st.objects.insert(id, content);
                }
            }
        }
        Ok(())
    }

    /// A cell as a concrete-valued byte: undefined bits become arbitrary ones.
    pub fn plain_byte(&mut self, c: &Cell) -> Res<(BV, Bool)> {
        match c.clone().split() {
            Cell::Byte { v, poison, undef } => {
                let v = if is_false(&undef) { v } else { ite(&undef, &self.nondet(8), &v) };
                Ok((v, poison))
            }
            Cell::Part(v, k, _) => {
                let Val::Ptr(p) = &*v else { return Err("mixed data in memory".into()) };
                for t in &p.targets {
                    let Base::Object(id) = t.base else { continue };
                    match &self.objects[id as usize].kind {
                        Kind::Stack | Kind::Constant if self.shared.iter().any(|s| s.id == id) => {}
                        Kind::Constant if self.fixed_text(id).is_some() => {}
                        Kind::Stack | Kind::Constant => return Err("address of local data escaping to the caller".into()),
                        Kind::Function(n) if self.common_name(n).is_none() => return Err(format!("storing the address of {n}")),
                        Kind::Function(_) => {}
                        Kind::Heap(_) => {
                            self.escaped.insert(id);
                        }
                        Kind::Global(_) => {}
                    }
                }
                self.reveal(p);
                let a = self.ptr_to_int(p);
                let lo = u32::from(k) * 8;
                Ok((bv1(&a, |a| a.extract(lo + 7, lo)), p.poison.clone()))
            }
            Cell::Either(c, a, b) => {
                let ((v, p), (w, q)) = (self.plain_byte(&a)?, self.plain_byte(&b)?);
                Ok((ite(&c, &v, &w), ite_bool(&c, &p, &q)))
            }
        }
    }

    pub fn encode(&mut self, ty: &Type, v: &Val) -> Res<Vec<Cell>> {
        let size = self.m.store_size(ty)?;
        if size > MAX_BYTES {
            return Err(format!("value of {size} bytes"));
        }
        Ok(match (self.m.resolve(ty).clone(), v) {
            (Type::Int(_) | Type::Float(_), Val::Int(..)) | (Type::Ptr, Val::Ptr(_)) => {
                if size > 255 {
                    return Err(format!("integer of {size} bytes"));
                }
                let v = Rc::new(v.clone());
                (0..size).map(|k| Cell::Part(v.clone(), k as u8, size as u8)).collect()
            }
            (Type::Vector(t, _), Val::Agg(vs)) => {
                if self.m.bits(&t)? % 8 != 0 {
                    let mut bits = vec![];
                    let mut bad = ff();
                    for v in vs {
                        let Val::Int(b, p) = v else { return Err("storing this vector".into()) };
                        bits.push(b.bv());
                        bad = or(&bad, p);
                    }
                    let all = bits.into_iter().reduce(|low, high| bv2(&high, &low, |h, l| h.concat(l))).ok_or("empty vector")?;
                    let w = size as u32 * 8;
                    return self.encode(&Type::Int(w), &Val::int(zext(&all, w)).add_poison(&bad));
                }
                let mut out = vec![];
                for v in vs {
                    out.extend(self.encode(&t, v)?);
                }
                out
            }
            (Type::Array(t, _), Val::Agg(vs)) => {
                let stride = self.m.size_of(&t)? as usize;
                let mut out = vec![];
                for v in vs {
                    let mut c = self.encode(&t, v)?;
                    c.resize(stride, Cell::undef());
                    out.extend(c);
                }
                out
            }
            (t @ Type::Struct { .. }, Val::Agg(vs)) => {
                let Type::Struct { fields, .. } = &t else { unreachable!() };
                let mut out = vec![Cell::undef(); size as usize];
                for (i, (f, v)) in fields.iter().zip(vs).enumerate() {
                    let at = self.m.field_offset(&t, i)? as usize;
                    for (k, c) in self.encode(f, v)?.into_iter().enumerate() {
                        out[at + k] = c;
                    }
                }
                out
            }
            (t, _) => return Err(format!("storing type {t}")),
        })
    }

    pub fn decode(&mut self, ty: &Type, cells: &[Cell], noundef: bool) -> Res<Val> {
        if let Some(c) = cells.iter().find_map(|x| if let Cell::Either(c, ..) = x { Some(c.clone()) } else { None }) {
            let pick = |first: bool| -> Vec<Cell> {
                let one = |x: &Cell| match x {
                    Cell::Either(d, a, b) if *d == c => if first { (**a).clone() } else { (**b).clone() },
                    x => x.clone(),
                };
                cells.iter().map(one).collect()
            };
            let (a, b) = (self.decode(ty, &pick(true), noundef)?, self.decode(ty, &pick(false), noundef)?);
            return Val::ite(&c, &a, &b);
        }
        match self.m.resolve(ty).clone() {
            Type::Vector(t, n) => {
                let w = self.m.bits(&t)?;
                if w % 8 != 0 {
                    let Val::Int(b, p) = self.decode(&Type::Int(cells.len() as u32 * 8), cells, noundef)? else { return Err("loading this vector".into()) };
                    let b = b.bv();
                    let one = |k: u64| Val::int(bv1(&b, |b| b.extract(((k + 1) * w - 1) as u32, (k * w) as u32))).add_poison(&p);
                    return Ok(Val::Agg((0..n).map(one).collect()));
                }
                cells.chunks((w / 8) as usize).map(|c| self.decode(&t, c, noundef)).collect::<Res<Vec<_>>>().map(Val::Agg)
            }
            Type::Array(t, n) => {
                let stride = self.m.size_of(&t)? as usize;
                let size = self.m.store_size(&t)? as usize;
                (0..n as usize)
                    .map(|i| self.decode(&t, &cells[i * stride..i * stride + size], noundef))
                    .collect::<Res<Vec<_>>>()
                    .map(Val::Agg)
            }
            t @ Type::Struct { .. } => {
                let Type::Struct { fields, .. } = &t else { unreachable!() };
                let mut out = vec![];
                for (i, f) in fields.iter().enumerate() {
                    let at = self.m.field_offset(&t, i)? as usize;
                    let size = self.m.store_size(f)? as usize;
                    out.push(self.decode(f, &cells[at..at + size], noundef)?);
                }
                Ok(Val::Agg(out))
            }
            t @ (Type::Int(_) | Type::Float(_) | Type::Ptr) => {
                // A value read back exactly as it was written.
                if let Some(Cell::Part(v, 0, n)) = cells.first() {
                    let whole = usize::from(*n) == cells.len()
                        && cells.iter().enumerate().all(|(i, c)| matches!(c, Cell::Part(w, k, _) if usize::from(*k) == i && (Rc::ptr_eq(v, w) || v == w)));
                    match (&t, &**v) {
                        (Type::Int(w) | Type::Float(w), Val::Int(b, _)) if whole && b.width() == *w => return Ok((**v).clone()),
                        (Type::Ptr, Val::Ptr(_)) if whole => return Ok((**v).clone()),
                        (Type::Int(64), Val::Ptr(p)) if whole => {
                            self.reveal(p);
                            let a = self.ptr_to_int(p);
                            return Ok(Val::int(a).add_poison(&p.poison));
                        }
                        _ => {}
                    }
                }
                let mut bits: Option<BV> = None;
                let mut bad = ff();
                for c in cells {
                    if noundef
                        && let Cell::Byte { undef, .. } = c {
                            bad = or(&bad, undef);
                        }
                    let (v, p) = self.plain_byte(c)?;
                    bad = or(&bad, &p);
                    bits = Some(match bits {
                        None => v,
                        Some(low) => bv2(&v, &low, |hi, lo| hi.concat(lo)),
                    });
                }
                let bits = bits.ok_or("empty access")?;
                Ok(match t {
                    Type::Int(w) | Type::Float(w) => Val::int(trunc(&bits, w)).add_poison(&bad),
                    _ => Val::ptr(self.int_to_ptr(&bits)?).add_poison(&bad),
                })
            }
            t => Err(format!("loading type {t}")),
        }
    }
}
