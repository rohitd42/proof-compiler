//! Path conditions and byte-level symbolic memory.

use crate::exec::{Exec, Res};
use crate::ir::Type;
use crate::sym::*;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::ast::{Array, BV, Bool};
use z3::{FuncDecl, Sort};

/// Addresses a caller may legitimately pass. Staying inside a range that user
/// space can map lets counterexamples be replayed at the very same addresses.
pub const MIN_ADDR: u64 = 0x10000;
pub const MAX_ADDR: u64 = 1 << 46;
/// Largest object or copy that is tracked byte by byte.
const MAX_BYTES: u64 = 1 << 14;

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
    /// Paths disagree in a way that cannot be expressed; reading it gives up.
    Mixed,
}

impl Cell {
    pub fn undef() -> Cell {
        Cell::Byte { v: BV::from_u64(0, 8), poison: ff(), undef: tt() }
    }
    fn is_undef(&self) -> bool {
        matches!(self, Cell::Byte { undef, .. } if is_true(undef))
    }
    fn split(self) -> Cell {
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
        if let (Cell::Part(x, i, n), Cell::Part(y, j, m)) = (a, b) {
            let same_width = match (&**x, &**y) {
                (Val::Int(p, _), Val::Int(q, _)) => p.width() == q.width(),
                (Val::Ptr(_), Val::Ptr(_)) => true,
                _ => false,
            };
            if i == j && n == m && same_width {
                return match Val::ite(c, x, y) {
                    Ok(v) => Cell::Part(Rc::new(v), *i, *n),
                    Err(_) => Cell::Mixed,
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
            _ => Cell::Mixed,
        }
    }
}

#[derive(Clone)]
pub struct State {
    pub path: Path,
    /// Memory reachable by the caller, by absolute address.
    pub caller: Array,
    /// Which caller bytes hold poison; absent while none do.
    pub caller_poison: Option<Array>,
    pub objects: BTreeMap<u32, Rc<Vec<Cell>>>,
}

fn no_poison() -> Array {
    Array::const_array(&Sort::bitvector(64), &ff())
}

impl State {
    pub fn new() -> State {
        State {
            path: Path::default(),
            caller: Array::new_const("memory", &Sort::bitvector(64), &Sort::bitvector(8)),
            caller_poison: None,
            objects: BTreeMap::new(),
        }
    }

    pub fn poison_at(&self, addr: &BV) -> Bool {
        match &self.caller_poison {
            None => ff(),
            Some(a) => a.select(addr).as_bool().unwrap(),
        }
    }

    pub fn byte_at(&self, addr: &BV) -> BV {
        self.caller.select(addr).as_bv().unwrap()
    }

    /// Joins two exclusive states; the returned condition selects `b`'s values.
    pub fn join(a: &State, b: &State) -> (State, Bool) {
        let (path, c) = Path::join(&a.path, &b.path);
        let caller_poison = match (&a.caller_poison, &b.caller_poison) {
            (None, None) => None,
            (x, y) => Some(ite(&c, &y.clone().unwrap_or_else(no_poison), &x.clone().unwrap_or_else(no_poison))),
        };
        let mut objects = a.objects.clone();
        for (id, cells) in &b.objects {
            match objects.get_mut(id) {
                None => {
                    objects.insert(*id, cells.clone());
                }
                Some(mine) if Rc::ptr_eq(mine, cells) => {}
                Some(mine) => {
                    *mine = Rc::new(cells.iter().zip(mine.iter()).map(|(y, x)| Cell::ite(&c, y, x)).collect());
                }
            }
        }
        (State { path, caller: ite(&c, &b.caller, &a.caller), caller_poison, objects }, c)
    }
}

impl Default for State {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Object {
    pub size: u64,
    pub align: u64,
    pub addr: Option<BV>,
    /// Contents, when this is a constant global.
    pub constant: Option<Rc<Vec<Cell>>>,
}

/// One touch of caller-visible memory.
pub struct Access {
    pub cond: Bool,
    pub param: Option<usize>,
    pub addr: BV,
    pub size: u64,
    pub write: bool,
}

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

impl Exec<'_> {
    pub fn new_object(&mut self, size: u64, align: u64, constant: Option<Rc<Vec<Cell>>>) -> Res<u32> {
        if size > MAX_BYTES {
            return Err(format!("object of {size} bytes"));
        }
        self.objects.push(Object { size, align, addr: None, constant });
        Ok(self.objects.len() as u32 - 1)
    }

    /// The numeric address of an object, invented the first time it matters.
    fn object_addr(&mut self, id: u32) -> BV {
        if let Some(a) = &self.objects[id as usize].addr {
            return a.clone();
        }
        let a = self.nondet(64);
        let o = &mut self.objects[id as usize];
        o.addr = Some(a.clone());
        self.axioms.push(aligned(&a, o.align));
        self.axioms.push(and(&ule(&u64c(MIN_ADDR), &a), &ule(&a, &u64c(1 << 47))));
        self.exposed = true;
        a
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

    /// Restricts the path to states where this access is defined, and logs it.
    fn check(&mut self, st: &mut State, p: &Ptr, n: u64, align: u64, write: bool, guard: &Bool) -> Res<()> {
        let mut ok = not(&p.poison);
        for t in &p.targets {
            let fine = match t.base {
                Base::Caller(_) => and(&aligned(&t.off, align), &valid_range(&t.off, n)),
                Base::Object(id) => {
                    let o = &self.objects[id as usize];
                    let live = if write { st.objects.contains_key(&id) } else { o.constant.is_some() || st.objects.contains_key(&id) };
                    if !live || o.size < n {
                        ff()
                    } else {
                        and(&aligned(&t.off, align.min(o.align)), &ule(&t.off, &u64c(o.size - n)))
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
                self.accesses.push(Access { cond, param, addr: t.off.clone(), size: n, write });
            }
        }
        Ok(())
    }

    /// Start positions a symbolic offset can take inside an object.
    fn positions(&self, id: u32, off: &BV, n: u64, align: u64) -> Vec<u64> {
        let o = &self.objects[id as usize];
        if o.size < n {
            return vec![];
        }
        match off.as_u64() {
            Some(k) if k <= o.size - n => vec![k],
            Some(_) => vec![],
            None => (0..=o.size - n).step_by(align.clamp(1, o.align) as usize).collect(),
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
                Base::Object(id) => {
                    let Some(all) = st.objects.get(&id).or(self.objects[id as usize].constant.as_ref()).cloned() else { continue };
                    let mut acc: Option<Vec<Cell>> = None;
                    for s in self.positions(id, &t.off, n, align) {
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
            };
            out = Some(match out {
                None => cells,
                Some(o) => cells.iter().zip(&o).map(|(x, y)| Cell::ite(&t.cond, x, y)).collect(),
            });
        }
        Ok(out.unwrap_or_else(|| vec![Cell::undef(); n as usize]))
    }

    pub fn write_cells(&mut self, st: &mut State, p: &Ptr, cells: &[Cell], align: u64, guard: &Bool) -> Res<()> {
        let n = cells.len() as u64;
        self.check(st, p, n, align, true, guard)?;
        for t in &p.targets {
            let cond = and(guard, &t.cond);
            match t.base {
                Base::Caller(_) => {
                    for (k, cell) in cells.iter().enumerate() {
                        let a = add(&t.off, &u64c(k as u64));
                        let (v, poison) = self.plain_byte(cell)?;
                        if !is_false(&poison) || st.caller_poison.is_some() {
                            let old = st.caller_poison.clone().unwrap_or_else(no_poison);
                            st.caller_poison = Some(old.store(&a, &ite_bool(&cond, &poison, &st.poison_at(&a))));
                        }
                        let v = if is_true(&cond) { v } else { ite(&cond, &v, &st.byte_at(&a)) };
                        st.caller = st.caller.store(&a, &v);
                    }
                }
                Base::Object(id) => {
                    let positions = self.positions(id, &t.off, n, align);
                    let Some(obj) = st.objects.get_mut(&id) else { continue };
                    let obj = Rc::make_mut(obj);
                    for s in positions {
                        let c = and(&cond, &eq(&t.off, &u64c(s)));
                        for (k, cell) in cells.iter().enumerate() {
                            let slot = &mut obj[s as usize + k];
                            *slot = Cell::ite(&c, cell, slot);
                        }
                    }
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
                if p.targets.iter().any(|t| matches!(t.base, Base::Object(_))) {
                    return Err("address of local data escaping to the caller".into());
                }
                let a = self.ptr_to_int(p);
                let lo = u32::from(k) * 8;
                Ok((bv1(&a, |a| a.extract(lo + 7, lo)), p.poison.clone()))
            }
            Cell::Mixed => Err("memory holding a pointer on some paths and other data on others".into()),
        }
    }

    pub fn encode(&mut self, ty: &Type, v: &Val) -> Res<Vec<Cell>> {
        let size = self.m.store_size(ty)?;
        if size > MAX_BYTES {
            return Err(format!("value of {size} bytes"));
        }
        Ok(match (self.m.resolve(ty).clone(), v) {
            (Type::Int(_), Val::Int(..)) | (Type::Ptr, Val::Ptr(_)) => {
                if size > 255 {
                    return Err(format!("integer of {size} bytes"));
                }
                let v = Rc::new(v.clone());
                (0..size).map(|k| Cell::Part(v.clone(), k as u8, size as u8)).collect()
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
        match self.m.resolve(ty).clone() {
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
            t @ (Type::Int(_) | Type::Ptr) => {
                // A value read back exactly as it was written.
                if let Some(Cell::Part(v, 0, n)) = cells.first() {
                    let whole = usize::from(*n) == cells.len()
                        && cells.iter().enumerate().all(|(i, c)| matches!(c, Cell::Part(w, k, _) if usize::from(*k) == i && (Rc::ptr_eq(v, w) || v == w)));
                    match (&t, &**v) {
                        (Type::Int(w), Val::Int(b, _)) if whole && b.width() == *w => return Ok((**v).clone()),
                        (Type::Ptr, Val::Ptr(_)) if whole => return Ok((**v).clone()),
                        (Type::Int(64), Val::Ptr(p)) if whole => {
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
                    Type::Int(w) => Val::int(trunc(&bits, w)).add_poison(&bad),
                    _ => {
                        if self.exposed && !is_num(&bits) {
                            return Err("integer turned back into a pointer".into());
                        }
                        Val::ptr(Ptr::new(Base::Caller(None), bits)).add_poison(&bad)
                    }
                })
            }
            t => Err(format!("loading type {t}")),
        }
    }
}
