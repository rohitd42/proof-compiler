//! Compares what two executions leave behind.

use crate::exec::{Exec, Res, eq_ptr, global_contents};
use crate::float;
use crate::ir::Type;
use crate::memory::*;
use crate::names;
use crate::sym::*;
use std::collections::BTreeSet;
use z3::ast::{BV, Bool};

/// Comparisons of heap objects before giving up on a tangled structure.
const MAX_PAIRS: usize = 400;

/// Accumulates the ways two results can differ.
pub struct Compared {
    /// Both sides are defined, and different.
    pub differ: Bool,
    /// Defined on one side only.
    pub undef: Bool,
    /// Something that cannot be compared.
    pub problem: Vec<(Bool, String)>,
    /// Heap objects taken to be the same one, and when.
    matched: Vec<(Bool, u32, u32)>,
}

type Sides<'a, 'm> = &'a mut [Exec<'m>; 2];

impl Compared {
    pub fn new() -> Compared {
        Compared { differ: ff(), undef: ff(), problem: vec![], matched: vec![] }
    }

    fn differ(&mut self, c: &Bool) {
        self.differ = or(&self.differ, c);
    }

    fn poisons(&mut self, when: &Bool, p: &Bool, q: &Bool) -> Bool {
        self.undef = or(&self.undef, &and(when, &not(&ite_bool(p, q, &not(q)))));
        and(when, &and(&not(p), &not(q)))
    }

    pub fn values(&mut self, x: Sides, when: &Bool, ty: &Type, a: &Val, b: &Val) -> Res<()> {
        match (a, b) {
            (Val::Int(v, p), Val::Int(w, q)) => {
                let both = self.poisons(when, p, q);
                // A NaN is a NaN, whatever its spare bits say.
                let same = if matches!(x[0].m.resolve(ty), Type::Float(_)) { float::same(&v.bv(), &w.bv()) } else { v.eq(w) };
                self.differ(&and(&both, &not(&same)));
            }
            (Val::Ptr(v), Val::Ptr(w)) => self.pointers(x, when, v, w)?,
            (Val::Agg(v), Val::Agg(w)) => {
                let types: Vec<Type> = match x[0].m.resolve(ty).clone() {
                    Type::Struct { fields, .. } => fields,
                    Type::Array(t, n) | Type::Vector(t, n) => vec![*t; n as usize],
                    t => return Err(format!("comparing type {t}")),
                };
                for ((v, w), t) in v.iter().zip(w).zip(&types) {
                    self.values(x, when, t, v, w)?;
                }
            }
            _ => self.differ(when),
        }
        Ok(())
    }

    fn pointers(&mut self, x: Sides, when: &Bool, a: &Ptr, b: &Ptr) -> Res<()> {
        let both = self.poisons(when, &a.poison, &b.poison);
        let plain = |p: &Ptr| p.targets.iter().all(|t| matches!(t.base, Base::Caller(_)));
        if plain(a) && plain(b) {
            self.differ(&and(&both, &not(&eq_ptr(a, b))));
            return Ok(());
        }
        for t in &a.targets {
            for u in &b.targets {
                let c = and(&both, &and(&t.cond, &u.cond));
                if is_false(&c) {
                    continue;
                }
                match (t.base, u.base) {
                    (Base::Object(i), Base::Object(j)) => {
                        self.differ(&and(&c, &not(&eq(&t.off, &u.off))));
                        self.objects(x, &c, i, j)?;
                    }
                    (Base::Caller(_), Base::Caller(_)) => self.differ(&and(&c, &not(&eq(&t.off, &u.off)))),
                    (Base::Object(i), _) => self.one_sided(&c, &x[0].objects[i as usize].kind),
                    (_, Base::Object(j)) => self.one_sided(&c, &x[1].objects[j as usize].kind),
                }
            }
        }
        Ok(())
    }

    fn one_sided(&mut self, c: &Bool, kind: &Kind) {
        match kind {
            Kind::Heap(_) | Kind::Constant | Kind::Global(_) | Kind::Function(_) => self.differ(c),
            Kind::Stack => self.problem.push((c.clone(), "returning the address of its own data".into())),
        }
    }

    fn objects(&mut self, x: Sides, when: &Bool, i: u32, j: u32) -> Res<()> {
        match (&x[0].objects[i as usize].kind, &x[1].objects[j as usize].kind) {
            // Two constants are as good as equal if they hold the same.
            (Kind::Heap(_), Kind::Heap(_)) | (Kind::Constant, Kind::Constant) => {}
            (Kind::Function(a), Kind::Function(b)) => {
                let (a, b) = (x[0].common_name(a), x[1].common_name(b));
                if a.is_none() || a != b {
                    self.problem.push((when.clone(), "returning the address of a function not known to be equal".into()));
                }
                return Ok(());
            }
            (Kind::Global(a), Kind::Global(b)) if a == b => return Ok(()),
            _ => {
                self.problem.push((when.clone(), "returning the address of its own data".into()));
                return Ok(());
            }
        }
        self.matched.push((when.clone(), i, j));
        if self.matched.len() > MAX_PAIRS {
            return Err("heap structure too large to compare".into());
        }
        Ok(())
    }

    /// Compares the contents of all heap objects reached so far.
    pub fn follow(&mut self, x: Sides, a: &State, b: &State) -> Res<()> {
        let mut next = 0;
        let mut done: Vec<(Bool, u32, u32)> = vec![];
        while let Some((when, i, j)) = self.matched.get(next).cloned() {
            next += 1;
            // One object cannot stand for two different ones.
            let constant = x[0].objects[i as usize].kind == Kind::Constant;
            for (c, k, l) in &self.matched[..next - 1] {
                if !constant && (*k == i) != (*l == j) {
                    let c = and(&when, c);
                    self.differ = or(&self.differ, &c);
                }
            }
            if done.iter().any(|(c, k, l)| (*k, *l) == (i, j) && *c == when) {
                continue;
            }
            // Pointing back at an object being compared already adds nothing new.
            if done.iter().filter(|(_, k, l)| (*k, *l) == (i, j)).count() > 2 {
                return Err("circular heap structure".into());
            }
            done.push((when.clone(), i, j));
            let (oa, ob) = (a.content(i, &x[0].objects), b.content(j, &x[1].objects));
            let (Some(oa), Some(ob)) = (oa, ob) else {
                self.differ(&when);
                continue;
            };
            let (sa, sb) = (x[0].objects[i as usize].size.clone(), x[1].objects[j as usize].size.clone());
            self.differ(&and(&when, &not(&eq(&sa, &sb))));
            self.differ(&and(&when, &not(&ite_bool(&oa.live, &ob.live, &not(&ob.live)))));
            let alive = and(&when, &and(&oa.live, &ob.live));
            self.contents(x, &alive, &oa.data, &ob.data, Some(&sa))?;
        }
        Ok(())
    }

    /// Compares two objects byte by byte, following pointers stored whole.
    fn contents(&mut self, x: Sides, when: &Bool, a: &Data, b: &Data, size: Option<&BV>) -> Res<()> {
        match (a, b) {
            (Data::Bytes { data: d, init: i }, Data::Bytes { data: e, init: j }) => {
                if d == e && i == j {
                    return Ok(());
                }
                let at = BV::fresh_const("where", 64);
                let when = size.map_or_else(|| when.clone(), |s| and(when, &ult(&at, s)));
                let both = self.poisons(&when, &not(&flag_of(i, &at)), &not(&flag_of(j, &at)));
                self.differ(&and(&both, &not(&eq(&byte_of(d, &at), &byte_of(e, &at)))));
            }
            (Data::Cells(c), Data::Cells(d)) => {
                let mut k = 0;
                while k < c.len().min(d.len()) {
                    if let (Cell::Part(v, 0, n), Cell::Part(w, 0, m)) = (&c[k], &d[k])
                        && n == m && whole(c, k, *n) && whole(d, k, *n)
                            && let (Val::Ptr(p), Val::Ptr(q)) = (&**v, &**w) {
                                self.pointers(x, when, p, q)?;
                                k += usize::from(*n);
                                continue;
                            }
                    if c[k] != d[k] {
                        let (v, p) = byte(&mut x[0], &c[k])?;
                        let (w, q) = byte(&mut x[1], &d[k])?;
                        let both = self.poisons(when, &p, &q);
                        self.differ(&and(&both, &not(&eq(&v, &w))));
                    }
                    k += 1;
                }
            }
            _ => return Err("comparing a small allocation with one of variable size".into()),
        }
        Ok(())
    }

    /// Memory, history and global variables.
    pub fn states(&mut self, x: Sides, when: &Bool, a: &State, b: &State) -> Res<()> {
        self.differ(&and(when, &not(&eq(&a.history, &b.history))));
        if a.freed != b.freed {
            let at = BV::fresh_const("block", 64);
            let of = |s: &State| s.freed.as_ref().map_or_else(ff, |f| flag_of(f, &at));
            self.differ(&and(when, &not(&ite_bool(&of(a), &of(b), &not(&of(b))))));
        }
        if a.caller != b.caller || a.caller_poison.is_some() || b.caller_poison.is_some() {
            // Some address, chosen by the solver, whose final contents differ.
            let at = BV::new_const("where", 64);
            let when = and(when, &not(&a.freed_at(&at)));
            let both = self.poisons(&when, &a.poison_at(&at), &b.poison_at(&at));
            self.differ(&and(&both, &not(&eq(&a.byte_at(&at), &b.byte_at(&at)))));
        }
        self.globals(x, when, a, b)
    }

    fn globals(&mut self, x: Sides, when: &Bool, a: &State, b: &State) -> Res<()> {
        let used = |x: &Exec| -> BTreeSet<String> {
            x.objects.iter().filter_map(|o| if let Kind::Global(n) = &o.kind { Some(n.clone()) } else { None }).collect()
        };
        for name in &used(&x[0]) | &used(&x[1]) {
            let find = |x: &mut Exec, st: &State| -> Res<Option<(Data, u64)>> {
                let id = x.objects.iter().position(|o| o.kind == Kind::Global(name.clone()));
                if let Some(id) = id {
                    let c = st.content(id as u32, &x.objects).ok_or("global variable")?;
                    return Ok(Some((c.data, x.objects[id].size.as_u64().unwrap_or(0))));
                }
                let g = x.m.globals.iter().find(|(n, g)| !g.constant && x.m.plain_name(n) == name);
                let Some((n, g)) = g else { return Ok(None) };
                let (own, size) = (n.clone(), x.m.size_of(&g.ty)?);
                if x.setup.fresh.contains(&name) {
                    let id = x.global_object(&own)?;
                    return Ok(st.content(id, &x.objects).map(|c| (c.data, size)));
                }
                Ok(Some((global_contents(&name, size).data, size)))
            };
            let (ga, gb) = (find(&mut x[0], a)?, find(&mut x[1], b)?);
            match (ga, gb) {
                (Some((c, n)), Some((d, m))) if n == m => {
                    if c != d {
                        let size = u64c(n);
                        self.contents(x, when, &c, &d, Some(&size))?;
                    }
                }
                (Some(_), Some(_)) => return Err(format!("global variable {name} has different sizes")),
                // Streams the C library owns need not be declared by both.
                _ if names::is_stream(&name) => {}
                // Only other code can have changed it, which is the same for both.
                _ if !x.iter().any(|x| x.changed_alone.contains(&name)) => {}
                // Private to one side: harmless as long as it stays as it was.
                (Some((d, n)), None) | (None, Some((d, n))) => {
                    let mut change = Compared::new();
                    change.contents(x, when, &d, &global_contents(&name, n).data, Some(&u64c(n)))?;
                    let why = format!("changing global variable {name}, which exists on one side only,");
                    self.problem.push((or(&change.differ, &change.undef), why));
                }
                (None, None) => {}
            }
        }
        Ok(())
    }

    /// Heap objects whose address was stored in shared memory: the n-th allocation
    /// of one side has to match the n-th of the other.
    pub fn escaped(&mut self, x: Sides, when: &Bool) -> Res<()> {
        let nth = |x: &Exec, id: u32| if let Kind::Heap(n) = x.objects[id as usize].kind { n } else { 0 };
        let find = |x: &Exec, n: u32| x.objects.iter().position(|o| o.kind == Kind::Heap(n)).map(|i| i as u32);
        let mut all: BTreeSet<u32> = x[0].escaped.iter().map(|&i| nth(&x[0], i)).collect();
        all.extend(x[1].escaped.iter().map(|&i| nth(&x[1], i)));
        for n in all {
            match (find(&x[0], n), find(&x[1], n)) {
                (Some(i), Some(j)) => self.matched.push((when.clone(), i, j)),
                _ => self.differ(when),
            }
        }
        Ok(())
    }
}

/// Whether the `n` cells from `k` are exactly one stored value.
pub fn whole(cells: &[Cell], k: usize, n: u8) -> bool {
    let Some(Cell::Part(v, 0, _)) = cells.get(k) else { return false };
    (0..usize::from(n)).all(|i| matches!(cells.get(k + i), Some(Cell::Part(w, j, m)) if usize::from(*j) == i && *m == n && (std::rc::Rc::ptr_eq(v, w) || v == w)))
}

/// A cell's value and whether it is undefined in any way.
fn byte(x: &mut Exec, c: &Cell) -> Res<(BV, Bool)> {
    match c.clone().split() {
        Cell::Byte { v, poison, undef } => Ok((v, or(&poison, &undef))),
        c => x.plain_byte(&c),
    }
}
