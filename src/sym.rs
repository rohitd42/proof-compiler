//! Symbolic values, and constructors that fold constants as formulas are built.

use std::rc::Rc;
use std::collections::HashSet;
use z3::ast::{Array, Ast, BV, Bool, Dynamic};
use z3::{AstKind, DeclKind, FuncDecl, Sort};

pub fn tt() -> Bool {
    Bool::from_bool(true)
}
pub fn ff() -> Bool {
    Bool::from_bool(false)
}
pub fn is_true(b: &Bool) -> bool {
    b.as_bool() == Some(true)
}
pub fn is_false(b: &Bool) -> bool {
    b.as_bool() == Some(false)
}

pub fn not(a: &Bool) -> Bool {
    if let Some(b) = a.as_bool() {
        return Bool::from_bool(!b);
    }
    if a.is_app() && a.decl().kind() == DeclKind::Not
        && let Some(inner) = a.nth_child(0).and_then(|c| c.as_bool()) {
            return inner;
        }
    a.not()
}

pub fn and(a: &Bool, b: &Bool) -> Bool {
    match (a.as_bool(), b.as_bool()) {
        (Some(false), _) | (_, Some(true)) => a.clone(),
        (_, Some(false)) | (Some(true), _) => b.clone(),
        _ if a == b => a.clone(),
        _ => Bool::and(&[a, b]),
    }
}

pub fn or(a: &Bool, b: &Bool) -> Bool {
    match (a.as_bool(), b.as_bool()) {
        (Some(true), _) | (_, Some(false)) => a.clone(),
        (_, Some(true)) | (Some(false), _) => b.clone(),
        _ if a == b => a.clone(),
        _ if *a == not(b) || *b == not(a) => tt(),
        _ => Bool::or(&[a, b]),
    }
}

pub fn implies(a: &Bool, b: &Bool) -> Bool {
    or(&not(a), b)
}

pub fn all<'a>(it: impl IntoIterator<Item = &'a Bool>) -> Bool {
    it.into_iter().fold(tt(), |a, b| and(&a, b))
}

pub fn any<'a>(it: impl IntoIterator<Item = &'a Bool>) -> Bool {
    it.into_iter().fold(ff(), |a, b| or(&a, b))
}

pub fn ite_bool(c: &Bool, a: &Bool, b: &Bool) -> Bool {
    match (c.as_bool(), a.as_bool(), b.as_bool()) {
        (Some(true), ..) => a.clone(),
        (Some(false), ..) => b.clone(),
        _ if a == b => a.clone(),
        (_, Some(true), _) => or(c, b),
        (_, Some(false), _) => and(&not(c), b),
        (_, _, Some(true)) => or(&not(c), a),
        (_, _, Some(false)) => and(c, a),
        _ => c.ite(a, b),
    }
}

pub fn ite<T: Ast + Clone + PartialEq>(c: &Bool, a: &T, b: &T) -> T {
    match c.as_bool() {
        Some(true) => a.clone(),
        Some(false) => b.clone(),
        _ if a == b => a.clone(),
        _ => c.ite(a, b),
    }
}

pub fn is_num(a: &BV) -> bool {
    a.kind() == AstKind::Numeral
}

/// Applies an operator, evaluating it right away when both operands are constants.
pub fn bv2(a: &BV, b: &BV, f: impl Fn(&BV, &BV) -> BV) -> BV {
    let r = f(a, b);
    if is_num(a) && is_num(b) { r.simplify() } else { r }
}
pub fn cmp(a: &BV, b: &BV, f: impl Fn(&BV, &BV) -> Bool) -> Bool {
    let r = f(a, b);
    if is_num(a) && is_num(b) { r.simplify() } else { r }
}
pub fn bv1(a: &BV, f: impl Fn(&BV) -> BV) -> BV {
    let r = f(a);
    if is_num(a) { r.simplify() } else { r }
}
pub fn eq(a: &BV, b: &BV) -> Bool {
    if a == b { tt() } else { cmp(a, b, |a, b| a.eq(b)) }
}
pub fn ult(a: &BV, b: &BV) -> Bool {
    cmp(a, b, |a, b| a.bvult(b))
}
pub fn ule(a: &BV, b: &BV) -> Bool {
    cmp(a, b, |a, b| a.bvule(b))
}
pub fn add(a: &BV, b: &BV) -> BV {
    match (a.as_u64(), b.as_u64()) {
        (Some(0), None) => b.clone(),
        (None, Some(0)) => a.clone(),
        _ => bv2(a, b, |a, b| a.bvadd(b)),
    }
}
pub fn u64c(n: u64) -> BV {
    BV::from_u64(n, 64)
}
pub fn zext(a: &BV, width: u32) -> BV {
    let n = a.get_size();
    if width <= n { a.clone() } else { bv1(a, |a| a.zero_ext(width - n)) }
}
pub fn sext(a: &BV, width: u32) -> BV {
    let n = a.get_size();
    if width <= n { a.clone() } else { bv1(a, |a| a.sign_ext(width - n)) }
}
pub fn trunc(a: &BV, width: u32) -> BV {
    if width >= a.get_size() { a.clone() } else { bv1(a, |a| a.extract(width - 1, 0)) }
}

/// Parses decimal text into a constant, wrapping negatives to two's complement.
pub fn constant(text: &str, width: u32) -> Option<BV> {
    match text.strip_prefix('-') {
        Some(digits) => Some(bv1(&BV::from_str(width, digits)?, |a| a.bvneg())),
        None => BV::from_str(width, text),
    }
}

/// An unknown function: equal arguments give equal results, and nothing else is
/// known. Both sides use the same one for the same name.
pub fn uf(name: &str, args: &[&dyn Ast], range: &Sort) -> Dynamic {
    let sorts: Vec<Sort> = args.iter().map(|a| a.get_sort()).collect();
    FuncDecl::new(name, &sorts.iter().collect::<Vec<_>>(), range).apply(args)
}
pub fn uf_bool(name: &str, args: &[&dyn Ast]) -> Bool {
    uf(name, args, &Sort::bool()).as_bool().unwrap()
}
pub fn uf_bv(name: &str, args: &[&dyn Ast], width: u32) -> BV {
    uf(name, args, &Sort::bitvector(width)).as_bv().unwrap()
}

/// Byte contents by address, or one flag per address.
pub fn bytes_sort() -> Sort {
    Sort::array(&Sort::bitvector(64), &Sort::bitvector(8))
}
pub fn flags_sort() -> Sort {
    Sort::array(&Sort::bitvector(64), &Sort::bool())
}
pub fn flags(all: bool) -> Array {
    Array::const_array(&Sort::bitvector(64), &Bool::from_bool(all))
}
pub fn byte_of(a: &Array, at: &BV) -> BV {
    a.select(at).as_bv().unwrap()
}
pub fn flag_of(a: &Array, at: &BV) -> Bool {
    a.select(at).as_bool().unwrap()
}

/// Whether `part` occurs in a formula.
pub fn contains(root: &BV, part: &BV) -> bool {
    let part = Dynamic::from_ast(part);
    let mut seen = HashSet::new();
    let mut todo = vec![Dynamic::from_ast(root)];
    while let Some(a) = todo.pop() {
        if a == part {
            return true;
        }
        if seen.insert(a.clone()) && a.is_app() {
            todo.extend(a.children());
        }
    }
    false
}

/// Whether a formula contains a constant whose name starts with `prefix`.
pub fn mentions(root: &dyn Ast, prefix: &str) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![Dynamic::from_ast(root)];
    while let Some(a) = todo.pop() {
        if !seen.insert(a.clone()) || !a.is_app() {
            continue;
        }
        if a.num_children() == 0 {
            if a.decl().name().starts_with(prefix) {
                return true;
            }
        } else {
            todo.extend(a.children());
        }
    }
    false
}

/// An integer's bits. One-bit values stay boolean to keep conditions readable.
#[derive(Clone, PartialEq)]
pub enum Bits {
    B(Bool),
    V(BV),
}

impl Bits {
    pub fn new(v: BV) -> Bits {
        if v.get_size() == 1 { Bits::B(eq(&v, &BV::from_u64(1, 1))) } else { Bits::V(v) }
    }
    pub fn width(&self) -> u32 {
        match self {
            Bits::B(_) => 1,
            Bits::V(v) => v.get_size(),
        }
    }
    pub fn bv(&self) -> BV {
        match self {
            Bits::V(v) => v.clone(),
            Bits::B(b) => ite(b, &BV::from_u64(1, 1), &BV::from_u64(0, 1)),
        }
    }
    pub fn bool(&self) -> Bool {
        match self {
            Bits::B(b) => b.clone(),
            Bits::V(v) => not(&eq(v, &BV::from_u64(0, v.get_size()))),
        }
    }
    pub fn ite(c: &Bool, a: &Bits, b: &Bits) -> Bits {
        match (a, b) {
            (Bits::B(a), Bits::B(b)) => Bits::B(ite_bool(c, a, b)),
            _ => Bits::V(ite(c, &a.bv(), &b.bv())),
        }
    }
    pub fn eq(&self, o: &Bits) -> Bool {
        match (self, o) {
            (Bits::B(a), Bits::B(b)) if a == b => tt(),
            (Bits::B(a), Bits::B(b)) => not(&ite_bool(a, &not(b), b)),
            _ => eq(&self.bv(), &o.bv()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Base {
    /// Memory shared with the caller; the offset is the absolute address. Tagged
    /// with the parameter the pointer came from, if known.
    Caller(Option<usize>),
    /// A stack slot, constant, global variable or heap allocation.
    Object(u32),
}

/// One possible target of a pointer. Conditions across a pointer's targets are
/// mutually exclusive and cover every case.
#[derive(Clone, PartialEq)]
pub struct Target {
    pub cond: Bool,
    pub base: Base,
    pub off: BV,
}

#[derive(Clone, PartialEq)]
pub struct Ptr {
    pub targets: Vec<Target>,
    pub poison: Bool,
}

impl Ptr {
    pub fn new(base: Base, off: BV) -> Ptr {
        Ptr { targets: vec![Target { cond: tt(), base, off }], poison: ff() }
    }
    pub fn null() -> Ptr {
        Ptr::new(Base::Caller(None), u64c(0))
    }
    pub fn ite(c: &Bool, a: &Ptr, b: &Ptr) -> Ptr {
        if a == b || is_true(c) {
            return a.clone();
        }
        if is_false(c) {
            return b.clone();
        }
        let mut targets = vec![];
        for t in &a.targets {
            targets.push(match b.targets.iter().find(|u| u.base == t.base) {
                Some(u) => Target {
                    cond: ite_bool(c, &t.cond, &u.cond),
                    base: t.base,
                    off: ite(c, &t.off, &u.off),
                },
                None => Target { cond: and(c, &t.cond), ..t.clone() },
            });
        }
        for u in &b.targets {
            if !a.targets.iter().any(|t| t.base == u.base) {
                targets.push(Target { cond: and(&not(c), &u.cond), ..u.clone() });
            }
        }
        targets.retain(|t| !is_false(&t.cond));
        Ptr { targets, poison: ite_bool(c, &a.poison, &b.poison) }
    }
}

#[derive(Clone, PartialEq)]
pub enum Val {
    Int(Bits, Bool),
    Ptr(Rc<Ptr>),
    Agg(Vec<Val>),
}

impl Val {
    pub fn int(v: BV) -> Val {
        Val::Int(Bits::new(v), ff())
    }
    pub fn bool(b: Bool) -> Val {
        Val::Int(Bits::B(b), ff())
    }
    pub fn ptr(p: Ptr) -> Val {
        Val::Ptr(Rc::new(p))
    }
    /// True when any part of the value is poison.
    pub fn poison(&self) -> Bool {
        match self {
            Val::Int(_, p) => p.clone(),
            Val::Ptr(p) => p.poison.clone(),
            Val::Agg(vs) => vs.iter().fold(ff(), |a, v| or(&a, &v.poison())),
        }
    }
    /// The same value where it is already known not to be poison.
    pub fn sound(&self) -> Val {
        match self {
            Val::Int(b, _) => Val::Int(b.clone(), ff()),
            Val::Ptr(p) if is_false(&p.poison) => self.clone(),
            Val::Ptr(p) => Val::ptr(Ptr { targets: p.targets.clone(), poison: ff() }),
            Val::Agg(vs) => Val::Agg(vs.iter().map(Val::sound).collect()),
        }
    }
    pub fn add_poison(&self, q: &Bool) -> Val {
        if is_false(q) {
            return self.clone();
        }
        match self {
            Val::Int(b, p) => Val::Int(b.clone(), or(p, q)),
            Val::Ptr(p) => Val::ptr(Ptr { targets: p.targets.clone(), poison: or(&p.poison, q) }),
            Val::Agg(vs) => Val::Agg(vs.iter().map(|v| v.add_poison(q)).collect()),
        }
    }
    pub fn ite(c: &Bool, a: &Val, b: &Val) -> Result<Val, String> {
        Ok(match (a, b) {
            (Val::Int(x, p), Val::Int(y, q)) => Val::Int(Bits::ite(c, x, y), ite_bool(c, p, q)),
            (Val::Ptr(x), Val::Ptr(y)) => {
                if Rc::ptr_eq(x, y) { a.clone() } else { Val::ptr(Ptr::ite(c, x, y)) }
            }
            (Val::Agg(x), Val::Agg(y)) if x.len() == y.len() => {
                Val::Agg(x.iter().zip(y).map(|(x, y)| Val::ite(c, x, y)).collect::<Result<_, _>>()?)
            }
            _ => return Err("joining values of different shapes".into()),
        })
    }
}
