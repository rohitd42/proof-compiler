//! LLVM intrinsics and the few C library functions compilers emit on their own.

use crate::exec::*;
use crate::ir::{Call, Fast, Pred, Type};
use crate::memory::*;
use crate::sym::*;
use z3::ast::{Array, Ast, BV, Bool};

/// Bytes covered per loop iteration when a copy has a variable length.
const BYTES_PER_ITERATION: u64 = 8;

fn num(n: u64, w: u32) -> BV {
    constant(&n.to_string(), w).unwrap()
}

fn bit(x: &BV, i: u32) -> Bool {
    eq(&bv1(x, |x| x.extract(i, i)), &BV::from_u64(1, 1))
}

fn min_max(w: u32) -> (BV, BV) {
    let min = bv2(&num(1, w), &num(u64::from(w) - 1, w), |a, b| a.bvshl(b));
    let max = bv1(&min, |m| m.bvnot());
    (min, max)
}

fn ones(w: u32) -> BV {
    bv1(&num(0, w), |z| z.bvnot())
}

fn slt(a: &BV, b: &BV) -> Bool {
    cmp(a, b, |a, b| a.bvslt(b))
}

impl Exec<'_> {
    /// Calls that carry no behaviour, whose arguments need not be understood.
    pub fn ignorable(&self, name: &str) -> Option<Option<Val>> {
        let n = name.strip_prefix("llvm.")?;
        let skip = ["dbg.", "experimental.noalias.scope.decl", "donothing", "sideeffect", "pseudoprobe", "stackrestore", "var.annotation"];
        if skip.iter().any(|p| n.starts_with(p)) {
            return Some(None);
        }
        n.starts_with("stacksave").then(|| Some(Val::ptr(Ptr::null())))
    }

    /// `Ok(None)` when the name is not one that is handled here.
    pub fn intrinsic(&mut self, name: &str, call: &Call, args: &[Val], st: &mut State) -> Res<Option<Option<Val>>> {
        match name {
            "memcpy" | "memmove" => {
                self.copy(args, name == "memcpy", st)?;
                return Ok(Some(args.first().cloned()));
            }
            "memset" => {
                self.set(args, st)?;
                return Ok(Some(args.first().cloned()));
            }
            "memcmp" | "bcmp" => return self.compare_bytes(args, name == "memcmp", &call.ret, st).map(|v| Some(Some(v))),
            _ => {}
        }
        let Some(n) = name.strip_prefix("llvm.") else { return Ok(self.library_math(name, args).map(Some)) };
        // Drop the type suffix: `umax.i32` -> `umax`.
        let base: Vec<&str> = n
            .split('.')
            .take_while(|p| !(p.len() > 1 && matches!(p.as_bytes()[0], b'i' | b'p' | b'v' | b'f') && p.as_bytes()[1].is_ascii_digit()))
            .collect();
        let base = base.join(".");
        match base.as_str() {
            "memcpy" | "memmove" | "memcpy.inline" | "memset" | "memset.inline" if self.volatile_bytes(args, st)? => {
                return Ok(Some(None));
            }
            "memcpy" | "memmove" | "memcpy.inline" => {
                self.copy(args, base != "memmove", st)?;
                return Ok(Some(None));
            }
            "memset" | "memset.inline" => {
                self.set(args, st)?;
                return Ok(Some(None));
            }
            "lifetime.start" | "lifetime.end" => {
                if let Some(Val::Ptr(p)) = args.last()
                    && let [Target { base: Base::Object(id), .. }] = p.targets.as_slice()
                        && let Some(content) = st.objects.get_mut(id) {
                            match &mut content.data {
                                Data::Cells(cells) => *cells = std::rc::Rc::new(vec![Cell::undef(); cells.len()]),
                                Data::Bytes { init, .. } => *init = flags(false),
                            }
                        }
                return Ok(Some(None));
            }
            "assume" => {
                let Some(Val::Int(c, p)) = args.first() else { return Err("assume".into()) };
                st.path.push(&and(&c.bool(), &not(p)));
                return Ok(Some(None));
            }
            "expect" | "expect.with.probability" => return Ok(Some(args.first().cloned())),
            "threadlocal.address" => return Ok(Some(args.first().cloned())),
            "is.constant" => return Ok(Some(Some(Val::bool(ff())))),
            _ => {}
        }

        if args.iter().any(|a| matches!(a, Val::Agg(_))) {
            return self.vector_intrinsic(&base, call, args, st).map(Some);
        }
        let mut ints = vec![];
        let mut poison = ff();
        for a in args {
            let Val::Int(b, p) = a else { return Ok(None) };
            ints.push(b.bv());
            poison = or(&poison, p);
        }
        let Some(a) = ints.first() else { return Ok(None) };
        let w = a.get_size();
        if matches!(self.m.resolve(&call.args[0].0), Type::Float(_)) {
            return self.float_intrinsic(&base, call, &ints, &poison).map(|v| v.map(Some));
        }
        let zero = num(0, w);
        let flag = |i: usize| ints.get(i).is_some_and(|f| f.as_u64() == Some(1));
        let ret_width = match &call.ret {
            Type::Int(n) => *n,
            _ => w,
        };

        let one = match base.as_str() {
            "ctpop" => Some(Val::int((0..w).fold(zero.clone(), |s, i| {
                add(&s, &zext(&bv1(a, |a| a.extract(i, i)), w))
            }))),
            "ctlz" | "cttz" => {
                let mut r = num(w.into(), w.max(8));
                for i in 0..w {
                    let (bit_at, count) = if base == "ctlz" { (i, w - 1 - i) } else { (w - 1 - i, w - 1 - i) };
                    r = ite(&bit(a, bit_at), &num(count.into(), w.max(8)), &r);
                }
                let bad = if flag(1) { eq(a, &zero) } else { ff() };
                Some(Val::int(trunc(&r, w)).add_poison(&bad))
            }
            "bswap" | "bitreverse" => {
                let step = if base == "bswap" { 8 } else { 1 };
                let mut r: Option<BV> = None;
                for i in 0..w / step {
                    let part = bv1(a, |a| a.extract(i * step + step - 1, i * step));
                    r = Some(match r {
                        None => part,
                        Some(hi) => bv2(&hi, &part, |h, l| h.concat(l)),
                    });
                }
                r.map(Val::int)
            }
            "abs" => {
                let (min, _) = min_max(w);
                let bad = if flag(1) { eq(a, &min) } else { ff() };
                let neg = bv1(a, |a| a.bvneg());
                Some(Val::int(ite(&slt(a, &zero), &neg, a)).add_poison(&bad))
            }
            _ => None,
        };
        if let Some(v) = one {
            return Ok(Some(Some(v.add_poison(&poison))));
        }

        let Some(b) = ints.get(1) else { return Ok(None) };
        let sum = || add(a, b);
        let diff = || bv2(a, b, |a, b| a.bvsub(b));
        let pair = |r: BV, o: Bool| Val::Agg(vec![Val::int(r), Val::bool(o)]);
        // Where a signed result goes when it does not fit.
        let clamp = |negative: Bool| {
            let (min, max) = min_max(w);
            ite(&negative, &min, &max)
        };
        let r = match base.as_str() {
            "umax" => Val::int(ite(&ult(a, b), b, a)),
            "umin" => Val::int(ite(&ult(a, b), a, b)),
            "smax" => Val::int(ite(&slt(a, b), b, a)),
            "smin" => Val::int(ite(&slt(a, b), a, b)),
            "uadd.with.overflow" => pair(sum(), ult(&sum(), a)),
            "usub.with.overflow" => pair(diff(), ult(a, b)),
            "umul.with.overflow" => pair(self.product(a, b), self.product_overflows(a, b, false)),
            "sadd.with.overflow" => pair(sum(), signed_add_overflows(a, b)),
            "ssub.with.overflow" => pair(diff(), signed_sub_overflows(a, b)),
            "smul.with.overflow" => pair(self.product(a, b), self.product_overflows(a, b, true)),
            "uadd.sat" => Val::int(ite(&ult(&sum(), a), &ones(w), &sum())),
            "usub.sat" => Val::int(ite(&ult(a, b), &zero, &diff())),
            "sadd.sat" => Val::int(ite(&signed_add_overflows(a, b), &clamp(slt(a, &zero)), &sum())),
            "ssub.sat" => Val::int(ite(&signed_sub_overflows(a, b), &clamp(slt(a, &zero)), &diff())),
            "ushl.sat" | "sshl.sat" => {
                let r = bv2(a, b, |a, b| a.bvshl(b));
                let too_far = not(&ult(b, &num(w.into(), w)));
                if base == "ushl.sat" {
                    let back = bv2(&r, b, |a, b| a.bvlshr(b));
                    Val::int(ite(&eq(&back, a), &r, &ones(w))).add_poison(&too_far)
                } else {
                    let back = bv2(&r, b, |a, b| a.bvashr(b));
                    Val::int(ite(&eq(&back, a), &r, &clamp(slt(a, &zero)))).add_poison(&too_far)
                }
            }
            "scmp" | "ucmp" => {
                let (lt, gt) = if base == "scmp" { (Pred::Slt, Pred::Sgt) } else { (Pred::Ult, Pred::Ugt) };
                let (x, y) = (Bits::V(a.clone()), Bits::V(b.clone()));
                let r = ite(&compare(gt, &x, &y), &num(1, ret_width), &num(0, ret_width));
                Val::int(ite(&compare(lt, &x, &y), &ones(ret_width), &r))
            }
            "fshl" | "fshr" => {
                let Some(c) = ints.get(2) else { return Ok(None) };
                let by = zext(&bv2(c, &num(w.into(), w), |a, b| a.bvurem(b)), 2 * w);
                let both = bv2(a, b, |a, b| a.concat(b));
                if base == "fshl" {
                    let s = bv2(&both, &by, |a, b| a.bvshl(b));
                    Val::int(bv1(&s, |s| s.extract(2 * w - 1, w)))
                } else {
                    Val::int(trunc(&bv2(&both, &by, |a, b| a.bvlshr(b)), w))
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(Some(r.add_poison(&poison))))
    }

    fn library_math(&mut self, name: &str, args: &[Val]) -> Option<Val> {
        let mut bits = vec![];
        let mut poison = ff();
        for a in args {
            let Val::Int(b, p) = a else { return None };
            bits.push(b.bv());
            poison = or(&poison, p);
        }
        self.math(name, &bits, false).map(|v| Val::int(v).add_poison(&poison))
    }

    fn float_intrinsic(&mut self, base: &str, call: &Call, args: &[BV], poison: &Bool) -> Res<Option<Val>> {
        let to = match self.m.resolve(&call.ret) {
            Type::Int(w) => *w,
            _ => 0,
        };
        let v = match base {
            "fptosi.sat" | "fptoui.sat" => Some(self.saturating_to_integer(&args[0], base == "fptosi.sat", to)),
            "is.fpclass" => {
                let mask = args.get(1).and_then(|m| m.as_u64()).ok_or("float class")?;
                return Ok(Some(Val::bool(self.float_class(&args[0], mask)).add_poison(poison)));
            }
            _ => self.math(base, args, call.fast.nsz),
        };
        let Some(v) = v else { return Ok(None) };
        let bad = if to == 0 {
            let fast = Fast { nsz: call.fast.nsz && !base.contains("min") && !base.contains("max"), ..call.fast };
            let mut values: Vec<&BV> = args.iter().collect();
            values.push(&v);
            self.fast_poison(&fast, &values)?
        } else {
            ff()
        };
        Ok(Some(Val::int(v).add_poison(&or(poison, &bad))))
    }

    /// Splits off lengths too large to unroll. Returns the length and how many
    /// bytes have to be considered.
    fn length(&mut self, v: Option<&Val>, st: &mut State) -> Res<(BV, u64)> {
        let Some(Val::Int(b, p)) = v else { return Err("length of a memory operation".into()) };
        st.path.push(&not(p));
        let n = zext(&b.bv(), 64);
        if let Some(k) = n.as_u64() {
            if k > 1 << 14 {
                return Err(format!("memory operation on {k} bytes"));
            }
            return Ok((n, k));
        }
        let max = (u64::from(self.setup.unwind) * BYTES_PER_ITERATION).min(1 << 9);
        let fits = ule(&n, &u64c(max));
        self.bounds = or(&self.bounds, &and(&st.path.cond(), &not(&fits)));
        st.path.push(&fits);
        Ok((n, max))
    }

    /// The length, if it varies and this run summarises such operations.
    fn open_length(&mut self, v: Option<&Val>, st: &mut State) -> Option<BV> {
        let Some(Val::Int(b, p)) = v else { return None };
        self.setup.summarize?;
        let n = zext(&b.bv(), 64);
        if n.as_u64().is_some() {
            return None;
        }
        st.path.push(&not(p));
        Some(n)
    }

    /// The memory a pointer leads into, as a whole, and the position in it. Only
    /// continues where all `n` bytes may be accessed.
    fn region(&mut self, p: &Ptr, n: &BV, st: &mut State, write: bool) -> Res<((Array, Array), BV)> {
        let [t] = p.targets.as_slice() else { return Err("memory operation on one of several objects".into()) };
        st.path.push(&not(&p.poison));
        Ok(match t.base {
            Base::Caller(param) => {
                if st.caller_poison.is_some() || st.freed.is_some() {
                    return Err("memory operation of variable length here".into());
                }
                self.effects = true;
                self.outside = true;
                st.path.push(&or(&eq(n, &u64c(0)), &uf_bool("valid range", &[&t.off, n])));
                self.accesses.push(Access { cond: st.path.cond(), param, addr: t.off.clone(), size: 0, long: Some(n.clone()), write });
                ((st.caller.clone(), flags(true)), t.off.clone())
            }
            Base::Object(id) => {
                if write {
                    self.changes(id)?;
                }
                let o = &self.objects[id as usize];
                match st.content(id, &self.objects) {
                    Some(Content { data: Data::Bytes { data, init }, live }) if !(write && o.kind == Kind::Constant) => {
                        st.path.push(&and(&live, &within(&t.off, n, &o.size)));
                        ((data, init), t.off.clone())
                    }
                    _ => return Err("memory operation of variable length on a small object".into()),
                }
            }
        })
    }

    fn replace(&mut self, p: &Ptr, new: Array, init: Array, st: &mut State) {
        match p.targets[0].base {
            Base::Caller(_) => st.caller = new,
            Base::Object(id) => {
                let live = st.content(id, &self.objects).map_or_else(tt, |c| c.live);
                st.objects.insert(id, Content { data: Data::Bytes { data: new, init }, live });
            }
        }
    }

    fn pointers(args: &[Val]) -> Res<(&Ptr, Option<&Ptr>)> {
        let get = |i: usize| match args.get(i) {
            Some(Val::Ptr(p)) => Some(&**p),
            _ => None,
        };
        Ok((get(0).ok_or("memory operation without a pointer")?, get(1)))
    }

    pub fn at(p: &Ptr, k: u64) -> Ptr {
        let targets = p.targets.iter().map(|t| Target { off: add(&t.off, &u64c(k)), ..t.clone() }).collect();
        Ptr { targets, poison: p.poison.clone() }
    }

    /// Whether a memory operation was dealt with as a volatile one.
    fn volatile_bytes(&mut self, args: &[Val], st: &mut State) -> Res<bool> {
        let Some(Val::Int(marked, _)) = args.get(3) else { return Ok(false) };
        let (dst, src) = Self::pointers(args)?;
        let watched = self.contested(dst) || src.is_some_and(|s| self.contested(s));
        if is_false(&marked.bool()) || !watched {
            return Ok(false);
        }
        let n = if let Some(Val::Int(n, _)) = args.get(2) { n.bv().as_u64() } else { None };
        let n = n.filter(|n| *n <= 512).ok_or("volatile access of this size")?;
        let ty = Type::Array(Box::new(Type::Int(8)), n);
        // How many instructions it takes is up to the compiler.
        self.nondet_used = true;
        let v = match (src, args.get(1)) {
            (Some(s), _) => {
                let cells = self.read_cells(st, s, n, 1, &tt())?;
                match self.volatile(s, &ty, None, st)? {
                    Some(v) => v,
                    None => self.decode(&ty, &cells, false)?,
                }
            }
            (_, Some(Val::Int(b, p))) => Val::Agg(vec![Val::int(trunc(&b.bv(), 8)).add_poison(p); n as usize]),
            _ => return Err("volatile access".into()),
        };
        self.volatile(dst, &ty, Some(&v), st)?;
        let cells = self.encode(&ty, &v)?;
        self.write_cells(st, dst, &cells, 1, &tt())?;
        Ok(true)
    }

    /// `memcpy` requires its operands to be the same or not to touch.
    fn keep_apart(dst: &Ptr, src: &Ptr, n: &BV, st: &mut State) {
        for d in &dst.targets {
            for s in &src.targets {
                let related = matches!((d.base, s.base), (Base::Caller(_), Base::Caller(_))) || d.base == s.base;
                if related {
                    let apart = or(&ule(&add(&d.off, n), &s.off), &ule(&add(&s.off, n), &d.off));
                    let fine = or(&eq(&d.off, &s.off), &or(&apart, &eq(n, &u64c(0))));
                    st.path.push(&implies(&and(&d.cond, &s.cond), &fine));
                }
            }
        }
    }

    fn copy(&mut self, args: &[Val], no_overlap: bool, st: &mut State) -> Res<()> {
        let (dst, src) = Self::pointers(args)?;
        let src = src.ok_or("copy without a source")?;
        if let Some(n) = self.open_length(args.get(2), st) {
            if no_overlap {
                Self::keep_apart(dst, src, &n, st);
            }
            let (from, soff) = self.region(src, &n, st, false)?;
            let (to, doff) = self.region(dst, &n, st, true)?;
            let all: [&dyn Ast; 5] = [&to.0, &doff, &from.0, &soff, &n];
            let flags: [&dyn Ast; 5] = [&to.1, &doff, &from.1, &soff, &n];
            let new = uf("copied bytes", &all, &bytes_sort()).as_array().unwrap();
            let init = uf("copied flags", &flags, &flags_sort()).as_array().unwrap();
            self.replace(dst, new, init, st);
            return Ok(());
        }
        let (n, max) = self.length(args.get(2), st)?;
        if max == 0 {
            return Ok(());
        }
        if no_overlap {
            Self::keep_apart(dst, src, &n, st);
        }
        if is_num(&n) {
            let cells = self.read_cells(st, src, max, 1, &tt())?;
            return self.write_cells(st, dst, &cells, 1, &tt());
        }
        // Read everything before writing, so overlapping moves are right.
        let mut cells = vec![];
        for k in 0..max {
            let guard = ult(&u64c(k), &n);
            cells.push((guard.clone(), self.read_cells(st, &Self::at(src, k), 1, 1, &guard)?));
        }
        for (k, (guard, c)) in cells.iter().enumerate() {
            self.write_cells(st, &Self::at(dst, k as u64), c, 1, guard)?;
        }
        Ok(())
    }

    fn set(&mut self, args: &[Val], st: &mut State) -> Res<()> {
        let (dst, _) = Self::pointers(args)?;
        let Some(Val::Int(v, p)) = args.get(1) else { return Err("memset value".into()) };
        if let Some(n) = self.open_length(args.get(2), st) {
            st.path.push(&not(p));
            let (to, off) = self.region(dst, &n, st, true)?;
            let byte = trunc(&v.bv(), 8);
            let new = uf("set bytes", &[&to.0, &off, &byte, &n], &bytes_sort()).as_array().unwrap();
            let init = uf("set flags", &[&to.1, &off, &n], &flags_sort()).as_array().unwrap();
            self.replace(dst, new, init, st);
            return Ok(());
        }
        let byte = Cell::Byte { v: trunc(&v.bv(), 8), poison: p.clone(), undef: ff() };
        let (n, max) = self.length(args.get(2), st)?;
        if max == 0 {
            return Ok(());
        }
        if is_num(&n) {
            return self.write_cells(st, dst, &vec![byte; max as usize], 1, &tt());
        }
        for k in 0..max {
            let guard = ult(&u64c(k), &n);
            self.write_cells(st, &Self::at(dst, k), std::slice::from_ref(&byte), 1, &guard)?;
        }
        Ok(())
    }

    /// Only the sign of the result is specified, so its value is left open.
    fn compare_bytes(&mut self, args: &[Val], ordered: bool, ret: &Type, st: &mut State) -> Res<Val> {
        let (a, b) = Self::pointers(args)?;
        let b = b.ok_or("comparison without a second pointer")?;
        let Type::Int(w) = ret else { return Err("comparison result type".into()) };
        if let Some(n) = self.open_length(args.get(2), st) {
            let (x, i) = self.region(a, &n, st, false)?;
            let (y, j) = self.region(b, &n, st, false)?;
            let of: [&dyn Ast; 5] = [&x.0, &i, &y.0, &j, &n];
            let r = uf_bv("compared bytes", &of, *w);
            if ordered {
                return Ok(Val::int(r));
            }
            // `bcmp` agrees with `memcmp` on what is equal, and on nothing else.
            let (zero, other) = (num(0, *w), uf_bv("differing bytes", &of, *w));
            self.axioms.push(eq_bool(&eq(&r, &zero), &eq(&other, &zero)));
            return Ok(Val::int(other));
        }
        let (n, max) = self.length(args.get(2), st)?;
        let mut steps = vec![];
        for k in 0..max {
            let guard = ult(&u64c(k), &n);
            let x = self.read_cells(st, &Self::at(a, k), 1, 1, &guard)?;
            let y = self.read_cells(st, &Self::at(b, k), 1, 1, &guard)?;
            let (x, p) = self.plain_byte(&x[0])?;
            let (y, q) = self.plain_byte(&y[0])?;
            st.path.push(&implies(&guard, &not(&or(&p, &q))));
            steps.push((guard, x, y));
        }
        let (mut same, mut less) = (tt(), ff());
        for (guard, x, y) in steps.iter().rev() {
            let differ = and(guard, &not(&eq(x, y)));
            same = and(&not(&differ), &same);
            less = ite_bool(&differ, &ult(x, y), &less);
        }
        let zero = num(0, *w);
        let r = self.nondet(*w);
        self.axioms.push(eq_bool(&same, &eq(&r, &zero)));
        if ordered {
            self.axioms.push(implies(&not(&same), &eq_bool(&less, &slt(&r, &zero))));
        }
        return Ok(Val::int(r));

        fn eq_bool(a: &Bool, b: &Bool) -> Bool {
            and(&implies(a, b), &implies(b, a))
        }
    }
}
