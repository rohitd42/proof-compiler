//! Vectors, as lists of lanes. Whatever works on one lane works on all of them.

use crate::exec::{Exec, Res};
use crate::ir::{Call, FBin, Type};
use crate::memory::*;
use crate::sym::*;
use z3::ast::{BV, Bool};

/// Applies `f` to matching lanes, or to the values themselves if they have none.
pub fn zip(a: &Val, b: &Val, f: &mut dyn FnMut(&Val, &Val) -> Res<Val>) -> Res<Val> {
    match (a, b) {
        (Val::Agg(x), Val::Agg(y)) if x.len() == y.len() => x.iter().zip(y).map(|(x, y)| zip(x, y, f)).collect::<Res<_>>().map(Val::Agg),
        _ => f(a, b),
    }
}

pub fn map(a: &Val, f: &mut dyn FnMut(&Val) -> Res<Val>) -> Res<Val> {
    match a {
        Val::Agg(x) => x.iter().map(|x| map(x, f)).collect::<Res<_>>().map(Val::Agg),
        _ => f(a),
    }
}

/// The type of one lane.
pub fn lane(ty: &Type) -> &Type {
    match ty {
        Type::Vector(t, _) => t,
        t => t,
    }
}

impl Exec<'_> {
    /// Chooses lane by lane when the condition is a vector.
    pub fn select(&mut self, c: &Val, a: &Val, b: &Val) -> Res<Val> {
        match (c, a, b) {
            (Val::Int(c, p), ..) => Ok(Val::ite(&c.bool(), a, b)?.add_poison(p)),
            (Val::Agg(c), Val::Agg(a), Val::Agg(b)) if c.len() == a.len() && a.len() == b.len() => {
                c.iter().zip(a.iter().zip(b)).map(|(c, (a, b))| self.select(c, a, b)).collect::<Res<_>>().map(Val::Agg)
            }
            _ => Err("select on these types".into()),
        }
    }

    /// The bits of a number or vector, first lane lowest, with the lanes' poison.
    fn flat(&mut self, v: &Val) -> Res<(BV, Vec<(u32, Bool)>)> {
        let lanes = match v {
            Val::Agg(vs) => vs.clone(),
            v => vec![v.clone()],
        };
        let mut all: Option<BV> = None;
        let mut poison = vec![];
        for l in &lanes {
            let (b, p) = match l {
                Val::Int(b, p) => (b.bv(), p.clone()),
                _ => return Err("reinterpreting pointers".into()),
            };
            poison.push((b.get_size(), p));
            all = Some(match all {
                None => b,
                Some(low) => bv2(&b, &low, |h, l| h.concat(l)),
            });
        }
        Ok((all.ok_or("empty vector")?, poison))
    }

    /// Reads the same bits as another type.
    pub fn reinterpret(&mut self, v: &Val, to: &Type) -> Res<Val> {
        let (bits, poison) = self.flat(v)?;
        let (t, n, lanes) = match to {
            Type::Vector(t, n) => (self.m.resolve(t).clone(), *n as u32, true),
            t => (t.clone(), 1, false),
        };
        let w = self.m.bits(&t)? as u32;
        if t == Type::Ptr || w * n != bits.get_size() {
            return Err(format!("reinterpreting a value as {to}"));
        }
        let mut out = vec![];
        for i in 0..n {
            let (lo, hi) = (i * w, i * w + w);
            let mut at = 0;
            let mut bad = ff();
            for (size, p) in &poison {
                if at < hi && lo < at + size {
                    bad = or(&bad, p);
                }
                at += size;
            }
            out.push(Val::int(bv1(&bits, |b| b.extract(hi - 1, lo))).add_poison(&bad));
        }
        Ok(if lanes { Val::Agg(out) } else { out.pop().unwrap() })
    }

    pub fn extract_element(&mut self, v: &Val, i: &Val) -> Res<Val> {
        let (Val::Agg(vs), Val::Int(i, p)) = (v, i) else { return Err("lane of a scalar".into()) };
        let i = zext(&i.bv(), 64);
        let mut out = vs.first().cloned().ok_or("empty vector")?;
        for (k, v) in vs.iter().enumerate().skip(1) {
            out = Val::ite(&eq(&i, &u64c(k as u64)), v, &out)?;
        }
        let beyond = not(&ult(&i, &u64c(vs.len() as u64)));
        Ok(out.add_poison(&or(p, &beyond)))
    }

    pub fn insert_element(&mut self, v: &Val, e: &Val, i: &Val) -> Res<Val> {
        let (Val::Agg(vs), Val::Int(i, p)) = (v, i) else { return Err("lane of a scalar".into()) };
        let i = zext(&i.bv(), 64);
        let beyond = not(&ult(&i, &u64c(vs.len() as u64)));
        let lanes = vs.iter().enumerate().map(|(k, v)| Val::ite(&eq(&i, &u64c(k as u64)), e, v));
        Ok(Val::Agg(lanes.collect::<Result<_, _>>()?).add_poison(&or(p, &beyond)))
    }

    /// `mask` holds lane numbers of both vectors in a row; an undefined one gives
    /// a poisoned lane.
    pub fn shuffle(&mut self, a: &Val, b: &Val, mask: &[Option<usize>]) -> Res<Val> {
        let (Val::Agg(x), Val::Agg(y)) = (a, b) else { return Err("shuffle of scalars".into()) };
        let from: Vec<&Val> = x.iter().chain(y).collect();
        let pick = |m: &Option<usize>| match m {
            Some(i) => from.get(*i).map(|v| (*v).clone()).ok_or("shuffle out of range"),
            None => Ok(from[0].add_poison(&tt())),
        };
        Ok(Val::Agg(mask.iter().map(pick).collect::<Result<_, _>>()?))
    }

    /// Intrinsics whose arguments include vectors.
    pub fn vector_intrinsic(&mut self, name: &str, call: &Call, args: &[Val], st: &mut State) -> Res<Option<Val>> {
        if let Some(how) = name.strip_prefix("vector.reduce.") {
            return self.reduce(how, call, args, st).map(Some);
        }
        if let "masked.load" | "masked.store" = name {
            return self.masked(name, call, args, st);
        }
        // Everything else works lane by lane; scalar arguments go to every lane.
        let lanes = args.iter().filter_map(|a| if let Val::Agg(v) = a { Some(v.len()) } else { None }).max().unwrap_or(0);
        let one = Call {
            ret: match self.m.resolve(&call.ret) {
                Type::Struct { fields, packed } => Type::Struct { fields: fields.iter().map(|t| lane(self.m.resolve(t)).clone()).collect(), packed: *packed },
                t => lane(t).clone(),
            },
            args: call.args.iter().map(|(t, a, v)| (lane(self.m.resolve(t)).clone(), a.clone(), v.clone())).collect(),
            ..call.clone()
        };
        let mut out = vec![];
        for k in 0..lanes {
            let args: Vec<Val> = args.iter().map(|a| if let Val::Agg(v) = a { v[k].clone() } else { a.clone() }).collect();
            match self.intrinsic(&format!("llvm.{name}"), &one, &args, st)? {
                Some(Some(v)) => out.push(v),
                _ => return Err(format!("intrinsic {name} on vectors")),
            }
        }
        // Lanes of pairs, as from `umul.with.overflow`, become a pair of vectors.
        if let Type::Struct { fields, .. } = &one.ret {
            let column = |i: usize| out.iter().map(|v| if let Val::Agg(f) = v { f[i].clone() } else { v.clone() }).collect();
            return Ok(Some(Val::Agg((0..fields.len()).map(|i| Val::Agg(column(i))).collect())));
        }
        Ok(Some(Val::Agg(out)))
    }

    fn reduce(&mut self, how: &str, call: &Call, args: &[Val], st: &mut State) -> Res<Val> {
        let refuse = || format!("intrinsic vector.reduce.{how}");
        let mut all = args.iter();
        // Ordered float sums start from a given value.
        let start = if let "fadd" | "fmul" = how { all.next().cloned() } else { None };
        let Some(Val::Agg(lanes)) = all.next() else { return Err(refuse()) };
        if start.is_some() && (call.fast.loose || call.fast.nsz) {
            return Err("fast-math reduction".into());
        }
        let mut items = start.iter().chain(lanes);
        let mut acc = items.next().cloned().ok_or_else(refuse)?;
        for v in items {
            let (Val::Int(x, p), Val::Int(y, q)) = (&acc, v) else { return Err(refuse()) };
            let bad = or(p, q);
            let (a, b) = (x.bv(), y.bv());
            let r = match how {
                "add" => add(&a, &b),
                "mul" => bv2(&a, &b, |a, b| a.bvmul(b)),
                "and" => bv2(&a, &b, |a, b| a.bvand(b)),
                "or" => bv2(&a, &b, |a, b| a.bvor(b)),
                "xor" => bv2(&a, &b, |a, b| a.bvxor(b)),
                "fadd" => self.float_binary(FBin::Add, &a, &b),
                "fmul" => self.float_binary(FBin::Mul, &a, &b),
                "smax" | "smin" | "umax" | "umin" | "fmax" | "fmin" | "fmaximum" | "fminimum" => {
                    let one = match how {
                        "fmax" => "maxnum",
                        "fmin" => "minnum",
                        "fmaximum" => "maximum",
                        "fminimum" => "minimum",
                        h => h,
                    };
                    let ty = call.ret.clone();
                    let mut c = call.clone();
                    c.args = vec![(ty.clone(), Default::default(), crate::ir::Value::Zero), (ty, Default::default(), crate::ir::Value::Zero)];
                    match self.intrinsic(&format!("llvm.{one}"), &c, &[acc.clone(), v.clone()], st)? {
                        Some(Some(v)) => {
                            acc = v;
                            continue;
                        }
                        _ => return Err(refuse()),
                    }
                }
                _ => return Err(refuse()),
            };
            acc = Val::int(r).add_poison(&bad);
        }
        Ok(acc)
    }

    /// Loads or stores only the lanes whose mask bit is set.
    fn masked(&mut self, name: &str, call: &Call, args: &[Val], st: &mut State) -> Res<Option<Val>> {
        let load = name == "masked.load";
        let ty = if load { call.ret.clone() } else { call.args[0].0.clone() };
        let Type::Vector(t, _) = self.m.resolve(&ty).clone() else { return Err(name.into()) };
        let at = usize::from(!load);
        // Older LLVM passes the alignment as an argument, newer as an attribute.
        let (Some(Val::Ptr(p)), Some(Val::Agg(mask))) = (args.get(at), args[at + 1..].iter().find(|a| matches!(a, Val::Agg(_)))) else { return Err(name.into()) };
        let Val::Agg(values) = (if load { args.last() } else { args.first() }).ok_or("arguments")? else { return Err(name.into()) };
        let n = self.m.store_size(&t)?;
        let mut out = vec![];
        for (k, (m, v)) in mask.iter().zip(values).enumerate() {
            let Val::Int(m, bad) = m else { return Err(name.into()) };
            st.path.push(&not(bad));
            let p = Self::at(p, k as u64 * n);
            if load {
                let cells = self.read_cells(st, &p, n, 1, &m.bool())?;
                let got = self.decode(&t, &cells, false)?;
                out.push(Val::ite(&m.bool(), &got, v)?);
            } else {
                let cells = self.encode(&t, v)?;
                self.write_cells(st, &p, &cells, 1, &m.bool())?;
            }
        }
        Ok(Some(Val::Agg(out)))
    }
}
