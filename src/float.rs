//! IEEE 754 arithmetic on bit patterns.
//!
//! Values stay plain bit vectors. Comparisons, sign changes and min/max are exact
//! bit operations. Rounding arithmetic has two readings: `exact`, which the solver
//! works out bit by bit, and otherwise "some function of the operands", which is
//! much faster and enough whenever both sides compute the same thing.

use crate::exec::{Exec, Res};
use crate::ir::{FBin, FPred, Fast};
use crate::sym::*;
use std::collections::HashMap;
use z3::ast::{Ast, BV, Bool, Float, RoundingMode};
use z3::{Context, Sort};

#[derive(Default)]
pub struct Floats {
    pub exact: bool,
    /// Rounding arithmetic was needed, so the two readings differ.
    pub used: bool,
    /// Results as numbers, so chained operations skip a trip through bits.
    known: HashMap<BV, Float>,
}

impl Floats {
    pub fn new(exact: bool) -> Floats {
        Floats { exact, ..Floats::default() }
    }
}

fn bits(n: u64, w: u32) -> BV {
    BV::from_u64(n, w)
}

/// Exponent width of a format.
fn exponent(w: u32) -> u32 {
    match w {
        16 => 5,
        32 => 8,
        _ => 11,
    }
}

fn sort(w: u32) -> Sort {
    Sort::float(exponent(w), w - exponent(w))
}

fn inf_bits(w: u32) -> u64 {
    ((1 << exponent(w)) - 1) << (w - 1 - exponent(w))
}

fn sign_bit(w: u32) -> BV {
    bits(1 << (w - 1), w)
}

pub fn is_nan(v: &BV) -> Bool {
    let w = v.get_size();
    ult(&bits(inf_bits(w), w), &abs(v))
}

fn is_inf(v: &BV) -> Bool {
    eq(&abs(v), &bits(inf_bits(v.get_size()), v.get_size()))
}

pub fn abs(v: &BV) -> BV {
    let w = v.get_size();
    bv2(v, &bits((1 << (w - 1)) - 1, w), |a, b| a.bvand(b))
}

pub fn neg(v: &BV) -> BV {
    bv2(v, &sign_bit(v.get_size()), |a, b| a.bvxor(b))
}

fn negative(v: &BV) -> Bool {
    let w = v.get_size();
    eq(&bv1(v, |v| v.extract(w - 1, w - 1)), &bits(1, 1))
}

fn nan(w: u32) -> BV {
    bits(inf_bits(w) | 1 << (w - 2 - exponent(w)), w)
}

/// Same number, or both not a number.
pub fn same(a: &BV, b: &BV) -> Bool {
    or(&eq(a, b), &and(&is_nan(a), &is_nan(b)))
}

/// `a < b` for operands that are not NaN; `-0` counts as below `+0` if asked.
fn less(a: &BV, b: &BV, split_zeros: bool) -> Bool {
    let (na, nb) = (negative(a), negative(b));
    let r = ite_bool(&na, &ite_bool(&nb, &ult(b, a), &tt()), &ite_bool(&nb, &ff(), &ult(a, b)));
    if split_zeros {
        return r;
    }
    let zero = bits(0, a.get_size());
    and(&r, &not(&and(&eq(&abs(a), &zero), &eq(&abs(b), &zero))))
}

pub fn compare(p: FPred, a: &BV, b: &BV) -> Bool {
    let unordered = or(&is_nan(a), &is_nan(b));
    let (lt, gt) = (less(a, b, false), less(b, a, false));
    let equal = and(&not(&lt), &not(&gt));
    let pick = |on: bool, c: &Bool| if on { c.clone() } else { ff() };
    let ordered = or(&pick(p.less, &lt), &or(&pick(p.equal, &equal), &pick(p.greater, &gt)));
    ite_bool(&unordered, &Bool::from_bool(p.unordered), &ordered)
}

/// A `double` constant in the format of another type.
pub fn constant_bits(double: u64, w: u32) -> BV {
    match w {
        64 => bits(double, 64),
        32 => bits((f64::from_bits(double) as f32).to_bits().into(), 32),
        _ => to_bits(&number(&bits(double, 64)).to_fp_with_rounding_mode(&nearest(), &sort(w)), w).simplify(),
    }
}

fn nearest() -> RoundingMode {
    RoundingMode::round_nearest_ties_to_even()
}

fn number(v: &BV) -> Float {
    let ctx = Context::thread_local();
    // SAFETY: the context is the one `v` and the sort were made in.
    unsafe {
        let raw = z3_sys::Z3_mk_fpa_to_fp_bv(ctx.get_z3_context(), v.get_z3_ast(), sort(v.get_size()).get_z3_sort());
        Float::wrap(&ctx, raw.expect("float from bits"))
    }
}

fn from_integer(v: &BV, signed: bool, w: u32) -> Float {
    let ctx = Context::thread_local();
    let make = if signed { z3_sys::Z3_mk_fpa_to_fp_signed } else { z3_sys::Z3_mk_fpa_to_fp_unsigned };
    // SAFETY: as above.
    unsafe {
        let raw = make(ctx.get_z3_context(), nearest().get_z3_ast(), v.get_z3_ast(), sort(w).get_z3_sort());
        Float::wrap(&ctx, raw.expect("float from integer"))
    }
}

fn to_bits(f: &Float, w: u32) -> BV {
    f.is_nan().ite(&nan(w), &f.to_ieee_bv())
}

fn power(exp: u32, negative: bool, w: u32) -> Float {
    let v = 2f64.powi(exp as i32) * if negative { -1.0 } else { 1.0 };
    number(&bits(v.to_bits(), 64)).to_fp_with_rounding_mode(&nearest(), &sort(w))
}

/// Functions the C library and LLVM compute with an unspecified last bit.
const APPROXIMATE: [&str; 28] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "exp", "exp2", "exp10",
    "expm1", "log", "log2", "log10", "log1p", "cbrt", "erf", "erfc", "tgamma", "atan2", "pow", "hypot", "fmod",
];

impl Exec<'_> {
    fn as_number(&self, v: &BV) -> Float {
        self.floats.known.get(v).cloned().unwrap_or_else(|| number(v))
    }

    fn rounded(&mut self, name: &str, symmetric: bool, args: &[BV], w: u32, exact: impl Fn(&[Float]) -> Float) -> BV {
        let constant = args.iter().all(is_num);
        if constant || self.floats.exact {
            let r = exact(&args.iter().map(|a| self.as_number(a)).collect::<Vec<_>>());
            let v = to_bits(&r, w);
            if constant {
                return v.simplify();
            }
            self.floats.used = true;
            self.floats.known.insert(v.clone(), r);
            return v;
        }
        self.floats.used = true;
        self.some_function(name, symmetric, args, w)
    }

    /// An unknown function of the operands, the same on both sides.
    fn some_function(&self, name: &str, symmetric: bool, args: &[BV], w: u32) -> BV {
        let apply = |args: &[&BV]| {
            let args: Vec<&dyn Ast> = args.iter().map(|a| *a as &dyn Ast).collect();
            uf(&format!("float {name}"), &args, &Sort::bitvector(w)).as_bv().unwrap()
        };
        let mut order: Vec<&BV> = args.iter().collect();
        let plain = apply(&order);
        if !symmetric || args[0] == args[1] {
            return plain;
        }
        order.swap(0, 1);
        ite(&ule(&args[0], &args[1]), &plain, &apply(&order))
    }

    pub fn float_binary(&mut self, op: FBin, a: &BV, b: &BV) -> BV {
        let w = a.get_size();
        match op {
            FBin::Add => self.rounded("add", true, &[a.clone(), b.clone()], w, |x| x[0].add_with_rounding_mode(x[1].clone(), &nearest())),
            FBin::Sub => self.float_binary(FBin::Add, a, &neg(b)),
            FBin::Mul => self.rounded("mul", true, &[a.clone(), b.clone()], w, |x| x[0].mul_with_rounding_mode(x[1].clone(), &nearest())),
            FBin::Div => self.rounded("div", false, &[a.clone(), b.clone()], w, |x| x[0].div_with_rounding_mode(x[1].clone(), &nearest())),
            FBin::Rem => self.approximate("fmod", &[a.clone(), b.clone()]),
        }
    }

    fn approximate(&mut self, name: &str, args: &[BV]) -> BV {
        self.floats.used = true;
        // One side may have been computed by its compiler already, so a difference
        // seen by the solver is only a suspicion.
        self.nondet_used = true;
        self.some_function(name, false, args, args[0].get_size())
    }

    pub fn float_resize(&mut self, a: &BV, w: u32) -> BV {
        self.rounded("resize", false, std::slice::from_ref(a), w, |x| x[0].to_fp_with_rounding_mode(&nearest(), &sort(w)))
    }

    pub fn integer_to_float(&mut self, a: &BV, signed: bool, w: u32) -> BV {
        if is_num(a) || self.floats.exact {
            let r = from_integer(a, signed, w);
            let v = to_bits(&r, w);
            if is_num(a) {
                return v.simplify();
            }
            self.floats.used = true;
            self.floats.known.insert(v.clone(), r);
            return v;
        }
        self.floats.used = true;
        self.some_function(if signed { "from signed" } else { "from unsigned" }, false, std::slice::from_ref(a), w)
    }

    /// The value rounded towards zero, and whether it fits.
    pub fn float_to_integer(&mut self, a: &BV, signed: bool, w: u32) -> (BV, Bool) {
        if !is_num(a) && !self.floats.exact {
            self.floats.used = true;
            let kind = if signed { "signed" } else { "unsigned" };
            let a = std::slice::from_ref(a);
            let fits = self.some_function(&format!("fits {kind} {w}"), false, a, 1);
            return (self.some_function(&format!("to {kind}"), false, a, w), eq(&fits, &bits(1, 1)));
        }
        let zero = RoundingMode::round_towards_zero();
        let x = self.as_number(a);
        let r = x.round_to_integral_with_rounding_mode(&zero);
        let from = a.get_size();
        let (low, high) = if signed { (power(w - 1, true, from), power(w - 1, false, from)) } else { (power(0, false, from), power(w, false, from)) };
        let low_ok = if signed { r.ge(low) } else { Bool::or(&[r.is_zero(), r.ge(low)]) };
        let fits = Bool::and(&[&not(&is_nan(a)), &low_ok, &r.lt(high)]);
        let v = if signed { x.to_sbv_with_rounding_mode(&zero, w) } else { x.to_ubv_with_rounding_mode(&zero, w) };
        if is_num(a) {
            let fits = fits.simplify();
            return (if is_true(&fits) { v.simplify() } else { bits(0, w) }, fits);
        }
        self.floats.used = true;
        (v, fits)
    }

    pub fn saturating_to_integer(&mut self, a: &BV, signed: bool, w: u32) -> BV {
        let (v, fits) = self.float_to_integer(a, signed, w);
        let zero = constant("0", w).unwrap();
        let ones = bv1(&zero, |z| z.bvnot());
        let (min, max) = if signed {
            let max = bv2(&ones, &constant("1", w).unwrap(), |a, b| a.bvlshr(b));
            (bv1(&max, |m| m.bvnot()), max)
        } else {
            (zero.clone(), ones)
        };
        let clamped = ite(&is_nan(a), &zero, &ite(&negative(a), &min, &max));
        ite(&fits, &v, &clamped)
    }

    /// Poison caused by breaking a fast-math promise.
    pub fn fast_poison(&self, f: &Fast, values: &[&BV]) -> Res<Bool> {
        if f.loose {
            return Err("fast-math arithmetic".into());
        }
        let mut bad = ff();
        for v in values {
            if f.nnan {
                bad = or(&bad, &is_nan(v));
            }
            if f.ninf {
                bad = or(&bad, &is_inf(v));
            }
        }
        Ok(bad)
    }

    /// Math functions, under their C or LLVM name. `None` if it is not one.
    pub fn math(&mut self, name: &str, args: &[BV]) -> Option<BV> {
        let a = args.first()?;
        let w = a.get_size();
        if !matches!(w, 16 | 32 | 64) {
            return None;
        }
        // C spells the single-precision versions with an `f` at the end.
        let name = match name.strip_suffix('f') {
            Some(n) if w == 32 && !matches!(name, "erf") => n,
            _ => name,
        };
        let one = std::slice::from_ref(a);
        let to = |x: &[Float], m: RoundingMode| x[0].round_to_integral_with_rounding_mode(&m);
        let unary = match name {
            "fabs" => Some(abs(a)),
            "sqrt" => Some(self.rounded("sqrt", false, one, w, |x| x[0].sqrt_with_rounding_mode(&nearest()))),
            "floor" => Some(self.rounded("floor", false, one, w, |x| to(x, RoundingMode::round_towards_negative()))),
            "ceil" => Some(self.rounded("ceil", false, one, w, |x| to(x, RoundingMode::round_towards_positive()))),
            "trunc" => Some(self.rounded("trunc", false, one, w, |x| to(x, RoundingMode::round_towards_zero()))),
            "round" => Some(self.rounded("round", false, one, w, |x| to(x, RoundingMode::round_nearest_ties_to_away()))),
            "rint" | "nearbyint" | "roundeven" => Some(self.rounded("rint", false, one, w, |x| to(x, nearest()))),
            _ => None,
        };
        if unary.is_some() && args.len() == 1 {
            return unary;
        }
        if APPROXIMATE.contains(&name) {
            return Some(self.approximate(name, args));
        }
        let b = args.get(1).filter(|b| b.get_size() == w)?;
        let quiet = |v: &BV| ite(&is_nan(v), &nan(w), v);
        Some(match name {
            "copysign" => {
                let sign = bv2(b, &sign_bit(w), |a, b| a.bvand(b));
                bv2(&abs(a), &sign, |a, b| a.bvor(b))
            }
            "fmin" | "minnum" | "minimumnum" | "fmax" | "maxnum" | "maximumnum" | "minimum" | "maximum" => {
                let low = name.contains("min");
                let a_wins = if low { less(a, b, true) } else { less(b, a, true) };
                let r = ite(&a_wins, a, b);
                if matches!(name, "minimum" | "maximum") {
                    ite(&or(&is_nan(a), &is_nan(b)), &nan(w), &r)
                } else {
                    ite(&is_nan(a), &quiet(b), &ite(&is_nan(b), a, &r))
                }
            }
            "fma" => {
                let c = args.get(2)?;
                self.rounded("fma", true, &[a.clone(), b.clone(), c.clone()], w, |x| {
                    x[0].fma_with_rounding_mode(x[1].clone(), x[2].clone(), &nearest())
                })
            }
            "fmuladd" => {
                // The compiler may fuse this or not; without the instruction it does not.
                let p = self.float_binary(FBin::Mul, a, b);
                self.float_binary(FBin::Add, &p, args.get(2)?)
            }
            _ => return None,
        })
    }

    /// `llvm.is.fpclass`: which of ten classes, chosen by a bit mask, `v` is in.
    pub fn float_class(&self, v: &BV, mask: u64) -> Bool {
        let w = v.get_size();
        let (mag, minus) = (abs(v), negative(v));
        let inf = inf_bits(w);
        let hidden = 1u64 << (w - 1 - exponent(w));
        let quiet_from = bits(inf | hidden >> 1, w);
        let subnormal = and(&ult(&bits(0, w), &mag), &ult(&mag, &bits(hidden, w)));
        let normal = and(&ule(&bits(hidden, w), &mag), &ult(&mag, &bits(inf, w)));
        let zero = eq(&mag, &bits(0, w));
        let plus = not(&minus);
        let classes = [
            and(&is_nan(v), &ult(&mag, &quiet_from)),
            ule(&quiet_from, &mag),
            and(&minus, &is_inf(v)),
            and(&minus, &normal),
            and(&minus, &subnormal),
            and(&minus, &zero),
            and(&plus, &zero),
            and(&plus, &subnormal),
            and(&plus, &normal),
            and(&plus, &is_inf(v)),
        ];
        any(classes.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, c)| c))
    }
}
