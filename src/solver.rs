//! Asking Z3 a question, with several strategies since none is best at all.

use crate::sym::all;
use std::cell::Cell;
use std::collections::HashSet;
use std::time::{Duration, Instant};
use z3::ast::{Ast, Bool, Dynamic};
use z3::{DeclKind, Model, Params, SatResult, Solver, Tactic};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Way {
    /// Turns everything into single bits. Suits most questions.
    Bits,
    /// Reasons about whole terms, after using up known equations. Often both
    /// sides become the same term that way.
    Terms,
    /// Turns bit-vectors into integers. Good at products, bad at the rest.
    /// Versions of Z3 before 4.15 seldom get anywhere with it.
    Integers,
}

impl Way {
    fn solver(self, logic: Option<&str>) -> Solver {
        match self {
            Way::Bits => logic.and_then(Solver::new_for_logic).unwrap_or_default(),
            Way::Terms => {
                let steps = ["simplify", "propagate-values", "solve-eqs", "simplify", "smt"].map(Tactic::new);
                steps.into_iter().reduce(|a, b| a.and_then(&b)).unwrap().solver()
            }
            Way::Integers => {
                let mut p = Params::new();
                p.set_u32("bv.solver", 2);
                Tactic::new("smt").with(&p).unwrap().solver()
            }
        }
    }

    fn try_for(self, logic: Option<&str>, question: &Bool, limit: Duration) -> (SatResult, Option<Model>) {
        let s = self.solver(logic);
        let mut p = Params::new();
        p.set_u32("timeout", limit.as_millis().clamp(1, u32::MAX as u128) as u32);
        let _ = s.set_params(&p);
        s.assert(question);
        let r = s.check();
        let m = if r == SatResult::Sat { s.get_model() } else { None };
        (r, m)
    }
}

thread_local! {
    /// What answered the last question is likely to work again.
    static LAST: Cell<Way> = const { Cell::new(Way::Bits) };
}

/// Asks whether all conditions can hold at once.
pub fn ask(deadline: Instant, logic: Option<&str>, conds: &[&Bool]) -> (SatResult, Option<Model>) {
    let question = all(conds.iter().copied()).simplify();
    match question.as_bool() {
        Some(false) => return (SatResult::Unsat, None),
        _ if Instant::now() >= deadline => return (SatResult::Unknown, None),
        _ => {}
    }
    let left = || deadline.saturating_duration_since(Instant::now());
    let first = LAST.get();
    let other = if first == Way::Bits { Way::Terms } else { Way::Bits };
    let ms = Duration::from_millis;
    let mut plan = vec![(first, ms(400), 1), (other, ms(1500), 1), (first, Duration::MAX, 4), (other, Duration::MAX, 2), (first, Duration::MAX, 1)];
    if multiplies(&question) {
        plan.insert(1, (Way::Integers, ms(1000), 2));
        plan.insert(3, (Way::Integers, Duration::MAX, 4));
    }
    for (way, most, share) in plan {
        let (answer, model) = way.try_for(logic, &question, left().min(most).min(left() / share));
        // Counterexamples are left to the others, which are at home with bits.
        if way == Way::Integers && answer != SatResult::Unsat {
            continue;
        }
        if answer != SatResult::Unknown {
            if way != Way::Integers {
                LAST.set(way);
            }
            return (answer, model);
        }
        if left().is_zero() {
            break;
        }
    }
    (SatResult::Unknown, None)
}

/// Whether unknown numbers are multiplied with each other, in a way that `Integers`
/// can handle.
fn multiplies(question: &Bool) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![Dynamic::from_ast(question)];
    let mut found = false;
    while let Some(a) = todo.pop() {
        if !a.is_app() || !seen.insert(a.clone()) {
            continue;
        }
        let parts = a.children();
        let known = |d: &Dynamic| d.as_bv().is_some_and(|v| v.is_const_numeral());
        match a.decl().kind() {
            DeclKind::Bmul => found |= parts.iter().filter(|p| !known(p)).count() > 1,
            DeclKind::BsmulNoOvfl | DeclKind::BsmulNoUdfl => return false,
            _ => {}
        }
        todo.extend(parts);
    }
    found
}

trait Numeral {
    fn is_const_numeral(&self) -> bool;
}

impl Numeral for z3::ast::BV {
    fn is_const_numeral(&self) -> bool {
        self.decl().kind() == DeclKind::Bnum
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use z3::ast::BV;

    fn sum_below(n: &BV, extra: u64) -> BV {
        let one = |w| BV::from_u64(1, w);
        let (a, b) = (n.bvsub(one(32)), n.bvsub(BV::from_u64(2, 32)));
        let half = a.zero_ext(1).bvmul(b.zero_ext(1)).bvlshr(one(33)).extract(31, 0);
        n.eq(BV::from_u64(0, 32)).ite(&BV::from_u64(0, 32), &n.bvadd(half).bvsub(BV::from_u64(extra, 32)))
    }

    #[test]
    fn products_need_integers() {
        let n = BV::new_const("n", 32);
        let wide = n.zero_ext(32);
        let formula = wide.bvmul(wide.bvsub(BV::from_u64(1, 64))).bvlshr(BV::from_u64(1, 64)).extract(31, 0);
        let limit = Duration::from_secs(10);
        let differs = |extra| sum_below(&n, extra).eq(&formula).not();
        let version: Vec<u32> = z3::full_version().split(|c: char| !c.is_ascii_digit()).filter_map(|n| n.parse().ok()).take(2).collect();
        if version >= vec![4, 15] {
            assert_eq!(Way::Integers.try_for(None, &differs(1), limit).0, SatResult::Unsat);
        }
        assert_ne!(Way::Integers.try_for(None, &differs(2), limit).0, SatResult::Unsat);
    }

    /// Compares every strategy with trying all inputs.
    #[test]
    fn strategies_agree_with_exhaustive_search() {
        const W: u32 = 3;
        let vars = [BV::new_const("x", W), BV::new_const("y", W)];
        let mut seed = 0x1234_5678_9abc_def1u64;
        let mut random = |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let mut unsat = 0;
        for _ in 0..150 {
            // Grows a pool of terms from the variables and a few constants.
            let mut pool = vars.to_vec();
            pool.push(BV::from_u64(random(8), W));
            let mut conds = vec![];
            for _ in 0..8 {
                let (a, b) = (pool[random(pool.len() as u64) as usize].clone(), pool[random(pool.len() as u64) as usize].clone());
                let high = random(2) as u32;
                pool.push(match random(14) {
                    0 => a.bvadd(b),
                    1 => a.bvsub(b),
                    2 | 3 => a.bvmul(b),
                    4 => a.zero_ext(1).bvmul(b.zero_ext(1)).extract(W - 1 + high, high),
                    5 => a.sign_ext(1).bvadd(b.zero_ext(1)).bvlshr(BV::from_u64(1, W + 1)).extract(W - 1, 0),
                    6 => a.bvand(b),
                    7 => a.bvxor(b),
                    8 => a.bvshl(b),
                    9 => a.bvlshr(b),
                    10 => a.bvashr(b),
                    11 => a.bvudiv(b),
                    12 => a.bvsrem(b),
                    _ => a.bvslt(&b).ite(&a, &b),
                });
            }
            for _ in 0..1 + random(3) {
                let (a, b) = (&pool[3 + random(8) as usize], &pool[random(11) as usize]);
                conds.push(match random(4) {
                    0 => a.eq(b),
                    1 => a.eq(b).not(),
                    2 => a.bvult(b),
                    _ => a.bvsle(b),
                });
            }
            let question = all(conds.iter());
            let possible = (0..64u64).any(|i| {
                let with = [(&vars[0], &BV::from_u64(i & 7, W)), (&vars[1], &BV::from_u64(i >> 3, W))];
                question.substitute(&with).simplify().as_bool() == Some(true)
            });
            unsat += usize::from(!possible);
            for way in [Way::Bits, Way::Terms, Way::Integers] {
                let answer = way.try_for(None, &question, Duration::from_millis(200)).0;
                let wrong = if possible { SatResult::Unsat } else { SatResult::Sat };
                assert_ne!(answer, wrong, "{way:?} on {question}");
            }
        }
        assert!(unsat > 20, "only {unsat} questions without an answer");
    }
}
