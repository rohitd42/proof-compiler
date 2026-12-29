//! Loops that do the same work in opposite order.
//!
//! If any two trips around a loop can swap places without changing the outcome,
//! the trips can run in any order, so also backwards. The second side's loop is
//! then replaced by its mirror image, which pairs up with the first side's.

use super::*;

/// A variable whose value on every trip is known in advance.
struct Counter {
    reg: usize,
    var: Dynamic,
    first: Dynamic,
    next: Next,
}

enum Next {
    /// Changes by the same amount every time.
    Step(BV),
    /// Worked out from the other counters on the trip before.
    From(Dynamic),
}

pub(super) struct Mirror {
    counters: Vec<Counter>,
    /// How many trips there are, from the inputs.
    trips: BV,
}

/// The side that is turned around.
const SIDE: usize = 1;

/// The steady counters' values after some trips.
fn steady(counters: &[Counter], trips: &BV) -> Binding {
    let mut out = Binding::default();
    for c in counters {
        if let Next::Step(step) = &c.next {
            let n = trunc(trips, step.get_size());
            out.0.push((c.var.clone(), Dynamic::from_ast(&add(&c.first.as_bv().unwrap(), &bv2(&n, step, |n, d| n.bvmul(d))))));
        }
    }
    out
}

/// Moves the steady counters back by some trips.
fn back(counters: &[Counter], trips: u64) -> Binding {
    let mut out = Binding::default();
    for c in counters {
        if let Next::Step(step) = &c.next {
            let d = bv2(step, &BV::from_u64(trips, step.get_size()), |d, n| d.bvmul(n)).simplify();
            out.0.push((c.var.clone(), Dynamic::from_ast(&bv2(&c.var.as_bv().unwrap(), &d, |v, d| v.bvsub(d)))));
        }
    }
    out
}

/// All counters at one place in the sequence of trips. `before` are the steady
/// ones a trip earlier, if this is not the first.
fn all_at(counters: &[Counter], now: Binding, before: &Binding, is_first: &Bool) -> Binding {
    let mut out = now;
    for c in counters {
        if let Next::From(v) = &c.next {
            out.0.push((c.var.clone(), is_first.ite(&c.first, &before.apply(v))));
        }
    }
    out
}

/// All counters after some trips.
fn after(counters: &[Counter], trips: &BV) -> Binding {
    let one = u64c(1);
    let before = steady(counters, &bv2(trips, &one, |n, one| n.bvsub(one)));
    all_at(counters, steady(counters, trips), &before, &eq(trips, &u64c(0)))
}

fn scalar(v: &Val) -> Option<Dynamic> {
    match v {
        Val::Int(Bits::V(v), _) => Some(Dynamic::from_ast(v)),
        Val::Int(Bits::B(b), _) => Some(Dynamic::from_ast(b)),
        Val::Ptr(p) if p.targets.len() == 1 => Some(Dynamic::from_ast(&p.targets[0].off)),
        _ => None,
    }
}

fn set(counters: &[Counter], env: &mut [Option<Val>], to: &Binding) {
    for c in counters {
        let v = &to.0.iter().find(|(var, _)| *var == c.var).unwrap().1;
        match &mut env[c.reg] {
            Some(Val::Int(b, _)) => *b = v.as_bv().map(Bits::V).unwrap_or_else(|| Bits::B(v.as_bool().unwrap())),
            Some(Val::Ptr(p)) => std::rc::Rc::make_mut(p).targets[0].off = v.as_bv().unwrap(),
            _ => unreachable!("counters are numbers or pointers"),
        }
    }
}

impl Attempt<'_, '_> {
    /// Makes sure turning the loop around changes nothing, and does it.
    pub(super) fn turn_around(&mut self) -> Res<()> {
        let x = &self.x[SIDE];
        if self.at.len() != 1 || x.effects || x.allocations > 0 || x.nondet_used || x.recursed {
            return Err("the loop's trips have to stay in order".into());
        }
        let counters = self.counters()?;
        let trips = self.count(&counters)?;
        self.swap(&counters, &trips)?;
        self.mirror = Some(Mirror { counters, trips });
        Ok(())
    }

    fn arrival(&self, from: usize) -> Res<&Frame> {
        self.segments.get(&from).and_then(|s| s.out[SIDE].arrivals.get(&self.at[0][SIDE])).ok_or_else(|| "the loop is never repeated".into())
    }

    fn counters(&self) -> Res<Vec<Counter>> {
        let shape = self.points[0].shape[SIDE].as_ref().ok_or("a loop only one side reaches")?;
        let (first, next) = (self.arrival(self.start())?, self.arrival(0)?);
        let mut out: Vec<Counter> = vec![];
        let mut rest = vec![];
        for (reg, v) in shape.env.iter().enumerate() {
            let get = |fr: &Frame| fr.env[reg].as_ref().and_then(scalar);
            let Some(var) = v.as_ref().and_then(scalar).filter(|v| is_var(v)) else { continue };
            let (Some(first), Some(next)) = (get(first), get(next)) else { continue };
            if fresh(&first) {
                continue;
            }
            if let (Some(v), Some(n)) = (var.as_bv(), next.as_bv()) {
                let step = bv2(&n, &v, |n, v| n.bvsub(v)).simplify();
                if v.get_size() <= 64 && step.as_u64().is_some_and(|d| d != 0) {
                    out.push(Counter { reg, var, first, next: Next::Step(step) });
                    continue;
                }
            }
            rest.push(Counter { reg, var, first, next: Next::From(next) });
        }
        if out.is_empty() {
            return Err("the loop has no counter".into());
        }
        let known = steady(&out, &u64c(0));
        rest.retain(|c| matches!(&c.next, Next::From(v) if !fresh(&known.apply(v))));
        out.append(&mut rest);
        Ok(out)
    }

    /// Everything a trip may rely on, whatever trips came before it.
    fn known(&self) -> Res<Vec<Bool>> {
        let mut out = vec![self.t.pre.clone(), self.arrival(self.start())?.st.path.cond()];
        out.extend(self.x.iter().flat_map(|x| x.axioms.iter().cloned()));
        Ok(out)
    }

    /// Finds the number of trips by guessing where counters stop.
    fn count(&mut self, counters: &[Counter]) -> Res<BV> {
        let out = &self.segments[&0].out[SIDE];
        let again = self.arrival(0)?.st.path.cond();
        let mut ends = any([&out.abort.cond, &out.diverge.cond, &out.bound].into_iter().chain(out.gave_up.iter().map(|g| &g.0)));
        let returns = out.ret.as_ref().map_or_else(ff, |r| r.0.clone());
        let broken = ends.clone();
        ends = or(&ends, &returns);
        let known = self.known()?;

        let mut inputs = vec![u64c(0)];
        fn scalars(v: &Val, out: &mut Vec<BV>) {
            match v {
                Val::Int(Bits::V(v), _) if v.get_size() <= 64 => out.push(zext(v, 64)),
                Val::Ptr(p) if p.targets.len() == 1 => out.push(p.targets[0].off.clone()),
                Val::Agg(vs) => vs.iter().for_each(|v| scalars(v, out)),
                _ => {}
            }
        }
        self.t.args.iter().for_each(|v| scalars(v, &mut inputs));
        // One counter's first value may be where another one stops.
        inputs.extend(counters.iter().filter_map(|c| c.first.as_bv()).map(|v| zext(&v, 64)));

        let j = BV::new_const("trip", 64);
        let main = counters[0].var.as_bv().unwrap();
        let begin = counters[0].first.as_bv().unwrap();
        let mut tried: Vec<BV> = vec![];
        for c in counters {
            let (Next::Step(step), Some(first)) = (&c.next, c.first.as_bv()) else { continue };
            let w = step.get_size();
            let down = step.as_u64().is_some_and(|d| d >> (w - 1) == 1);
            let size = if down { step.bvneg().simplify() } else { step.clone() };
            for stop in &inputs {
                for off in [0i64, -1, 1] {
                    let stop = add(&trunc(stop, w), &bv2(&BV::from_i64(off, w), step, |a, b| a.bvmul(b)));
                    let (from, to) = if down { (&stop, &first) } else { (&first, &stop) };
                    let way = bv2(to, from, |a, b| a.bvsub(b));
                    let n = zext(&if size.as_u64() == Some(1) { way } else { bv2(&way, &size, |a, b| a.bvudiv(b)) }, 64).simplify();
                    if tried.contains(&n) {
                        continue;
                    }
                    tried.push(n.clone());
                    // Goes on before that, and never comes back to the first value.
                    let during = and(&ult(&j, &n), &after(counters, &j).apply(&ends));
                    let then = after(counters, &n).apply(&or(&again, &broken));
                    let returns = and(&and(&not(&eq(&j, &u64c(0))), &ule(&j, &n)), &eq(&steady(counters, &j).apply(&main), &begin));
                    let wrong = any([&during, &then, &returns]);
                    if self.ask_any(&known, &wrong)?.is_none() {
                        return Ok(n);
                    }
                }
            }
        }
        Err("the number of trips is not known in advance".into())
    }

    /// Checks that any two trips can change places.
    fn swap(&mut self, counters: &[Counter], trips: &BV) -> Res<()> {
        let frame = self.arrival(0)?.clone();
        let again = frame.st.path.cond();
        let effect = self.bind_side(0, SIDE, &frame)?;
        // A value nothing is known about may differ from trip to trip.
        if effect.0.iter().any(|(_, v)| mentions(v, ANY)) {
            return Err("the loop's trips have to stay in order".into());
        }
        let picks = [BV::new_const("trip", 64), BV::new_const("other trip", 64)];
        let is_counter = |v: &Dynamic| counters.iter().any(|c| c.var == *v);
        // One trip after another, from any state.
        let run = |order: [&BV; 2]| {
            let mut state: Vec<(Dynamic, Dynamic)> = effect.0.iter().filter(|(v, _)| !is_counter(v)).map(|(v, _)| (v.clone(), v.clone())).collect();
            let mut fine = tt();
            for k in order {
                let mut now = Binding(state.clone());
                now.0.extend(after(counters, k).0);
                fine = and(&fine, &now.apply(&again));
                state = effect.0.iter().filter(|(v, _)| !is_counter(v)).map(|(v, new)| (v.clone(), now.apply(new))).collect();
            }
            (fine, state)
        };
        let ((fine, one), (fine2, two)) = (run([&picks[0], &picks[1]]), run([&picks[1], &picks[0]]));
        let mut same = Ast::eq(&fine, &fine2);
        for ((_, x), (_, y)) in one.iter().zip(&two).filter(|((_, x), (_, y))| x != y) {
            same = and(&same, &or(&not(&fine), &Ast::eq(x, y)));
        }
        let mut known = self.known()?;
        known.extend([ult(&picks[0], trips), ult(&picks[1], trips), not(&eq(&picks[0], &picks[1]))]);
        match self.ask_any(&known, &not(&same))? {
            Some(_) => Err("the loop's trips have to stay in order".into()),
            None => Ok(()),
        }
    }

    /// What the mirrored loop does from its start, or on one trip.
    pub(super) fn mirrored(&mut self, from: usize, frame: Option<Frame>) -> Res<Outcome> {
        let f = self.t.funcs[SIDE];
        let block = self.at[0][SIDE];
        let m = self.mirror.take().unwrap();
        let x = &mut self.x[SIDE];
        x.limits.clear();
        let mut go = |run: usize, frame: Option<Frame>| {
            x.replay = self.made.remove(&(from, run)).unwrap_or_default();
            x.made.clear();
            let out = match frame {
                None => x.begin(f, self.t.args.to_vec()),
                Some(fr) => x.resume(f, block, fr),
            };
            self.made.insert((from, run), std::mem::take(&mut x.made));
            out
        };
        let result = (|| {
            let Some(frame) = frame else {
                let mut out = go(SIDE, None)?;
                if let Some(fr) = out.arrivals.get_mut(&block) {
                    set(&m.counters, &mut fr.env, &after(&m.counters, &m.trips));
                }
                return Ok(out);
            };
            // The counters say where the trip done last started, or will have.
            let main = &m.counters[0];
            let (var, first) = (main.var.as_bv().unwrap(), main.first.as_bv().unwrap());
            let done = eq(&var, &first);
            let with = |cond: &Bool, to: &Binding| {
                let mut fr = frame.clone();
                fr.st.path.push(cond);
                set(&m.counters, &mut fr.env, to);
                fr
            };
            let (one, two) = (back(&m.counters, 1), back(&m.counters, 2));
            let is_first = eq(&one.apply(&var), &first);
            let previous = all_at(&m.counters, one, &two, &is_first);
            let mut trip = go(SIDE, Some(with(&not(&done), &previous)))?;
            if let Some(fr) = trip.arrivals.get_mut(&block) {
                set(&m.counters, &mut fr.env, &previous);
            }
            let end = go(SIDE + 2, Some(with(&done, &after(&m.counters, &m.trips))))?;
            trip.gave_up.extend(end.gave_up);
            trip.accesses.extend(end.accesses);
            trip.bound = or(&trip.bound, &end.bound);
            (trip.ret, trip.abort, trip.diverge) = (end.ret, end.abort, end.diverge);
            Ok(trip)
        })();
        self.mirror = Some(m);
        result
    }

    /// Whether the two sides count in opposite directions.
    pub(super) fn opposite(&self) -> Res<bool> {
        let steps = self.steps(0)?;
        Ok(steps[0].iter().any(|a| steps[1].iter().any(|b| a.wrapping_add(*b) == 0)) && !steps[0].iter().any(|a| steps[1].contains(a)))
    }
}
