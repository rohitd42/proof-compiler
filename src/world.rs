//! The outside world, as a history of events.
//!
//! Each external action extends the history, and whatever comes back is a function
//! of the history. Two runs behave the same only if their histories are the same,
//! so nothing needs to be known about what the system really answers.

use crate::exec::{Event, Exec, Res};
use crate::ir::{Call, Type, Value};
use crate::memory::*;
use crate::names;
use crate::sym::*;
use z3::ast::{Ast, BV, Bool};

/// Longest text considered when its end depends on the input.
const TEXT_PER_ITERATION: u64 = 4;

impl Exec<'_> {
    pub fn event(&mut self, st: &mut State, what: &str, args: &[&BV], guard: &Bool) {
        let mut all: Vec<&dyn Ast> = vec![&st.history];
        all.extend(args.iter().map(|a| *a as &dyn Ast));
        let next = uf_bv(&format!("event {what}"), &all, 64);
        self.log.push(Event { cond: and(&st.path.cond(), guard), guard: guard.clone(), what: what.into(), args: args.iter().map(|a| (*a).clone()).collect() });
        st.history = ite(guard, &next, &st.history);
        self.effects = true;
        let prints = matches!(what, "output" | "flush") || what.starts_with("number") || what.starts_with("print ");
        self.outside |= !prints;
    }

    fn answer(&self, st: &State, w: u32) -> BV {
        uf_bv("answer", &[&st.history], w)
    }

    /// The pointer to a C stream such as `stdout`.
    pub fn stream(&mut self, name: &str, st: &mut State) -> Res<BV> {
        let global = self.m.globals.keys().find(|n| names::plain(n) == name).cloned();
        let Some(global) = global else {
            // Not mentioned in this module; it holds what it holds everywhere.
            let Data::Cells(cells) = crate::exec::global_contents(name, 8).data else { unreachable!() };
            let v = self.decode(&Type::Int(64), &cells, false)?;
            let Val::Int(b, _) = v else { unreachable!() };
            return Ok(b.bv());
        };
        let Val::Ptr(p) = self.value(&Type::Ptr, &Value::Global(global), &vec![], st)? else { return Err("stream".into()) };
        let cells = self.read_cells(st, &p, 8, 8, &tt())?;
        let Val::Int(b, _) = self.decode(&Type::Int(64), &cells, false)? else { return Err("stream".into()) };
        Ok(b.bv())
    }

    pub fn put(&mut self, st: &mut State, stream: &BV, byte: &BV, guard: &Bool) {
        self.notes.insert("writing to a stream succeeds".into());
        self.event(st, "output", &[stream, byte], guard);
    }

    /// Calls `each` for every byte before the terminating zero.
    /// Stops early after `limit` bytes, if given; a negative one is no limit.
    pub fn text(&mut self, p: &Ptr, limit: Option<&BV>, st: &mut State, mut each: impl FnMut(&mut Self, &mut State, &BV, &Bool)) -> Res<()> {
        let mut going = tt();
        let mut budget = u64::from(self.setup.unwind) * TEXT_PER_ITERATION;
        for k in 0..MAX_BYTES {
            if let Some(n) = limit {
                going = and(&going, &not(&eq(n, &u64c(k))));
                if is_false(&going) {
                    return Ok(());
                }
            }
            let cell = self.read_cells(st, &Self::at(p, k), 1, 1, &going)?;
            let (b, poison) = self.plain_byte(&cell[0])?;
            st.path.push(&implies(&going, &not(&poison)));
            going = and(&going, &not(&eq(&b, &BV::from_u64(0, 8))));
            if is_false(&going) {
                return Ok(());
            }
            each(self, st, &b, &going);
            if !is_num(&b) {
                if budget == 0 {
                    break;
                }
                budget -= 1;
            }
        }
        self.bounds = or(&self.bounds, &and(&st.path.cond(), &going));
        st.path.push(&not(&going));
        Ok(())
    }

    /// Input, output and process functions of the C library. `Ok(None)` if the
    /// name is not one of them.
    pub fn outside(&mut self, name: &str, call: &Call, args: &[Val], st: &mut State) -> Res<Option<Option<Val>>> {
        let known = [
            "putchar", "putchar_unlocked", "putc", "fputc", "_IO_putc", "puts", "fputs", "fwrite", "printf", "fprintf", "write", "read",
            "getchar", "getc", "fgetc", "_IO_getc", "fflush", "exit", "quick_exit", "_exit", "_Exit", "strlen",
        ];
        if !known.contains(&name) {
            return Ok(None);
        }
        let int = |i: usize, st: &mut State| match args.get(i) {
            Some(Val::Int(b, p)) => {
                st.path.push(&not(p));
                Ok(b.bv())
            }
            _ => Err(format!("arguments of {name}")),
        };
        let ptr = |i: usize| match args.get(i) {
            Some(Val::Ptr(p)) => Ok(p.clone()),
            _ => Err(format!("arguments of {name}")),
        };
        let newline = BV::from_u64(u64::from(b'\n'), 8);
        let ret_width = match self.m.resolve(&call.ret) {
            Type::Int(w) => *w,
            _ => 32,
        };
        let before = st.history.clone();
        let r = match name {
            "strlen" => {
                let p = ptr(0)?;
                let mut n = BV::from_u64(0, ret_width);
                let mut k = 0;
                self.text(&p, None, st, |_, _, _, going| {
                    k += 1;
                    n = ite(going, &BV::from_u64(k, ret_width), &n);
                })?;
                n
            }
            "putchar" | "putchar_unlocked" | "putc" | "fputc" | "_IO_putc" => {
                let c = trunc(&int(0, st)?, 8);
                let to = if name.starts_with("putchar") { self.stream("stdout", st)? } else { self.ptr_to_int(&*ptr(1)?) };
                self.put(st, &to, &c, &tt());
                zext(&c, ret_width)
            }
            "puts" | "fputs" => {
                let to = if name == "puts" { self.stream("stdout", st)? } else { self.ptr_to_int(&*ptr(1)?) };
                self.text(&*ptr(0)?, None, st, |x, st, b, going| x.put(st, &to, b, going))?;
                if name == "puts" {
                    self.put(st, &to, &newline, &tt());
                }
                // Some non-negative number; the C standard says no more than that.
                let r = uf_bv(&format!("result of {name}"), &[&before, &st.history], ret_width);
                bv2(&r, &constant("1", ret_width).unwrap(), |a, b| a.bvlshr(b))
            }
            "fwrite" => {
                let (size, count) = (int(1, st)?, int(2, st)?);
                let to = self.ptr_to_int(&*ptr(3)?);
                let n = bv2(&size, &count, |a, b| a.bvmul(b));
                let from = ptr(0)?;
                for (guard, b) in self.bytes(&from, &n, st)? {
                    self.put(st, &to, &b, &guard);
                }
                ite(&eq(&size, &u64c(0)), &u64c(0), &count)
            }
            "printf" | "fprintf" => {
                let first = usize::from(name == "fprintf");
                let to = if first == 0 { self.stream("stdout", st)? } else { self.ptr_to_int(&*ptr(0)?) };
                let logged = self.log.len();
                let kinds = call.args[first + 1..].iter().map(|(t, ..)| matches!(self.m.resolve(t), Type::Float(_)));
                let args: Vec<(&Val, bool)> = args[first + 1..].iter().zip(kinds).collect();
                self.format(&to, &*ptr(first)?, &args, st)?;
                self.printed(logged, ret_width)
            }
            "write" => {
                let (fd, n) = (int(0, st)?, int(2, st)?);
                self.event(st, "write", &[&fd, &n], &tt());
                let from = ptr(1)?;
                for (guard, b) in self.bytes(&from, &n, st)? {
                    self.event(st, "written byte", &[&b], &guard);
                }
                self.transferred(st, &n)
            }
            "read" => {
                let (fd, n, to) = (int(0, st)?, int(2, st)?, ptr(1)?);
                self.event(st, "read", &[&fd, &n], &tt());
                let got = self.transferred(st, &n);
                let h = st.history.clone();
                let arrived = cmp(&u64c(0), &got, |a, b| a.bvslt(b));
                let most = self.limit(&to, &n, st);
                for k in 0..most {
                    let guard = and(&arrived, &ult(&u64c(k), &got));
                    let b = Cell::Byte { v: uf_bv("input byte", &[&h, &u64c(k)], 8), poison: ff(), undef: ff() };
                    self.write_cells(st, &Self::at(&to, k), &[b], 1, &guard)?;
                }
                got
            }
            "getchar" | "getc" | "fgetc" | "_IO_getc" => {
                let from = if name == "getchar" { self.stream("stdin", st)? } else { self.ptr_to_int(&*ptr(0)?) };
                self.event(st, "input", &[&from], &tt());
                let end = uf_bool("end of input", &[&st.history]);
                let b = uf_bv("input byte", &[&st.history, &u64c(0)], 8);
                ite(&end, &constant("-1", ret_width).unwrap(), &zext(&b, ret_width))
            }
            "fflush" => {
                let stream = self.ptr_to_int(&*ptr(0)?);
                self.event(st, "flush", &[&stream], &tt());
                self.answer(st, ret_width)
            }
            // `exit`: the process ends; what follows never runs.
            _ => {
                let code = bv2(&int(0, st)?, &BV::from_u64(0xff, 32), |a, b| a.bvand(b));
                let how = match name {
                    "exit" => "exit",
                    "quick_exit" => "quick exit",
                    _ => "immediate exit",
                };
                self.event(st, how, &[&code], &tt());
                self.aborts.add(st, &tt());
                st.path.push(&ff());
                return Ok(Some(None));
            }
        };
        Ok(Some((call.ret != Type::Void).then(|| Val::int(r))))
    }

    /// How many characters the events since then printed.
    fn printed(&self, from: usize, w: u32) -> BV {
        let mut n = BV::from_u64(0, w);
        for e in &self.log[from..] {
            let one = if e.what == "output" {
                BV::from_u64(1, w)
            } else {
                // The first argument is the stream.
                let of: Vec<&dyn Ast> = e.args[1..].iter().map(|a| a as &dyn Ast).collect();
                uf_bv(&format!("length of {}", e.what), &of, w)
            };
            n = add(&n, &ite(&e.guard, &one, &BV::from_u64(0, w)));
        }
        n
    }

    /// How many of `n` bytes the system took or gave: -1 on failure, never more
    /// than asked.
    fn transferred(&mut self, st: &State, n: &BV) -> BV {
        let r = self.answer(st, 64);
        let least = cmp(&constant("-1", 64).unwrap(), &r, |a, b| a.bvsle(b));
        let failed = eq(&r, &constant("-1", 64).unwrap());
        self.axioms.push(and(&least, &or(&failed, &ule(&r, n))));
        r
    }

    /// Bytes to consider for a transfer of `n`; longer ones count as out of bounds
    /// for this proof.
    fn limit(&mut self, p: &Ptr, n: &BV, st: &mut State) -> u64 {
        if let Some(k) = n.as_u64().filter(|k| *k <= MAX_BYTES) {
            return k;
        }
        // More than the object holds is undefined, so its size is a limit already.
        let sizes: Option<Vec<u64>> = p
            .targets
            .iter()
            .map(|t| match t.base {
                Base::Object(id) => self.objects[id as usize].size.as_u64().filter(|s| *s <= 256),
                Base::Caller(_) => None,
            })
            .collect();
        if let Some(most) = sizes.and_then(|s| s.into_iter().max()) {
            st.path.push(&ule(n, &u64c(most)));
            return most;
        }
        let most = (u64::from(self.setup.unwind) * 8).min(512);
        let fits = ule(n, &u64c(most));
        self.bounds = or(&self.bounds, &and(&st.path.cond(), &not(&fits)));
        st.path.push(&fits);
        most
    }

    pub fn bytes(&mut self, from: &Ptr, n: &BV, st: &mut State) -> Res<Vec<(Bool, BV)>> {
        let most = self.limit(from, n, st);
        let mut out = vec![];
        for k in 0..most {
            let guard = ult(&u64c(k), n);
            let cell = self.read_cells(st, &Self::at(from, k), 1, 1, &guard)?;
            let (b, poison) = self.plain_byte(&cell[0])?;
            st.path.push(&implies(&guard, &not(&poison)));
            out.push((guard, b));
        }
        Ok(out)
    }
}
