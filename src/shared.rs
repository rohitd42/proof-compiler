//! What code outside the function can see and change.
//!
//! An unknown function, or another thread, may read and write the caller's memory,
//! global variables, and every local object whose address got out. So such a step
//! takes all of that as input and leaves something unknown in its place. The
//! unknown is the same on both sides if the inputs were, which is all a proof of
//! equality needs.

use crate::exec::{Event, Exec, Res};
use crate::ir::{Attrs, Call, Function, Type};
use crate::memory::*;
use crate::names;
use crate::sym::*;
use std::rc::Rc;
use z3::ast::{Ast, BV, Bool, Dynamic};

/// Largest object whose contents are passed along as one number.
const MAX_WORD: usize = 512;

/// A local object that outside code knows the address of.
#[derive(Clone, Copy)]
pub struct Shared {
    pub id: u32,
    /// Outside code may also change it.
    pub writable: bool,
}

fn one_sided(name: &str) -> String {
    format!("changing variable {name}, which only one side has, around calls to other code")
}

fn terms(v: &[Dynamic]) -> Vec<&dyn Ast> {
    v.iter().map(|d| d as &dyn Ast).collect()
}

fn concat(parts: Vec<BV>) -> Option<BV> {
    parts.into_iter().reduce(|low, high| bv2(&high, &low, |h, l| h.concat(l)))
}

impl Exec<'_> {
    /// The name both sides know a function by, if it is known to do the same.
    pub fn common_name(&self, name: &str) -> Option<String> {
        match self.setup.proven.get(name) {
            Some(k) => Some(k.common.clone()),
            None => self.setup.externals.contains(name).then(|| name.into()),
        }
    }

    /// Lets outside code have a pointer, and returns its address.
    pub fn share(&mut self, p: &Ptr, writable: bool, st: &State) -> Res<BV> {
        for t in &p.targets {
            if let (Base::Object(id), false) = (t.base, is_false(&t.cond)) {
                self.share_object(id, writable, st)?;
            }
        }
        self.reveal(p);
        Ok(self.ptr_to_int(p))
    }

    fn share_object(&mut self, id: u32, writable: bool, st: &State) -> Res<()> {
        match &self.objects[id as usize].kind {
            Kind::Function(name) if self.common_name(name).is_none() => {
                return Err(format!("passing the address of {name}, which is not known to be equal on both sides,"));
            }
            Kind::Global(name) if !self.setup.globals.contains(name) => {
                return Err(format!("passing the address of variable {name}, which only one side has,"));
            }
            Kind::Function(_) | Kind::Global(_) => return Ok(()),
            _ => {}
        }
        match self.shared.iter_mut().find(|s| s.id == id) {
            Some(s) if s.writable || !writable => return Ok(()),
            Some(s) => s.writable = true,
            None => self.shared.push(Shared { id, writable }),
        }
        // Whatever it points to can be reached as well.
        if let Some(Content { data: Data::Cells(cells), .. }) = st.content(id, &self.objects) {
            for c in cells.iter() {
                if let Cell::Part(v, 0, _) = c
                    && let Val::Ptr(p) = &**v {
                        self.share(p, true, st)?;
                    }
            }
        }
        Ok(())
    }

    /// The name of a global variable that the other side does not have.
    fn lone_global(&self, id: u32) -> Option<String> {
        match &self.objects[id as usize].kind {
            Kind::Global(n) if !self.setup.globals.contains(n) && !names::is_stream(n) => Some(n.clone()),
            _ => None,
        }
    }

    /// Has to be called before writing to an object.
    pub fn changes(&mut self, id: u32) -> Res<()> {
        if let Some(name) = self.lone_global(id) {
            if self.called_out {
                return Err(one_sided(&name));
            }
            self.changed_alone.insert(name);
        }
        Ok(())
    }

    /// Objects standing for the global variables that both sides have.
    fn common_globals(&mut self) -> Res<Vec<(String, u32)>> {
        let mut found: Vec<(String, String)> =
            self.m.globals.iter().filter(|(_, g)| !g.constant).map(|(n, _)| (self.m.plain_name(n), n.clone())).filter(|(p, _)| self.setup.globals.contains(p)).collect();
        found.sort();
        let mut out = vec![];
        for (plain, name) in found {
            let id = self.global_object(&name)?;
            out.push((plain, id));
        }
        Ok(out)
    }

    /// An object's contents as solver terms. Bytes that hold nothing defined read
    /// as zero and are marked, so that equal states give equal terms.
    fn contents(&mut self, id: u32, st: &State, out: &mut Vec<Dynamic>) -> Res<()> {
        let Some(content) = st.content(id, &self.objects) else {
            // Does not exist on this path.
            if let Some(n) = self.objects[id as usize].size.as_u64().filter(|n| (1..=MAX_WORD as u64).contains(n)) {
                out.push(BV::from_u64(0, n as u32 * 8).into());
                out.push(BV::from_u64(0, n as u32).into());
            }
            return Ok(());
        };
        if matches!(self.objects[id as usize].kind, Kind::Heap(_)) {
            out.push(content.live.clone().into());
            out.push(self.objects[id as usize].size.clone().into());
        }
        match content.data {
            Data::Bytes { data, init } => out.extend([data.into(), init.into()]),
            Data::Cells(cells) if cells.len() > MAX_WORD => return Err(format!("sharing an object of {} bytes", cells.len())),
            Data::Cells(cells) => {
                let (mut bytes, mut marks) = (vec![], vec![]);
                for c in cells.iter() {
                    if let Cell::Part(v, 0, _) = c
                        && let Val::Ptr(p) = &**v {
                            self.share(p, true, st)?;
                        }
                    let (v, bad) = match c.clone().split() {
                        Cell::Byte { v, poison, undef } => (v, or(&poison, &undef)),
                        c => self.plain_byte(&c)?,
                    };
                    bytes.push(ite(&bad, &BV::from_u64(0, 8), &v));
                    marks.push(ite(&bad, &BV::from_u64(0, 1), &BV::from_u64(1, 1)));
                }
                out.extend(concat(bytes).map(Dynamic::from));
                out.extend(concat(marks).map(Dynamic::from));
            }
        }
        Ok(())
    }

    /// Everything outside code can see.
    pub fn visible(&mut self, st: &State) -> Res<Vec<Dynamic>> {
        for id in self.escaped.clone() {
            self.share_object(id, true, st)?;
        }
        if st.caller_poison.is_some() {
            return Err("calling other code after storing an undefined value".into());
        }
        // The other side has no such variable to compare with.
        if let Some(name) = self.changed_alone.first() {
            return Err(one_sided(name));
        }
        self.called_out = true;
        let mut out: Vec<Dynamic> = vec![st.history.clone().into(), st.caller.clone().into()];
        for (_, id) in self.common_globals()? {
            self.contents(id, st, &mut out)?;
        }
        // Looking inside one object can turn up more.
        let mut k = 0;
        while k < self.shared.len() {
            self.contents(self.shared[k].id, st, &mut out)?;
            k += 1;
        }
        Ok(out)
    }

    /// Outside code ran: everything it can reach may have changed.
    pub fn disturb(&mut self, st: &mut State) -> Res<()> {
        let h = st.history.clone();
        st.caller = uf("memory after", &[&h], &bytes_sort()).as_array().unwrap();
        for (name, id) in self.common_globals()? {
            self.unknown_contents(&format!("global {name} after"), id, &h, st);
        }
        // Functions elsewhere, or others in this file, may change these as well.
        for id in 0..self.objects.len() as u32 {
            if let Some(name) = self.lone_global(id) {
                self.unknown_contents(&format!("global {name} after"), id, &h, st);
            }
        }
        for (k, s) in self.shared.clone().into_iter().enumerate() {
            if s.writable && self.objects[s.id as usize].kind != Kind::Constant {
                self.unknown_contents(&format!("shared object {k} after"), s.id, &h, st);
            }
        }
        Ok(())
    }

    fn unknown_contents(&mut self, name: &str, id: u32, h: &BV, st: &mut State) {
        let Some(old) = st.content(id, &self.objects) else { return };
        let bytes = |what: &str, sort| uf(&format!("{name}{what}"), &[h], &sort).as_array().unwrap();
        let data = match old.data {
            Data::Bytes { .. } => Data::Bytes { data: bytes("", bytes_sort()), init: bytes(" written", flags_sort()) },
            Data::Cells(cells) if cells.is_empty() => Data::Cells(cells),
            Data::Cells(cells) => {
                let n = cells.len();
                let whole = (n <= MAX_WORD).then(|| uf_bv(name, &[h], n as u32 * 8));
                let array = bytes("", bytes_sort());
                let new = cells.iter().enumerate().map(|(k, c)| {
                    let bad = match c.clone().split() {
                        Cell::Byte { poison, undef, .. } => or(&poison, &undef),
                        Cell::Part(v, ..) => v.poison(),
                        Cell::Either(..) => tt(),
                    };
                    let lo = k as u32 * 8;
                    let v = whole.as_ref().map_or_else(|| byte_of(&array, &u64c(k as u64)), |w| bv1(w, |w| w.extract(lo + 7, lo)));
                    let untouched = if is_false(&bad) { ff() } else { and(&bad, &uf_bool(&format!("{name} byte {k} untouched"), &[h])) };
                    Cell::Byte { v, poison: ff(), undef: untouched }
                });
                Data::Cells(Rc::new(new.collect()))
            }
        };
        let live = match self.objects[id as usize].kind {
            Kind::Heap(_) => and(&old.live, &uf_bool(&format!("{name} still allocated"), &[h])),
            _ => old.live,
        };
        st.objects.insert(id, Content { data, live });
    }

    /// A value of any type that depends only on the history.
    pub fn answer_of(&mut self, what: &str, ty: &Type, st: &State) -> Res<Val> {
        let h = st.history.clone();
        self.unknown_result(what, ty, &[h.into()])
    }

    fn unknown_result(&mut self, what: &str, ty: &Type, from: &[Dynamic]) -> Res<Val> {
        let mut k = 0;
        self.fill(ty, &mut |x, t| {
            k += 1;
            let what = if k == 1 { what.to_string() } else { format!("{what}.{k}") };
            Ok(match t {
                Type::Int(w) | Type::Float(w) => Val::int(uf_bv(&what, &terms(from), *w)),
                _ => {
                    let a = uf_bv(&what, &terms(from), 64);
                    Val::ptr(x.int_to_ptr(&a)?)
                }
            })
        })
    }

    /// Turns an argument into solver terms and hands over what it points to.
    fn outgoing(&mut self, v: &Val, writable: bool, st: &mut State, out: &mut Vec<Dynamic>) -> Res<()> {
        match v {
            Val::Int(b, p) => {
                st.path.push(&not(p));
                out.push(b.bv().into());
            }
            Val::Ptr(p) => {
                st.path.push(&not(&p.poison));
                out.push(self.share(p, writable, st)?.into());
            }
            Val::Agg(vs) => vs.iter().try_for_each(|v| self.outgoing(v, writable, st, out))?,
        }
        Ok(())
    }

    /// Runs code that neither side defines: whatever it does, it does the same for
    /// the same arguments and surroundings.
    pub fn unknown_call(&mut self, name: &str, at: Option<BV>, call: &Call, callee: Option<&Function>, args: &[Val], st: &mut State) -> Res<Option<Val>> {
        let mut all: Vec<Dynamic> = at.iter().map(|a| a.clone().into()).collect();
        for (i, a) in args.iter().enumerate() {
            let promised = |f: fn(&Attrs) -> bool| f(&call.args[i].1) || callee.and_then(|c| c.params.get(i)).is_some_and(|p| f(&p.attrs));
            self.outgoing(a, !promised(|a| a.readonly), st, &mut all)?;
        }
        let shown = all.iter().filter_map(|a| a.as_bv()).filter(|b| b.get_size() <= 64).collect();
        let noreturn = call.noreturn || callee.is_some_and(|f| f.attrs.noreturn);
        let (pure, readonly) = callee.map_or((false, false), |f| (f.attrs.pure, f.attrs.readonly));
        self.notes.insert(format!("{name} does the same when either side calls it"));
        if pure && !noreturn {
            return if call.ret == Type::Void { Ok(None) } else { self.unknown_result(&format!("result of {name}"), &call.ret, &all).map(Some) };
        }
        all.extend(self.visible(st)?);
        self.log.push(Event { cond: st.path.cond(), guard: tt(), what: format!("call {name}"), args: shown });
        st.history = uf_bv(&format!("event call {name}"), &terms(&all), 64);
        self.effects = true;
        self.outside = true;
        if !readonly {
            self.disturb(st)?;
        }
        if call.ret == Type::Void { Ok(None) } else { self.answer_of(&format!("result of {name}"), &call.ret, st).map(Some) }
    }

    /// Whether other threads could be using this memory.
    pub fn contested(&self, p: &Ptr) -> bool {
        p.targets.iter().any(|t| match t.base {
            Base::Caller(_) => true,
            Base::Object(id) => {
                matches!(self.objects[id as usize].kind, Kind::Global(_)) || self.escaped.contains(&id) || self.shared.iter().any(|s| s.id == id)
            }
        })
    }

    /// An action other threads can observe and respond to. Between two of these, a
    /// program without data races has its memory to itself.
    pub fn synchronise(&mut self, what: &str, at: Option<&Ptr>, operands: &[&Val], st: &mut State) -> Res<()> {
        self.synced = true;
        let mut all = vec![];
        if let Some(p) = at {
            all.push(self.share(p, true, st)?.into());
        }
        for v in operands {
            self.outgoing(v, true, st, &mut all)?;
        }
        let shown = all.iter().filter_map(|a| a.as_bv()).filter(|b| b.get_size() <= 64).collect();
        all.extend(self.visible(st)?);
        self.log.push(Event { cond: st.path.cond(), guard: tt(), what: what.into(), args: shown });
        st.history = uf_bv(&format!("event {what}"), &terms(&all), 64);
        self.effects = true;
        self.outside = true;
        self.disturb(st)
    }

    /// A volatile access is an event of its own. Returns what a read gives, or
    /// `None` if nobody else can see this memory, so the access is an ordinary one.
    pub fn volatile(&mut self, p: &Ptr, ty: &Type, write: Option<&Val>, st: &mut State) -> Res<Option<Val>> {
        if !self.contested(p) {
            return Ok(None);
        }
        let at = self.share(p, true, st)?;
        let n = self.m.store_size(ty)?;
        let mut all: Vec<Dynamic> = vec![st.history.clone().into(), at.clone().into()];
        if let Some(v) = write {
            self.outgoing(v, true, st, &mut all)?;
        }
        let what = if write.is_some() { "volatile write" } else { "volatile read" };
        let shown = all[1..].iter().filter_map(|a| a.as_bv()).collect();
        self.log.push(Event { cond: st.path.cond(), guard: tt(), what: what.into(), args: shown });
        st.history = uf_bv(&format!("event {what} {n}"), &terms(&all), 64);
        self.effects = true;
        self.outside = true;
        match write {
            Some(v) => Ok(Some(v.clone())),
            None => self.answer_of("volatile value", ty, st).map(Some),
        }
    }

    /// The path on which a call threw, if exceptions are in use.
    pub fn may_throw(&mut self, st: &mut State) {
        let c = uf_bool("throws", &[&st.history]);
        let mut thrown = st.clone();
        thrown.path.push(&c);
        thrown.caught = st.history.clone();
        self.thrown.push(thrown);
        st.path.push(&not(&c));
    }
}

/// Whether two objects share no address. One may end where the other starts.
pub fn separate(a: (&BV, &BV), b: (&BV, &BV)) -> Bool {
    let before = |x: (&BV, &BV), y: (&BV, &BV)| and(&ult(x.0, y.0), &ule(&add(x.0, x.1), y.0));
    or(&before(a, b), &before(b, a))
}
