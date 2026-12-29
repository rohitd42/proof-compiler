//! Heap allocation. Every allocation is an object of its own, so writing through
//! one pointer can never change another object.

use crate::exec::{Event, Exec, Res};
use crate::ir::{Call, Function};
use crate::memory::*;
use crate::sym::*;
use z3::ast::{BV, Bool};

/// Allocations up to this size are taken to succeed, and larger ones to fail.
const MAX_ALLOCATION: u64 = 1 << 46;

enum Action {
    Alloc { size: usize, count: Option<usize>, align: Option<usize>, zeroed: bool },
    Realloc { size: usize },
    Free,
}

/// Recognises allocators by LLVM's description of them, or by their C name.
fn action(name: &str, f: Option<&Function>) -> Option<Action> {
    let plain = |size, count, align, zeroed| Some(Action::Alloc { size, count, align, zeroed });
    match name {
        "malloc" | "_Znwm" | "_Znam" => return plain(0, None, None, false),
        "calloc" => return plain(0, Some(1), None, true),
        "aligned_alloc" => return plain(1, None, Some(0), false),
        "realloc" => return Some(Action::Realloc { size: 1 }),
        "free" | "_ZdlPv" | "_ZdaPv" | "_ZdlPvm" | "_ZdaPvm" => return Some(Action::Free),
        _ => {}
    }
    let f = f?;
    let kind = f.attrs.allockind.as_deref()?;
    let is = |k: &str| kind.split(',').any(|p| p == k);
    if is("free") {
        return Some(Action::Free);
    }
    let (size, count) = f.attrs.allocsize?;
    if is("realloc") {
        return Some(Action::Realloc { size });
    }
    let align = f.params.iter().position(|p| p.attrs.allocalign);
    is("alloc").then_some(Action::Alloc { size, count, align, zeroed: is("zeroed") })
}

impl Exec<'_> {
    /// `Ok(None)` when the function is not an allocator.
    pub fn allocator(&mut self, name: &str, _call: &Call, f: Option<&Function>, args: &[Val], st: &mut State) -> Res<Option<Option<Val>>> {
        let Some(action) = action(name, f) else { return Ok(None) };
        let number = |i: usize, st: &mut State| match args.get(i) {
            Some(Val::Int(b, p)) => {
                st.path.push(&not(p));
                Ok(zext(&b.bv(), 64))
            }
            _ => Err(format!("arguments of {name}")),
        };
        let pointer = || match args.first() {
            Some(Val::Ptr(p)) => Ok(p.clone()),
            _ => Err(format!("arguments of {name}")),
        };
        Ok(Some(match action {
            Action::Free => {
                let p = pointer()?;
                self.free(&p, st)?;
                None
            }
            Action::Alloc { size, count, align, zeroed } => {
                let mut n = number(size, st)?;
                let mut fits = tt();
                if let Some(c) = count {
                    let c = number(c, st)?;
                    fits = not(&crate::exec::unsigned_mul_overflows(&n, &c));
                    n = bv2(&n, &c, |a, b| a.bvmul(b));
                }
                let align = match align {
                    None => 16,
                    Some(i) => number(i, st)?.as_u64().filter(|a| a.is_power_of_two()).ok_or("allocation with variable alignment")?,
                };
                let data = Data::blank(small(&n), zeroed);
                Some(self.allocate(n, align, &fits, data, st))
            }
            Action::Realloc { size } => {
                let p = pointer()?;
                let n = number(size, st)?;
                let new = self.reallocate(&p, n.clone(), st)?;
                if name != "realloc" {
                    return Ok(Some(Some(new)));
                }
                // The C library takes this as a request to free, unless there is
                // nothing to free.
                let some = not(&any(p.targets.iter().filter(|t| matches!(t.base, Base::Caller(_))).map(|t| &t.cond)));
                let gone = and(&eq(&n, &u64c(0)), &some);
                Some(Val::ite(&gone, &Val::ptr(Ptr::null()), &new)?)
            }
        }))
    }

    fn allocate(&mut self, size: BV, align: u64, fits: &Bool, data: Data, st: &mut State) -> Val {
        self.notes.insert("allocating up to 64 TiB succeeds".into());
        let ok = and(fits, &ule(&size, &u64c(MAX_ALLOCATION)));
        self.allocations += 1;
        let id = self.new_object(Kind::Heap(self.allocations), size, align, None);
        st.objects.insert(id, Content { data, live: ok.clone() });
        let there = Ptr::new(Base::Object(id), u64c(0));
        Val::ptr(Ptr::ite(&ok, &there, &Ptr::null()))
    }

    fn free(&mut self, p: &Ptr, st: &mut State) -> Res<()> {
        st.path.push(&not(&p.poison));
        for t in &p.targets {
            match t.base {
                Base::Object(id) => {
                    let heap = matches!(self.objects[id as usize].kind, Kind::Heap(_));
                    let Some(mut content) = st.content(id, &self.objects).filter(|_| heap) else {
                        st.path.push(&not(&t.cond));
                        continue;
                    };
                    st.path.push(&implies(&t.cond, &and(&content.live, &eq(&t.off, &u64c(0)))));
                    content.live = and(&content.live, &not(&t.cond));
                    self.objects[id as usize].reused = true;
                    st.objects.insert(id, content);
                }
                Base::Caller(_) => {
                    let real = and(&t.cond, &not(&eq(&t.off, &u64c(0))));
                    if is_false(&real) {
                        continue;
                    }
                    self.effects = true;
                    self.outside = true;
                    let cond = and(&st.path.cond(), &real);
                    self.log.push(Event { cond, guard: real.clone(), what: "frees".into(), args: vec![t.off.clone()] });
                    let start = uf_bool("start of heap block", &[&t.off]);
                    st.path.push(&implies(&real, &and(&start, &not(&st.freed_at(&t.off)))));
                    let old = st.freed.clone().unwrap_or_else(|| flags(false));
                    let new = old.store(&block_of(&t.off), &tt());
                    st.freed = Some(ite(&real, &new, &old));
                }
            }
        }
        Ok(())
    }

    fn reallocate(&mut self, p: &Ptr, size: BV, st: &mut State) -> Res<Val> {
        st.path.push(&not(&p.poison));
        let ok = ule(&size, &u64c(MAX_ALLOCATION));
        let fixed = small(&size);
        let mut data = Data::blank(fixed, false);
        for t in &p.targets {
            match t.base {
                Base::Caller(_) => {
                    // Null means a fresh allocation.
                    let real = and(&t.cond, &not(&eq(&t.off, &u64c(0))));
                    if !is_false(&real) {
                        return Err("resizing memory that belongs to the caller".into());
                    }
                }
                Base::Object(id) => {
                    let heap = matches!(self.objects[id as usize].kind, Kind::Heap(_));
                    let Some(mut old) = st.content(id, &self.objects).filter(|_| heap) else {
                        st.path.push(&not(&t.cond));
                        continue;
                    };
                    st.path.push(&implies(&t.cond, &and(&old.live, &eq(&t.off, &u64c(0)))));
                    let copy = match (&old.data, fixed) {
                        (Data::Cells(c), Some(n)) => {
                            let mut c = c.to_vec();
                            c.resize(n as usize, Cell::undef());
                            Data::Cells(c.into())
                        }
                        (d, _) => {
                            // Shrinking would leave stale bytes marked as written.
                            let shrinks = and(&st.path.cond(), &and(&t.cond, &ult(&size, &self.objects[id as usize].size)));
                            if !is_false(&shrinks) {
                                self.gave_up.push((shrinks, "shrinking an allocation of variable size".into()));
                                let grows = ule(&self.objects[id as usize].size, &size);
                                st.path.push(&implies(&t.cond, &grows));
                            }
                            let d = d.clone();
                            self.as_arrays(d)?
                        }
                    };
                    data = join_data(&t.cond, &copy, &data)?;
                    old.live = and(&old.live, &not(&and(&t.cond, &ok)));
                    self.objects[id as usize].reused = true;
                    st.objects.insert(id, old);
                }
            }
        }
        Ok(self.allocate(size, 16, &tt(), data, st))
    }

    pub fn as_arrays(&mut self, d: Data) -> Res<Data> {
        let Data::Cells(cells) = &d else { return Ok(d) };
        if cells.len() > MAX_CELLS as usize {
            return Err("an object of this size".into());
        }
        let Data::Bytes { mut data, mut init } = Data::blank(None, false) else { unreachable!() };
        for (k, c) in cells.iter().enumerate() {
            let (v, bad) = match c.clone().split() {
                Cell::Byte { v, poison, undef } => (v, or(&poison, &undef)),
                c => self.plain_byte(&c)?,
            };
            data = data.store(&u64c(k as u64), &v);
            init = init.store(&u64c(k as u64), &not(&bad));
        }
        Ok(Data::Bytes { data, init })
    }
}

fn join_data(c: &Bool, a: &Data, b: &Data) -> Res<Data> {
    match (a, b) {
        (Data::Cells(_), Data::Cells(_)) | (Data::Bytes { .. }, Data::Bytes { .. }) => Ok(Data::ite(c, a, b)),
        _ => Err("resizing this allocation".into()),
    }
}

/// The size as a number, if it is constant and small enough to track byte by byte.
fn small(size: &BV) -> Option<u64> {
    size.as_u64().filter(|n| *n <= MAX_CELLS)
}
