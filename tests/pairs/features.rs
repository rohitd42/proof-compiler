//! Function pointers, threads, volatile memory, printing, and calls that see
//! local data. `same_` pairs are equal, `different_` ones are not.
#![allow(static_mut_refs)]
use std::sync::atomic::*;
extern "C" {
    fn seen(p: *const i32);
    fn fill(p: *mut i32, n: i32) -> i32;
    fn say(s: *const u8, n: usize);
    fn lock(m: *mut u8) -> i32;
    fn unlock(m: *mut u8) -> i32;
}
extern "C" fn inc(x: i32) -> i32 { x.wrapping_add(1) }
extern "C" fn dbl(x: i32) -> i32 { x.wrapping_mul(2) }
static TABLE: [extern "C" fn(i32) -> i32; 2] = [inc, dbl];
trait Shape { fn area(&self) -> u32; }
struct Square(u32);
struct Rect(u32, u32);
impl Shape for Square { fn area(&self) -> u32 { self.0.wrapping_mul(self.0) } }
impl Shape for Rect { fn area(&self) -> u32 { self.0.wrapping_mul(self.1) } }
#[repr(C)] pub struct Big { a: [i64; 5] }
static FLAG: AtomicU32 = AtomicU32::new(0);

#[no_mangle] pub extern "C" fn same_apply(f: extern "C" fn(i32) -> i32, x: i32) -> i32 { f(f(x)) }
#[no_mangle] pub extern "C" fn same_table(i: u32, x: i32) -> i32 { TABLE[(i & 1) as usize](x) }
#[no_mangle] pub extern "C" fn same_dynamic(k: u32, a: u32, b: u32) -> u32 { let s: Box<dyn Shape> = if k == 0 { Box::new(Square(a)) } else { Box::new(Rect(a, b)) }; s.area() }
#[no_mangle] pub unsafe extern "C" fn same_volatile(p: *mut u32) -> u32 { p.write_volatile(1); let a = p.read_volatile(); let b = p.read_volatile(); a ^ b }
#[no_mangle] pub unsafe extern "C" fn same_local(x: i32) -> i32 { let a = x.wrapping_mul(2); seen(&a); a }
#[no_mangle] pub unsafe extern "C" fn same_filled(n: i32) -> i32 { let mut b = [0i32; 4]; if fill(b.as_mut_ptr(), n) < 0 { return -1; } b[0] ^ b[3] }
#[no_mangle] pub unsafe extern "C" fn same_words(x: i32) { if x > 0 { say(c"yes".as_ptr() as _, 3) } else { say(c"no".as_ptr() as _, 2) } }
#[no_mangle] pub unsafe extern "C" fn same_locked(m: *mut u8, c: *mut i32) { lock(m); *c = (*c).wrapping_add(1); unlock(m); }
#[no_mangle] pub extern "C" fn same_counted(c: &AtomicI32, n: i32) -> i32 { c.fetch_add(n, Ordering::SeqCst) }
#[no_mangle] pub extern "C" fn same_publish(d: &mut i32, f: &AtomicI32, v: i32) { *d = v; f.store(1, Ordering::Release); }
#[no_mangle] pub extern "C" fn same_spin() { while FLAG.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {} FLAG.store(0, Ordering::Release); }
#[no_mangle] pub extern "C" fn same_name(k: i32) -> *const u8 { (if k == 0 { c"zero" } else { c"other" }).as_ptr() as _ }
#[no_mangle] pub extern "C" fn same_by_value(b: Big, k: i64) -> i64 { b.a[0] ^ b.a[4] ^ k }
#[no_mangle] pub unsafe extern "C" fn same_each(p: *const i32, n: u32, f: extern "C" fn(i32)) { for i in 0..n as usize { f(*p.add(i)); } }
#[no_mangle] pub extern "C" fn same_print(x: i32) { println!("x = {x}!"); }
#[no_mangle] pub extern "C" fn same_layout(a: u8, b: i64, c: u32) { println!("{a} {b:>8} {c:08x} {c:#x} {b:<5}| "); }
#[no_mangle] pub extern "C" fn same_order(a: i32, b: i32) { println!("{0}{0}{1} {} {}", a, b); }
#[no_mangle] pub extern "C" fn same_marks(b: u32) { println!("{:#X} {:#o} {:#b} {:#X} {:#o}", 255, 15, 5, b, b); }
#[no_mangle] pub extern "C" fn same_error(x: i32) { eprintln!("bad: {}", x); }

#[no_mangle] pub extern "C" fn different_apply(f: extern "C" fn(i32) -> i32, x: i32) -> i32 { f(x) }
#[no_mangle] pub extern "C" fn different_table(i: u32, x: i32) -> i32 { TABLE[(i & 1) as usize](x) }
#[no_mangle] pub unsafe extern "C" fn different_volatile(p: *mut u32) { p.write_volatile(1); p.write_volatile(1); }
#[no_mangle] pub unsafe extern "C" fn different_local(x: i32) -> i32 { let a = x.wrapping_mul(2); seen(&a); a }
#[no_mangle] pub unsafe extern "C" fn different_words(x: i32) { if x > 0 { say(c"yes".as_ptr() as _, 3) } else { say(c"no".as_ptr() as _, 2) } }
#[no_mangle] pub unsafe extern "C" fn different_locked(m: *mut u8, c: *mut i32) { lock(m); *c = (*c).wrapping_add(1); unlock(m); }
#[no_mangle] pub extern "C" fn different_publish(d: &mut i32, f: &AtomicI32, v: i32) { *d = v; f.store(1, Ordering::Release); }
#[no_mangle] pub extern "C" fn different_name(k: i32) -> *const u8 { (if k == 0 { c"zero" } else { c"other" }).as_ptr() as _ }
#[no_mangle] pub extern "C" fn different_by_value(b: Big, k: i64) -> i64 { b.a[0] ^ b.a[4] ^ k }
#[no_mangle] pub unsafe extern "C" fn different_each(p: *const i32, n: u32, f: extern "C" fn(i32)) { for i in 0..n as usize { f(*p.add(i)); } }
#[no_mangle] pub extern "C" fn different_print(x: i32) { println!("x = {x}!"); }
#[no_mangle] pub extern "C" fn different_side(x: i32) { println!("{:<5}", x); }
#[no_mangle] pub extern "C" fn different_marks() { println!("{:#X}", 255); }
#[no_mangle] pub extern "C" fn different_nan(x: f64) { println!("{:.2}", x); }
