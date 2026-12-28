//! Loops, floats, heap, globals and I/O: every function here differs from its C twin.
#![allow(static_mut_refs, clippy::all)]

extern "C" {
    fn putchar(c: i32) -> i32;
    fn getchar() -> i32;
    fn write(fd: i32, p: *const u8, n: usize) -> isize;
    fn read(fd: i32, p: *mut u8, n: usize) -> isize;
    fn exit(code: i32) -> !;
}

#[no_mangle] pub unsafe extern "C" fn loop_off_by_one(p: *const u32, n: u32) -> u32 {
    let mut s = 0u32;
    for i in 0..n as usize { s = s.wrapping_add(*p.add(i)); }
    s
}
#[no_mangle] pub extern "C" fn loop_late(n: u32) -> u32 {
    let mut r = 0u32;
    for i in 0..n { if i == 6 { r = r.wrapping_add(1); } r = r.wrapping_mul(3) ^ i; }
    r
}
#[no_mangle] pub unsafe extern "C" fn loop_order(p: *mut u32, n: u32) {
    for i in 0..n as usize { *p.add(i) = i as u32; }
}
#[no_mangle] pub extern "C" fn recursive_base(n: u32) -> u32 { if n == 0 { 1 } else { recursive_base(n - 1).wrapping_mul(3).wrapping_add(n) } }

#[no_mangle] pub extern "C" fn float_associative(a: f32, b: f32, c: f32) -> f32 { (a + b) + c }
#[no_mangle] pub extern "C" fn float_nan_max(a: f32) -> f32 { if a > 0.0 { a } else { 0.0 } }
#[no_mangle] pub extern "C" fn float_less(a: f64, b: f64) -> bool { a < b }
#[no_mangle] pub extern "C" fn float_minus_zero(a: f32) -> f32 { a + 0.0 }
#[no_mangle] pub extern "C" fn float_to_int(a: f32) -> i32 { a as i32 }
#[no_mangle] pub extern "C" fn float_rounding(a: f32) -> f32 { a * 0.1 }

#[no_mangle] pub extern "C" fn heap_value(x: u32) -> *mut u32 { Box::into_raw(Box::new(x)) }
#[no_mangle] pub extern "C" fn heap_size(x: u32) -> *mut u32 { Box::into_raw(Box::new([x, x])) as *mut u32 }
#[no_mangle] pub unsafe extern "C" fn heap_forgets(p: *mut u32) -> u32 { *Box::from_raw(p) }
#[no_mangle] pub unsafe extern "C" fn heap_use_after(p: *mut u32) -> u32 { let v = *p; drop(Box::from_raw(p)); v }
#[no_mangle] pub extern "C" fn heap_alias(x: u32, out: *mut u32) -> *mut u32 { unsafe { *out = x; } Box::into_raw(Box::new(x)) }

#[no_mangle] pub static mut COUNTER: u32 = 0;
#[no_mangle] pub static mut OTHER: u32 = 0;
#[no_mangle] pub unsafe extern "C" fn global_step(x: u32) -> u32 { COUNTER = COUNTER.wrapping_add(x); x }
#[no_mangle] pub unsafe extern "C" fn global_wrong(x: u32) { COUNTER = x; }
#[no_mangle] pub unsafe extern "C" fn global_loop(n: u32) { for i in 0..n { COUNTER = COUNTER.wrapping_mul(31).wrapping_add(i); } }

#[no_mangle] pub unsafe extern "C" fn io_text() { for c in b"hi\n" { putchar(*c as i32); } }
#[no_mangle] pub unsafe extern "C" fn io_order(a: i32) { putchar(a & 127); write(1, b"x".as_ptr(), 1); }
#[no_mangle] pub unsafe extern "C" fn io_upper() {
    loop {
        let c = getchar();
        if c < 0 { return; }
        putchar(if c >= 97 && c < 122 { c - 32 } else { c });
    }
}
#[no_mangle] pub unsafe extern "C" fn io_short_write() -> i32 {
    let mut b = [0u8; 8];
    let n = read(0, b.as_mut_ptr(), 8);
    if n <= 0 { return 0; }
    write(1, b.as_ptr(), n as usize) as i32
}
#[no_mangle] pub unsafe extern "C" fn io_exit(x: u8) { if x > 3 { exit(1) } }
#[no_mangle] pub unsafe extern "C" fn io_before_panic(x: u32) { putchar(65); if x == 9 { std::process::abort() } }
