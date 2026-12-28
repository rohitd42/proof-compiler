//! Loops, floats, heap, globals and I/O: every function here equals its C twin.
#![allow(static_mut_refs, clippy::all)]
use std::slice;

extern "C" {
    fn putchar(c: i32) -> i32;
    fn getchar() -> i32;
    fn write(fd: i32, p: *const u8, n: usize) -> isize;
    fn read(fd: i32, p: *mut u8, n: usize) -> isize;
    fn malloc(n: usize) -> *mut u8;
    fn free(p: *mut u8);
}

// ---- loops
#[no_mangle] pub unsafe extern "C" fn loop_sum(p: *const u32, n: u32) -> u32 {
    let mut s = 0u32;
    for i in 0..n as usize { s = s.wrapping_add(*p.add(i)); }
    s
}
#[no_mangle] pub unsafe extern "C" fn loop_slice_sum(p: *const u32, n: usize) -> u32 {
    if n == 0 || n > 1 << 40 { return 0; }
    slice::from_raw_parts(p, n).iter().fold(0, |a, x| a.wrapping_add(*x))
}
#[no_mangle] pub unsafe extern "C" fn loop_fill(p: *mut u32, n: u32, v: u32) {
    for i in 0..n as usize { *p.add(i) = v ^ i as u32; }
}
#[no_mangle] pub extern "C" fn loop_power(b: u32, e: u32) -> u32 {
    let mut r = 1u32;
    for _ in 0..e { r = r.wrapping_mul(b); }
    r
}
#[no_mangle] pub extern "C" fn loop_gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}
#[no_mangle] pub extern "C" fn loop_collatz(mut n: u64) -> u32 {
    let mut steps = 0u32;
    while n > 1 {
        n = if n % 2 == 0 { n / 2 } else { n.wrapping_mul(3).wrapping_add(1) };
        steps = steps.wrapping_add(1);
    }
    steps
}
#[no_mangle] pub unsafe extern "C" fn loop_matrix(m: *const u32, rows: u32, cols: u32) -> u32 {
    let mut s = 0u32;
    for r in 0..rows {
        for c in 0..cols {
            s = s.wrapping_add((*m.add(c as usize)).wrapping_mul(r));
        }
    }
    s
}
#[no_mangle] pub unsafe extern "C" fn loop_two(p: *mut u8, n: u32) -> u32 {
    let mut s = 0u32;
    for i in 0..n as usize { *p.add(i) = (*p.add(i)).wrapping_mul(3); }
    for i in 0..n as usize { s = s.wrapping_add(*p.add(i) as u32); }
    s
}
#[no_mangle] pub extern "C" fn recursive_factorial(n: u32) -> u32 {
    if n == 0 { 1 } else { recursive_factorial(n - 1).wrapping_mul(n) }
}
#[no_mangle] pub extern "C" fn recursive_fib(n: u32) -> u32 {
    if n < 2 { n } else { recursive_fib(n - 1).wrapping_add(recursive_fib(n - 2)) }
}

// ---- floats
#[no_mangle] pub extern "C" fn float_lerp(a: f64, b: f64, t: f64) -> f64 { a + (b - a) * t }
#[no_mangle] pub extern "C" fn float_mixed(a: f64, b: f32) -> f64 { (a + 1.5) * b as f64 - a.sqrt() }
#[no_mangle] pub extern "C" fn float_clamp(x: f32) -> f32 { if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x } }
#[no_mangle] pub extern "C" fn float_is_nan(x: f64) -> bool { x.is_nan() }
#[no_mangle] pub extern "C" fn float_bits(x: f32) -> u32 { x.to_bits() & 0x7fff_ffff }
#[no_mangle] pub extern "C" fn float_from_int(a: i32, b: u64) -> f64 { a as f64 / b as f64 }
#[no_mangle] pub extern "C" fn float_to_int(x: f64) -> i32 { if x >= -1000.0 && x <= 1000.0 { x as i32 } else { 0 } }
#[no_mangle] pub extern "C" fn float_trig(x: f64) -> f64 { x.sin() * x.sin() + x.cos() * x.cos() }
#[no_mangle] pub extern "C" fn float_halve(x: f32) -> f32 { x / 2.0 }
#[no_mangle] pub unsafe extern "C" fn float_dot(a: *const f64, b: *const f64, n: u32) -> f64 {
    let mut s = 0.0;
    for i in 0..n as usize { s += *a.add(i) * *b.add(i); }
    s
}

// ---- heap
#[no_mangle] pub extern "C" fn heap_local(x: u32) -> u32 {
    unsafe {
        let p = malloc(8) as *mut u32;
        if p.is_null() { return 0; }
        *p = x; *p.add(1) = x ^ 7;
        let r = (*p).wrapping_add(*p.add(1));
        free(p as *mut u8);
        r
    }
}
#[no_mangle] pub extern "C" fn heap_new(x: u32) -> *mut u32 { Box::into_raw(Box::new(x)) }
#[no_mangle] pub unsafe extern "C" fn heap_delete(p: *mut u32) { drop(Box::from_raw(p)) }
#[repr(C)] pub struct Node { value: u64, next: *mut Node }
#[no_mangle] pub extern "C" fn heap_node(value: u64, next: *mut Node) -> *mut Node { Box::into_raw(Box::new(Node { value, next })) }
#[no_mangle] pub unsafe extern "C" fn heap_push(head: *mut *mut Node, value: u64) {
    let n = Box::into_raw(Box::new(Node { value, next: *head }));
    *head = n;
}
#[no_mangle] pub unsafe extern "C" fn heap_length(mut n: *const Node) -> u32 {
    let mut k = 0u32;
    while !n.is_null() { k = k.wrapping_add(1); n = (*n).next; }
    k
}
#[no_mangle] pub unsafe extern "C" fn heap_free_list(mut n: *mut Node) {
    while !n.is_null() { let next = (*n).next; drop(Box::from_raw(n)); n = next; }
}
#[no_mangle] pub extern "C" fn heap_squares(n: u32) -> u64 {
    let mut v: Vec<u32> = Vec::with_capacity(n as usize);
    for i in 0..n { unsafe { v.as_mut_ptr().add(i as usize).write(i.wrapping_mul(i)); } }
    unsafe { v.set_len(n as usize); }
    let mut s = 0u64;
    for i in 0..n as usize { s += unsafe { *v.get_unchecked(i) } as u64; }
    s
}

// ---- globals
#[no_mangle] pub static mut COUNTER: u32 = 5;
static mut TOTAL: u64 = 0;
#[no_mangle] pub static mut TABLE: [u32; 64] = [0; 64];
#[no_mangle] pub unsafe extern "C" fn global_bump(x: u32) -> u32 { COUNTER = COUNTER.wrapping_add(x); COUNTER }
#[no_mangle] pub unsafe extern "C" fn global_total(x: u32) -> u64 { TOTAL = TOTAL.wrapping_add(x as u64 * COUNTER as u64); TOTAL }
#[no_mangle] pub unsafe extern "C" fn global_table(i: u32, v: u32) -> u32 { let i = (i & 63) as usize; let old = TABLE[i]; TABLE[i] = v; old }
#[no_mangle] pub unsafe extern "C" fn global_loop(n: u32) { for i in 0..n { TOTAL = TOTAL.wrapping_mul(31).wrapping_add(i as u64); } }

// ---- input and output
#[no_mangle] pub unsafe extern "C" fn io_hello() { for c in b"hi\n" { putchar(*c as i32); } }
#[no_mangle] pub unsafe extern "C" fn io_write() -> isize { write(1, b"done".as_ptr(), 4) }
#[no_mangle] pub unsafe extern "C" fn io_upper() {
    loop {
        let c = getchar();
        if c < 0 { return; }
        putchar(if c >= 97 && c <= 122 { c - 32 } else { c });
    }
}
#[no_mangle] pub unsafe extern "C" fn io_copy() -> i32 {
    let mut b = [0u8; 16];
    loop {
        let n = read(0, b.as_mut_ptr(), 16);
        if n <= 0 { return n as i32; }
        if write(1, b.as_ptr(), n as usize) != n { return -2; }
    }
}
