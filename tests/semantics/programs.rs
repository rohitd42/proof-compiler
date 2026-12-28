#[no_mangle] pub extern "C" fn checked_ops(a: i32, b: i32) -> i32 { (a + 1) * (b - 1) }
#[no_mangle] pub extern "C" fn checked_neg(a: i64) -> i64 { -a }
#[no_mangle] pub extern "C" fn checked_shift(a: u32, b: u32) -> u32 { a << b }
#[no_mangle] pub extern "C" fn division(a: i32, b: i32) -> i32 { a / b + a % b }
#[no_mangle] pub extern "C" fn euclid(a: i32, b: i8) -> i32 { a.rem_euclid(b as i32) }
#[no_mangle] pub extern "C" fn wrapping(a: u64, b: u64) -> u64 { a.wrapping_mul(b).rotate_right(7) ^ a.wrapping_sub(b) }
#[no_mangle] pub extern "C" fn saturating(a: i16, b: i16) -> i16 { a.saturating_mul(b).saturating_sub(100) }
#[no_mangle] pub extern "C" fn bits(x: u32) -> u32 { x.leading_zeros() * 100 + x.trailing_zeros() + (x.count_ones() << 16) }
#[no_mangle] pub extern "C" fn options(a: u32, b: u32) -> u32 { a.checked_sub(b).and_then(|x| x.checked_mul(3)).unwrap_or(12345) }
#[no_mangle] pub extern "C" fn unwraps(a: u8, b: u8) -> u8 { a.checked_add(b).unwrap() }
#[no_mangle] pub extern "C" fn power(a: u32, b: u8) -> u32 { a.wrapping_pow((b & 7) as u32) }
#[no_mangle] pub extern "C" fn chars(b: u8) -> bool { b.is_ascii_alphanumeric() || b == b'_' }
#[no_mangle] pub extern "C" fn widening(a: u64, b: u64) -> u64 { ((a as u128 * b as u128) >> 64) as u64 }

#[repr(C)]
pub struct Point { x: i32, y: i32, name: u8 }

#[derive(Clone, Copy)]
enum Shape { Dot, Line(u32), Rect { w: u16, h: u16 } }

#[inline(never)]
fn make(kind: u8, v: u32) -> Shape {
    match kind % 3 { 0 => Shape::Dot, 1 => Shape::Line(v), _ => Shape::Rect { w: v as u16, h: (v >> 16) as u16 } }
}
#[no_mangle]
pub extern "C" fn enums(kind: u8, v: u32) -> u32 {
    match make(kind, v) { Shape::Dot => 1, Shape::Line(l) => l ^ 5, Shape::Rect { w, h } => w as u32 * h as u32 }
}
#[no_mangle]
pub extern "C" fn array_index(x: u32, i: u8) -> u32 {
    let mut t = [x, 2, 3, 4, 5];
    t[(x % 5) as usize] = 9;
    t[i as usize]
}
#[no_mangle]
pub extern "C" fn fixed_loop(x: u32) -> u32 {
    let mut h = 0x811c9dc5u32;
    for i in 0..4 { h = (h ^ (x >> (8 * i) & 0xff)).wrapping_mul(16777619); }
    h
}
#[no_mangle]
pub unsafe extern "C" fn move_point(p: *mut Point, d: i32) {
    let p = &mut *p;
    p.x = p.x.wrapping_add(d);
    p.y = p.x ^ p.name as i32;
}
#[no_mangle]
pub unsafe extern "C" fn maximum(p: *const i32, n: usize) -> i32 {
    let mut best = i32::MIN;
    let mut i = 0;
    while i < n { best = best.max(*p.add(i)); i += 1; }
    best
}
#[no_mangle]
pub unsafe extern "C" fn slice_sum(p: *const u16, n: usize) -> u32 {
    std::slice::from_raw_parts(p, n).iter().map(|&x| x as u32).sum()
}
#[no_mangle]
pub unsafe extern "C" fn rotate_buffer(p: *mut u8, n: usize) {
    if n == 0 { return; }
    let first = *p;
    for i in 1..n { *p.add(i - 1) = *p.add(i); }
    *p.add(n - 1) = first;
}
#[no_mangle]
pub extern "C" fn collatz(x: u8) -> u32 {
    let (mut x, mut steps) = (x as u32 % 12 + 1, 0);
    while x != 1 { x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 }; steps += 1; }
    steps
}

#[no_mangle] pub extern "C" fn float_steps(a: f64, b: f32, c: i32) -> f64 { a.abs().sqrt() * b as f64 - c as f64 / 3.0 + b.floor() as f64 }
#[no_mangle] pub extern "C" fn float_casts(a: f64, b: i64) -> i64 { (a as i64).wrapping_add(b as f32 as i64) ^ (a as f32).to_bits() as i64 }
#[no_mangle] pub extern "C" fn float_limits(a: f32, b: f32) -> f32 { a.max(b).min(100.0).clamp(-5.0, 50.0) }
#[no_mangle] pub extern "C" fn boxed_pair(a: u32, b: u32) -> u32 {
    let x = Box::new([a, b]);
    let y = Box::new(x[1]);
    x[0].wrapping_mul(7) ^ *y
}
