// Every function here behaves exactly like its namesake in equal.c, usually
// through a different algorithm.

#[no_mangle] pub extern "C" fn average(a: u32, b: u32) -> u32 { ((a as u64 + b as u64) / 2) as u32 }
#[no_mangle] pub extern "C" fn abs_diff(a: i32, b: i32) -> u32 { a.abs_diff(b) }
#[no_mangle] pub extern "C" fn is_power_of_two(x: u32) -> bool { x.is_power_of_two() }
#[no_mangle] pub extern "C" fn popcount(x: u32) -> u32 { x.count_ones() }
#[no_mangle] pub extern "C" fn leading_zeros(x: u32) -> u32 { x.leading_zeros() }
#[no_mangle] pub extern "C" fn reverse_bits(x: u8) -> u8 { x.reverse_bits() }
#[no_mangle] pub extern "C" fn swap_bytes(x: u32) -> u32 { x.swap_bytes() }
#[no_mangle] pub extern "C" fn rotate(x: u32, n: u32) -> u32 { x.rotate_left(n) }
#[no_mangle] pub extern "C" fn clamp(x: i32) -> i32 { x.clamp(-100, 100) }
#[no_mangle] pub extern "C" fn sign(x: i64) -> i32 { x.signum() as i32 }
#[no_mangle] pub extern "C" fn saturating(a: i32, b: i32) -> i32 { a.saturating_add(b) }
#[no_mangle] pub extern "C" fn max3(a: i32, b: i32, c: i32) -> i32 { a.max(b).max(c) }
#[no_mangle] pub extern "C" fn leap_year(y: u32) -> bool { y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) }

#[no_mangle]
pub extern "C" fn days_in_month(m: u8) -> u8 {
    match m {
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        1..=12 => 31,
        _ => 0,
    }
}

#[no_mangle]
pub extern "C" fn checked_div(a: i32, b: i32) -> i32 { a / b }

#[no_mangle]
pub extern "C" fn table_lookup(i: u8) -> u32 {
    const T: [u32; 8] = [3, 1, 4, 1, 5, 9, 2, 6];
    T[i as usize]
}

#[no_mangle]
pub unsafe extern "C" fn sum(p: *const i32, n: usize) -> i32 {
    std::slice::from_raw_parts(p, n).iter().fold(0i32, |a, &x| a.wrapping_add(x))
}

#[no_mangle]
pub unsafe extern "C" fn swap(a: *mut i32, b: *mut i32) {
    let t = *a;
    *a = *b;
    *b = t;
}

#[no_mangle]
pub unsafe extern "C" fn sort3(p: *mut u8) {
    if *p > *p.add(1) { p.swap(p.add(1)); }
    if *p.add(1) > *p.add(2) { p.add(1).swap(p.add(2)); }
    if *p > *p.add(1) { p.swap(p.add(1)); }
}

#[no_mangle]
pub unsafe extern "C" fn find(p: *const u8, n: usize, x: u8) -> isize {
    let mut i = 0;
    while i < n {
        if *p.add(i) == x { return i as isize; }
        i += 1;
    }
    -1
}

#[no_mangle]
pub unsafe extern "C" fn fill(p: *mut u16, n: usize, x: u16) {
    for i in 0..n { *p.add(i) = x; }
}

#[no_mangle]
pub extern "C" fn factorial(n: u32) -> u32 {
    if n <= 1 { 1 } else { n.wrapping_mul(factorial(n - 1)) }
}

#[no_mangle]
pub extern "C" fn crc8(byte: u8) -> u8 {
    let mut c = byte;
    for _ in 0..8 { c = if c & 0x80 != 0 { (c << 1) ^ 0x07 } else { c << 1 }; }
    c
}

#[no_mangle]
pub extern "C" fn gcd(mut a: u8, mut b: u8) -> u8 {
    while b != 0 { (a, b) = (b, a % b); }
    a
}

#[no_mangle]
pub unsafe extern "C" fn same_bytes(p: *const u8, q: *const u8, n: usize) -> bool {
    std::slice::from_raw_parts(p, n) == std::slice::from_raw_parts(q, n)
}
