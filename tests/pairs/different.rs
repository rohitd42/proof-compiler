// Every function here differs from its namesake in different.c on some input.

#[no_mangle] pub extern "C" fn average_overflows(a: u32, b: u32) -> u32 { a.wrapping_add(b) / 2 }
#[no_mangle] pub extern "C" fn signed_shift(x: i32) -> i32 { x >> 4 }
#[no_mangle] pub extern "C" fn one_value_off(x: u32) -> u32 { x }
#[no_mangle] pub extern "C" fn division_rounds(x: i32) -> i32 { x / 2 }
#[no_mangle] pub extern "C" fn sign_extension(x: u8) -> i32 { x as i32 }
#[no_mangle] pub extern "C" fn comparison_edge(x: i32) -> bool { x > 1000 }
#[no_mangle] pub extern "C" fn misses_panic(i: u8) -> u8 { [10u8, 20, 30][i as usize] }

#[no_mangle]
pub unsafe extern "C" fn off_by_one(p: *const i32, n: usize) -> i32 {
    (0..n).fold(0i32, |a, i| a.wrapping_add(*p.add(i)))
}
#[no_mangle]
pub unsafe extern "C" fn extra_write(p: *mut u8) { *p = 1; }
#[no_mangle]
pub unsafe extern "C" fn aliasing_matters(a: *mut i32, b: *mut i32) {
    *a = a.read().wrapping_add(*b);
    *a = a.read().wrapping_add(*b);
}
#[no_mangle]
pub unsafe extern "C" fn fifth_element(p: *const u8) -> u8 {
    (0..5).fold(0u8, |a, i| a ^ *p.add(i))
}

// Defined in Rust, undefined in C.
#[no_mangle] pub extern "C" fn undefined_overflow(a: i32, b: i32) -> i32 { a + b }
#[no_mangle] pub extern "C" fn undefined_division(a: u32, b: u32) -> u32 { a / b }
#[no_mangle] pub extern "C" fn undefined_shift(a: u32, b: u32) -> u32 { a.wrapping_shl(b) }
