#[no_mangle]
pub extern "C" fn average(a: u32, b: u32) -> u32 {
    a.wrapping_add(b) / 2
}

#[no_mangle]
pub extern "C" fn popcount(x: u32) -> u32 {
    x.count_ones()
}

#[no_mangle]
pub unsafe extern "C" fn sum(p: *const i32, n: usize) -> i32 {
    std::slice::from_raw_parts(p, n).iter().fold(0, |a, &x| a.wrapping_add(x))
}

#[no_mangle]
pub extern "C" fn add(a: i32, b: i32) -> i32 {
    a + b
}
