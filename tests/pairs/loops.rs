//! Loops that do not match trip for trip. `same_` pairs are equal, `far_` ones
//! differ only after more trips than are ever tried, or never end.
macro_rules! up { ($i:ident, $n:expr, $b:block) => {{ let mut $i = 0; while $i < $n { $b; $i += 1; } }} }
#[no_mangle] pub unsafe extern "C" fn same_sum(p: *const u32, n: usize) -> u32 { let mut s = 0u32; up!(i, n, { s = s.wrapping_add(*p.add(i)) }); s }
#[no_mangle] pub unsafe extern "C" fn same_xor(p: *const u32, n: u32) -> u32 { let mut s = 0u32; up!(i, n, { s ^= (*p.add(i as usize)).wrapping_mul(i | 1) }); s }
#[no_mangle] pub unsafe extern "C" fn same_max(p: *const u32, n: usize) -> u32 { let mut s = 0u32; up!(i, n, { if *p.add(i) > s { s = *p.add(i) } }); s }
#[no_mangle] pub unsafe extern "C" fn same_fill(p: *mut u32, n: usize) { up!(i, n, { *p.add(i) = i as u32 }); }
#[no_mangle] pub unsafe extern "C" fn same_triple(p: *mut u32, n: usize) { up!(i, n, { *p.add(i) = (*p.add(i)).wrapping_mul(3) }); }
#[no_mangle] pub unsafe extern "C" fn same_by_twos(p: *const u32, n: usize) -> u32 { let mut s = 0u32; let mut i = 0; while i + 1 < n { s = s.wrapping_add(*p.add(i)).wrapping_add(*p.add(i + 1)); i += 2; } if i < n { s = s.wrapping_add(*p.add(i)); } s }
#[no_mangle] pub unsafe extern "C" fn same_choice(p: *const u32, n: usize, m: bool) -> u32 { let mut s = 0u32; if m { up!(i, n, { s = s.wrapping_add(*p.add(i)) }) } else { up!(i, n, { s ^= *p.add(i) }) } s }
#[no_mangle] pub extern "C" fn same_square(n: u32) -> u32 { let mut s = 0u32; up!(i, n, { s = s.wrapping_add(2 * (i & 0x7fff_ffff)).wrapping_add(if i >> 31 == 0 { 1 } else { 1 }) }); s }
#[no_mangle] pub extern "C" fn same_triangle(n: u32) -> u32 { let mut s = 0u32; up!(i, n, { s = s.wrapping_add(i) }); s }

#[no_mangle] pub unsafe extern "C" fn far_sum(p: *const u32, n: usize) -> u32 { let mut s = 0u32; up!(i, n, { s = s.wrapping_add(*p.add(i)) }); s }
#[no_mangle] pub unsafe extern "C" fn far_fill(p: *mut u32, n: usize) { up!(i, n, { *p.add(i) = 7 }); }
#[no_mangle] pub unsafe extern "C" fn far_order(p: *const u32, n: usize) -> u32 { let mut s = 0u32; up!(i, n, { if i > 50 { s = s.wrapping_mul(3) } s = s.wrapping_add(*p.add(i)) }); s }
#[no_mangle] pub unsafe extern "C" fn far_overlap(p: *mut u32, n: usize) { up!(i, n, { *p.add(i & 63) = i as u32 }); }
#[no_mangle] pub unsafe extern "C" fn far_by_twos(p: *const u32, n: usize) -> u32 { let mut s = 0u32; let mut i = 0; while i + 1 < n { s = s.wrapping_add(*p.add(i)).wrapping_add(*p.add(i + 1)); i += 2; } if i < n && i != 100 { s = s.wrapping_add(*p.add(i)); } s }
#[no_mangle] pub extern "C" fn far_formula(n: u32, k: u32) -> u32 { let mut s = 0u32; let mut i = n; while i != 0 { s = (s ^ k).wrapping_add(k) ^ k; i -= 1; } s }
#[no_mangle] pub extern "C" fn far_endless(n: u32, m: u32) -> u32 { let mut i = n; while i != 0 && i != 0x1234_5678 { i = i.wrapping_mul(m) ^ 0x10; } 0 }
#[no_mangle] pub extern "C" fn far_odd(n: u32) -> u32 { let mut i = n; while i != 0 { i = i.wrapping_add(2); } 0 }
