//! Functions defined nowhere: they do the same thing whoever calls them.
extern "C" {
    fn next_event(kind: i32) -> i32;
    fn update(p: *mut u32, by: u32);
}
#[no_mangle] pub unsafe extern "C" fn same_events(n: u32) -> i32 {
    let mut s = 0i32;
    for i in 0..n { s = s.wrapping_add(next_event(i as i32)); }
    s
}
#[no_mangle] pub unsafe extern "C" fn same_memory(p: *mut u32) -> u32 { update(p, 3); *p }
#[no_mangle] pub unsafe extern "C" fn different_order(a: i32, b: i32) { next_event(a); next_event(b); }
#[no_mangle] pub unsafe extern "C" fn different_memory(p: *mut u32) -> u32 { let v = *p; update(p, 3); v }
