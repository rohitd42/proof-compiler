fn handle_error(code: i32) -> ! { std::process::exit(code) }
#[no_mangle] pub extern "C" fn different_exit(x: i32) -> i32 { if x == 7 { std::process::exit(0) } x }
#[no_mangle] pub extern "C" fn different_own_handler(x: i32) -> i32 { if x == 7 { handle_error(4) } x }
#[no_mangle] pub extern "C" fn same_panic(x: i32) -> i32 { if x == 7 { std::process::abort() } x }
extern "C" { fn exit(code: i32) -> !; }
#[no_mangle] pub extern "C" fn same_exit(x: i32) -> i32 { if x == 7 { unsafe { exit(1) } } x }
#[no_mangle] pub extern "C" fn same_library_panics(v: &[i32; 4], i: usize, o: Option<&i32>) -> i32 { let Some(o) = o else { panic!("none") }; let r = v.get(i).expect("index"); *r + *o + (4 - i as i32) }
#[no_mangle] pub extern "C" fn different_plus(x: u32) { println!("{:x}", x) }
#[no_mangle] pub extern "C" fn different_plus_before_mark(x: u32) { println!("0x{:+x}", x) }
#[no_mangle] pub extern "C" fn same_plus(x: u32) { print!("{:+x}\n", x) }
