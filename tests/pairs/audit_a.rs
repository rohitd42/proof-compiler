// Against audit_b.rs: what an audit found that only Rust can say.
fn handle_error(code: i32) -> ! { std::process::exit(code) }
#[no_mangle] pub extern "C" fn different_exit(x: i32) -> i32 { if x == 7 { std::process::exit(1) } x }
#[no_mangle] pub extern "C" fn different_own_handler(x: i32) -> i32 { if x == 7 { handle_error(3) } x }
#[no_mangle] pub extern "C" fn same_panic(x: i32) -> i32 { if x == 7 { panic!("seven") } x }
#[no_mangle] pub extern "C" fn same_exit(x: i32) -> i32 { if x == 7 { std::process::exit(1) } x }
#[no_mangle] pub extern "C" fn same_library_panics(v: &[i32; 4], i: usize, o: Option<&i32>) -> i32 { v[i] + *o.unwrap() + v[i..].len() as i32 }
#[no_mangle] pub extern "C" fn different_plus(x: u32) { println!("{:+x}", x) }
#[no_mangle] pub extern "C" fn different_plus_before_mark(x: u32) { println!("{:+#x}", x) }
#[no_mangle] pub extern "C" fn same_plus(x: u32) { println!("{:+x}", x) }
