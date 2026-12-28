//! The command-line contract: exit codes, messages and configuration.

use std::path::Path;
use std::process::Command;

struct Dir(tempfile::TempDir);

impl Dir {
    fn new(files: &[(&str, &str)]) -> Dir {
        let d = tempfile::tempdir().unwrap();
        for (name, text) in files {
            std::fs::write(d.path().join(name), text).unwrap();
        }
        Dir(d)
    }
    /// Exit code and everything printed.
    fn check(&self, args: &[&str]) -> (i32, String) {
        run(self.0.path(), args)
    }
}

fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_proof-compiler")).current_dir(dir).arg("check").args(args).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code().unwrap(), text)
}

const TWICE_RS: &str = "#[no_mangle] pub extern \"C\" fn twice(x: u32) -> u32 { x << 1 }\n";

#[test]
fn proved_exits_0() {
    let d = Dir::new(&[("a.rs", TWICE_RS), ("b.c", "unsigned twice(unsigned x) { return x + x; }")]);
    let (code, out) = d.check(&["a.rs", "b.c"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.starts_with("PROVED          twice\n"), "{out}");
}

#[test]
fn different_exits_1_with_inputs() {
    let d = Dir::new(&[("a.rs", TWICE_RS), ("b.c", "unsigned twice(unsigned x) { return x == 77 ? 0 : x * 2; }")]);
    let (code, out) = d.check(&["a.rs", "b.c", "--fn", "twice"]);
    assert_eq!(code, 1, "{out}");
    for want in ["DIFFERENT", "x = 77", "rust: returns 154", "c: returns 0", "confirmed by running both"] {
        assert!(out.contains(want), "missing {want:?} in {out}");
    }
}

#[test]
fn unsupported_exits_2_with_reason() {
    let d = Dir::new(&[
        ("a.c", "int f(int (*g)(int), int x) { return g(x); }"),
        ("b.c", "int f(int (*g)(int), int x) { return g(x) + 0; }"),
    ]);
    let (code, out) = d.check(&["a.c", "b.c"]);
    assert_eq!(code, 2, "{out}");
    assert!(out.contains("function pointer") || out.contains("indirect"), "{out}");
}

#[test]
fn output_is_part_of_the_answer() {
    let c = "int printf(const char *, ...); int f(int x) { printf(\"%d\", x); return x; }";
    let d = Dir::new(&[("a.c", c), ("same.c", c)]);
    let (code, out) = d.check(&["a.c", "same.c"]);
    assert_eq!(code, 0, "{out}");
    let puts = "int puts(const char *); int f(int x) { puts(\"hi\"); return x; }";
    let d = Dir::new(&[("a.c", puts), ("silent.c", "int f(int x) { return x; }")]);
    let (code, out) = d.check(&["a.c", "silent.c"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("not confirmed by running"), "{out}");
}

#[test]
fn loops_are_proven_by_induction() {
    let c = "unsigned f(unsigned n) { unsigned s = 0; for (unsigned i = 0; i < n; i++) s = s * 3 + i; return s; }";
    let d = Dir::new(&[("a.c", c), ("b.c", &c.replace("i < n", "i != n"))]);
    let (code, out) = d.check(&["a.c", "b.c"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("by induction"), "{out}");
}

#[test]
fn bounded_proof_exits_3() {
    // Only one side has a loop, so there is nothing to do induction over.
    let d = Dir::new(&[
        ("a.c", "unsigned f(unsigned n) { unsigned s = 0; while (n) { s ^= n * n; n--; } return s; }"),
        ("b.c", "unsigned f(unsigned n) { return n == 0 ? 0 : n == 1 ? 1 : n == 2 ? 5 : n == 3 ? 12 : n == 4 ? 28 : n == 5 ? 5 : 0; }"),
    ]);
    let (code, out) = d.check(&["a.c", "b.c", "--unwind", "4"]);
    assert_eq!(code, 3, "{out}");
    assert!(out.contains("PROVED UP TO 4") && out.contains("no proof for all inputs"), "{out}");
}

#[test]
fn no_input_within_the_bound_is_not_a_proof() {
    let c = "unsigned f(unsigned x) { do { x = x * 5 + 1; } while (x % 2 || 1); return x; }";
    let d = Dir::new(&[("a.c", c), ("b.c", &c.replace("* 5", "* 9"))]);
    let (code, out) = d.check(&["a.c", "b.c"]);
    assert_eq!(code, 2, "{out}");
}

#[test]
fn different_signatures_are_named() {
    let d = Dir::new(&[("a.rs", TWICE_RS), ("b.c", "unsigned long twice(unsigned long x) { return x + x; }")]);
    let (code, out) = d.check(&["a.rs", "b.c"]);
    assert_eq!(code, 2, "{out}");
    assert!(out.contains("(i32) -> i32") && out.contains("(i64) -> i64"), "{out}");
}

#[test]
fn missing_function_lists_what_exists() {
    let d = Dir::new(&[("a.rs", TWICE_RS), ("b.c", "int once(int x) { return x; }")]);
    let (code, out) = d.check(&["a.rs", "b.c", "--fn", "twice"]);
    assert_eq!(code, 64, "{out}");
    assert!(out.contains("no function 'twice'; found: once"), "{out}");
    assert_eq!(d.check(&["a.rs", "b.c"]).0, 64);
    assert_eq!(d.check(&["a.rs", "b.c", "--fn", "twice=once"]).0, 1);
}

#[test]
fn compiler_errors_are_shown() {
    let d = Dir::new(&[("a.rs", TWICE_RS), ("b.c", "int twice(int x) { return y; }")]);
    let (code, out) = d.check(&["a.rs", "b.c"]);
    assert_eq!(code, 64, "{out}");
    assert!(out.contains("undeclared identifier 'y'"), "{out}");
}

#[test]
fn a_new_language_needs_only_configuration() {
    // A stand-in for a new compiler: a script that emits LLVM IR for `x*N`.
    let d = Dir::new(&[
        ("a.rs", TWICE_RS),
        ("b.tiny", "twice 2\n"),
        ("wrong.tiny", "twice 3\n"),
        ("tinyc.sh", "read name n < \"$1\"\nprintf 'define i32 @%s(i32 %%x) {\\n  %%r = mul i32 %%x, %s\\n  ret i32 %%r\\n}\\n' $name $n > \"$2\"\n"),
        ("proof-compiler.toml", "[language.tiny]\nextensions = [\"tiny\"]\nir = [\"sh\", \"tinyc.sh\", \"{input}\", \"{output}\"]\n"),
    ]);
    let (code, out) = d.check(&["a.rs", "b.tiny"]);
    assert_eq!(code, 0, "{out}");
    let (code, out) = d.check(&["a.rs", "wrong.tiny"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("not confirmed by running: tiny has no 'shared' command"), "{out}");
}

#[test]
fn unknown_extension_and_missing_compiler() {
    let d = Dir::new(&[
        ("a.rs", TWICE_RS),
        ("b.xyz", ""),
        ("b.nope", ""),
        ("proof-compiler.toml", "[language.nope]\nextensions = [\"nope\"]\nir = [\"no-such-compiler\", \"{input}\"]\n"),
    ]);
    let (code, out) = d.check(&["a.rs", "b.xyz"]);
    assert_eq!(code, 64);
    assert!(out.contains("no language is configured"), "{out}");
    let (code, out) = d.check(&["a.rs", "b.nope"]);
    assert_eq!(code, 64);
    assert!(out.contains("no-such-compiler"), "{out}");
}

#[test]
fn proven_functions_are_reused_in_callers() {
    // Too hard to multiply out, so the caller is only provable through its callee.
    let a = "__attribute__((noinline)) unsigned g(unsigned x) { return x * x * x + x; }
             unsigned f(unsigned x, unsigned y) { return g(x) * g(y) + g(x ^ y); }";
    let b = "__attribute__((noinline)) unsigned g(unsigned x) { return x + x * x * x; }
             unsigned f(unsigned x, unsigned y) { unsigned t = g(y ^ x); return t + g(y) * g(x); }";
    let d = Dir::new(&[("a.c", a), ("b.c", b)]);
    let (code, out) = d.check(&["a.c", "b.c"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("using the proof of g"), "{out}");
}

#[test]
fn reused_proofs_do_not_cause_false_differences() {
    // `f` differs only if `g` is treated as an arbitrary function.
    let a = "__attribute__((noinline)) unsigned g(unsigned x) { return x & 7; }
             unsigned f(unsigned x) { return g(x) > 7; }";
    let b = "__attribute__((noinline)) unsigned g(unsigned x) { return x % 8; }
             unsigned f(unsigned x) { return g(x) & 0; }";
    let d = Dir::new(&[("a.c", a), ("b.c", b)]);
    let (code, out) = d.check(&["a.c", "b.c", "--opt-level", "0"]);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn recursion_is_handled() {
    let c = "unsigned f(unsigned char n) { n &= 15; return n ? f(n - 1) * 3 + n : 1; }";
    let d = Dir::new(&[("a.c", c), ("b.c", &c.replace("f(n - 1) * 3 + n", "n + 3 * f(n - 1)"))]);
    let (code, out) = d.check(&["a.c", "b.c", "--opt-level", "0"]);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn the_time_limit_covers_every_phase() {
    let c = "unsigned f(unsigned n) { return n ? f(n - 1) * 3 + f(n / 2) : 1; }";
    let d = Dir::new(&[("a.c", c), ("b.c", &c.replace("3 +", "5 +"))]);
    let begun = std::time::Instant::now();
    d.check(&["a.c", "b.c", "--opt-level", "0", "--unwind", "300", "--timeout", "2"]);
    assert!(begun.elapsed().as_secs() < 15, "{:?}", begun.elapsed());
}
