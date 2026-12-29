//! Known answers: pairs of C and Rust functions that are equal, or are not.

mod common;
use common::*;
use proof_compiler::equiv::{Options, Report, Verdict};
use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard};

/// One check already uses many cores. Several at once only compete for them, and
/// then hit time limits, so tests take turns.
fn turn() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(|e| e.into_inner())
}

fn run(name: &str, opt: &str, opts: &Options) -> BTreeMap<String, Report> {
    let _turn = turn();
    check_programs(&compile(&format!("pairs/{name}.rs"), opt), &compile(&format!("pairs/{name}.c"), opt), opts)
}

fn all_proven(name: &str, count: usize, opt: &str) {
    let reports = run(name, opt, &options());
    assert_eq!(reports.len(), count);
    let failed: Vec<_> = reports.iter().filter(|(_, r)| r.verdict != Verdict::Proved).collect();
    assert!(failed.is_empty(), "{name} at -O{opt}: {failed:#?}");
}

fn equal_at(opt: &str) {
    let reports = run("equal", opt, &options());
    assert_eq!(reports.len(), 25);
    for (name, r) in reports {
        // Rust calls the C library here and C has a loop, so there is no pair of
        // loops to do induction over.
        let want = if name == "same_bytes" { Verdict::ProvedUpTo(8) } else { Verdict::Proved };
        assert_eq!(r.verdict, want, "{name} at -O{opt}: {:?}", r.limit);
    }
}

/// Loops, recursion, floats, heap, globals and I/O.
#[test]
fn extended_equal_pairs_at_o1() {
    let reports = run("extended_equal", "1", &options());
    assert_eq!(reports.len(), 36);
    for (name, r) in reports {
        assert_eq!(r.verdict, Verdict::Proved, "{name}: {:?}", r.limit);
        assert!(!name.starts_with("loop") && !name.starts_with("recursive") || r.by_induction, "{name}");
    }
}

#[test]
fn extended_equal_pairs_at_o2() {
    all_proven("extended_equal", 36, "2");
}

fn extended_different_at(opt: &str) {
    let reports = run("extended_different", opt, &options());
    assert_eq!(reports.len(), 24);
    for (name, r) in reports {
        let Verdict::Different(c) = r.verdict else { panic!("{name} at -O{opt}: {:?}", r.verdict) };
        let unseen = ["heap", "global", "io"].iter().any(|p| name.starts_with(p));
        assert_eq!(c.unconfirmed.is_some(), unseen, "{name}: {c:?}");
        if !name.contains("less") && !c.undefined {
            assert_ne!(c.results[0], c.results[1], "{name} does not say what differs");
        }
    }
}

#[test]
fn extended_different_pairs_at_o1() {
    extended_different_at("1");
}

#[test]
fn extended_different_pairs_at_o2() {
    extended_different_at("2");
}

#[test]
fn functions_defined_nowhere() {
    for (name, r) in run("external", "1", &options()) {
        match r.verdict {
            Verdict::Proved => assert!(name.starts_with("same"), "{name}"),
            Verdict::Different(_) => assert!(name.starts_with("different"), "{name}"),
            v => panic!("{name}: {v:?}"),
        }
    }
}

#[test]
fn equal_pairs_at_o1() {
    equal_at("1");
}

#[test]
fn equal_pairs_at_o2() {
    equal_at("2");
}

fn different_at(opt: &str) {
    let reports = run("different", opt, &options());
    assert_eq!(reports.len(), 14);
    for (name, r) in reports {
        let Verdict::Different(c) = r.verdict else { panic!("{name} at -O{opt}: {:?}", r.verdict) };
        assert_eq!(c.unconfirmed, None, "{name}");
        assert_eq!(c.undefined, name.starts_with("undefined") || name == "fifth_element" && c.undefined, "{name}: {c:?}");
    }
}

#[test]
fn different_pairs_at_o0() {
    different_at("0");
}

#[test]
fn different_pairs_at_o1() {
    different_at("1");
}

#[test]
fn different_pairs_at_o2() {
    different_at("2");
}

#[test]
fn undefined_inputs_can_be_ignored() {
    let reports = run("different", "1", &Options { ignore_undefined: true, ..options() });
    for name in ["undefined_overflow", "undefined_division", "undefined_shift"] {
        assert_eq!(reports[name].verdict, Verdict::Proved, "{name}");
    }
    assert!(matches!(reports["signed_shift"].verdict, Verdict::Different(_)));
}

/// Differences that only careful induction notices: far beyond the loop bound, or
/// only in whether the function ends.
#[test]
fn traps_are_not_proven() {
    let [a, b] = ["pairs/traps_a.ll", "pairs/traps_b.ll"].map(|f| compile(f, "0"));
    let opts = Options { timeout: std::time::Duration::from_secs(10), ..options() };
    let pairs = proof_compiler::suite::shared_functions(&a.module, &b.module);
    let _turn = turn();
    let reports = check_pairs(&a, &b, pairs, &opts);
    assert_eq!(reports.len(), 11);
    for (name, r) in reports {
        assert_ne!(r.verdict, Verdict::Proved, "{name}");
    }
}

fn proven(v: &Verdict) -> bool {
    matches!(v, Verdict::Proved | Verdict::ProvedUpTo(_))
}

fn features_at(opt: &str) {
    let reports = run("features", opt, &options());
    assert_eq!(reports.len(), 33);
    for (name, r) in reports {
        if name.starts_with("same") {
            assert_eq!(r.verdict, Verdict::Proved, "{name} at -O{opt}");
        } else {
            assert!(!proven(&r.verdict), "{name} at -O{opt}: {:?}", r.verdict);
        }
        // Printing is harmless, so these are run for real.
        if ["different_print", "different_side", "different_marks", "different_nan"].contains(&name.as_str()) {
            let Verdict::Different(c) = &r.verdict else { panic!("{name}: {:?}", r.verdict) };
            assert_eq!(c.unconfirmed, None, "{name}");
            assert_ne!(c.results[0], c.results[1], "{name}");
        }
    }
}

/// Function pointers, threads, volatile memory, printing, shared local data.
#[test]
fn features_at_o1() {
    features_at("1");
}

#[test]
fn features_at_o2() {
    features_at("2");
}

fn some_loops(prefix: &str, count: usize, seconds: u64) -> BTreeMap<String, Report> {
    let [a, b] = ["pairs/loops.rs", "pairs/loops.c"].map(|f| compile(f, "1"));
    let mut pairs = proof_compiler::suite::shared_functions(&a.module, &b.module);
    pairs.retain(|p| p.0.starts_with(prefix));
    assert_eq!(pairs.len(), count);
    let _turn = turn();
    check_pairs(&a, &b, pairs, &Options { timeout: std::time::Duration::from_secs(seconds), ..options() })
}

/// In opposite order, two at a time, or as a formula.
#[test]
fn loops_that_do_not_match_trip_for_trip() {
    for (name, r) in some_loops("same", 9, 60) {
        // Older solvers do not get far with products.
        if name != "same_triangle" || cfg!(feature = "download-z3") {
            assert_eq!(r.verdict, Verdict::Proved, "{name}: {:?}", r.limit);
        }
    }
}

/// Those rules must not claim too much.
#[test]
fn differences_far_out_are_not_missed() {
    for (name, r) in some_loops("far", 8, 8) {
        assert_ne!(r.verdict, Verdict::Proved, "{name}");
    }
}

#[test]
fn vectors() {
    ir_pair("vectors", 5);
}

#[test]
fn exceptions_and_integers_as_pointers() {
    ir_pair("unwind", 4);
}

fn ir_pair(file: &str, count: usize) {
    let [a, b] = ["a", "b"].map(|side| compile(&format!("pairs/{file}_{side}.ll"), "0"));
    let _turn = turn();
    let reports = check_programs(&a, &b, &options());
    assert_eq!(reports.len(), count);
    for (name, r) in reports {
        assert_eq!(r.verdict == Verdict::Proved, name.starts_with("same"), "{name}: {:?}", r.verdict);
    }
}

/// Plain loops against what clang's vectoriser makes of them.
#[test]
fn vectorised_loops() {
    let [a, b] = ["pairs/vector_loops.c", "pairs/vector_loops.ll"].map(|f| compile(f, "1"));
    let _turn = turn();
    let reports = check_programs(&a, &b, &options());
    assert_eq!(reports.len(), 3);
    for (name, r) in reports {
        assert_eq!(r.verdict, Verdict::Proved, "{name}: {:?}", r.limit);
    }
}

/// Raising a flag before the data is there only matters to other threads.
#[test]
fn other_threads_are_ignored_only_on_request() {
    let [a, b] = ["pairs/features.rs", "pairs/features.c"].map(|f| compile(f, "1"));
    let pair = || vec![("different_publish".to_string(), "different_publish".to_string())];
    let _turn = turn();
    let Verdict::Unknown(why) = &check_pairs(&a, &b, pair(), &options())["different_publish"].verdict else { panic!("claims too much") };
    assert!(why.contains("--single-thread"), "{why}");
    let alone = check_pairs(&a, &b, pair(), &Options { single_thread: true, ..options() });
    assert_eq!(alone["different_publish"].verdict, Verdict::Proved);
    assert!(alone["different_publish"].assumptions.iter().any(|a| a.contains("other thread")));
}

/// Checks two files against each other: `different` functions must not be proven,
/// and `same` ones must be.
fn audited(a: &str, b: &str, opt: &str, count: usize) -> BTreeMap<String, Report> {
    let [a, b] = [a, b].map(|f| compile(&format!("pairs/{f}"), opt));
    let _turn = turn();
    let reports = check_programs(&a, &b, &Options { timeout: std::time::Duration::from_secs(10), ..options() });
    let mut wrong = vec![];
    for (name, r) in &reports {
        let fine = match name.split('_').next().unwrap() {
            // What differs in these is only seen with long copies.
            "different" if name.ends_with("overlap") || name.ends_with("order_of_bytes") => r.verdict != Verdict::Proved,
            "different" => !proven(&r.verdict),
            "bounded" => matches!(r.verdict, Verdict::ProvedUpTo(_)),
            _ => r.verdict == Verdict::Proved,
        };
        if !fine {
            wrong.push(format!("{name}: {:?} {:?}", r.verdict, r.limit));
        }
    }
    assert!(wrong.is_empty(), "{} wrong\n{}", wrong.len(), wrong.join("\n"));
    assert_eq!(reports.len(), count);
    reports
}

fn is_different(r: &Report) -> bool {
    matches!(r.verdict, Verdict::Different(_))
}

/// An audit of the checker found these; see the comments in the files.
#[test]
fn audited_c() {
    let reports = audited("audit_a.c", "audit_b.c", "1", 41);
    for name in ["exit_code", "quick_exit", "death", "count", "high_address", "start"] {
        let name = format!("different_{name}");
        assert!(is_different(&reports[&name]), "{name}: {:?}", reports[&name].verdict);
    }
    let Verdict::Unknown(why) = &reports["different_fence"].verdict else { panic!("only another thread can tell") };
    assert!(why.contains("--single-thread"), "{why}");
    let says = |name: &str, what: &str| reports[name].assumptions.iter().any(|a| a.contains(what));
    assert!(says("noted_same_value", "may also be written"));
    assert!(!says("silent_same_value", "may also be written"));
    assert!(reports["noted_overlap"].by_induction && says("noted_overlap", "a and b do not overlap"));
}

#[test]
fn audited_rust() {
    let reports = audited("audit_a.rs", "audit_b.rs", "1", 8);
    for name in ["different_exit", "different_own_handler", "different_plus"] {
        assert!(is_different(&reports[name]), "{name}: {:?}", reports[name].verdict);
    }
}

#[test]
fn audited_exceptions() {
    audited("caught_a.ll", "caught_b.ll", "1", 8);
}

#[test]
fn audited_numbers() {
    // Whether a run confirms the differences depends on the inputs the solver picks.
    for opt in ["0", "1"] {
        audited("numbers_a.c", "numbers_b.c", opt, 6);
    }
}

/// Results that the compiler may still choose, for a processor that can fuse.
#[test]
fn audited_flags() {
    audited("flags_a.ll", "flags_b.ll", "1", 5);
}

/// Separate things can still have the same address, one after the other or merged.
#[test]
fn audited_addresses() {
    let reports = audited("addresses_a.c", "addresses_b.c", "0", 7);
    for name in ["different_reused_heap", "different_loop_heap", "different_loop_leak"] {
        assert!(is_different(&reports[name]), "{name}: {:?}", reports[name].verdict);
    }
    audited("addresses_a.ll", "addresses_b.ll", "1", 7);
}

#[test]
fn endless_time_limit() {
    let [a, b] = ["pairs/equal.rs", "pairs/equal.c"].map(|f| compile(f, "1"));
    let pair = vec![("average".to_string(), "average".to_string())];
    let _turn = turn();
    let r = check_pairs(&a, &b, pair, &Options { timeout: std::time::Duration::from_secs(u64::MAX), ..options() });
    assert_eq!(r["average"].verdict, Verdict::Proved);
}
