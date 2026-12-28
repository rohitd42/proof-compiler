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
        if name == "heap_squares" {
            // Rust's allocation code is only inlined from -O2.
            assert!(matches!(r.verdict, Verdict::Unknown(_)));
            continue;
        }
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
