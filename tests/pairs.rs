//! Known answers: pairs of C and Rust functions that are equal, or are not.

mod common;
use common::*;
use proof_compiler::equiv::{Options, Report, Verdict};
use std::collections::BTreeMap;

fn run(name: &str, opt: &str, opts: &Options) -> BTreeMap<String, Report> {
    check_programs(&compile(&format!("pairs/{name}.rs"), opt), &compile(&format!("pairs/{name}.c"), opt), opts)
}

/// Loops whose length depends on an unlimited input can only be bounded.
const BOUNDED: [&str; 5] = ["sum", "find", "fill", "factorial", "same_bytes"];

fn equal_at(opt: &str) {
    let reports = run("equal", opt, &options());
    assert_eq!(reports.len(), 25);
    for (name, r) in reports {
        match r.verdict {
            Verdict::Proved => assert!(!BOUNDED.contains(&name.as_str()), "{name} cannot be fully proven"),
            Verdict::ProvedUpTo(_) if BOUNDED.contains(&name.as_str()) => {}
            v => panic!("{name} at -O{opt}: {v:?}"),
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
