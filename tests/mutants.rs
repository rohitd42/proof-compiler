//! Breaks one side of known-equal pairs, one token at a time. If a broken version
//! is still reported as proven, running both on many inputs must agree with that.

mod common;
use common::*;
use proof_compiler::equiv::{Options, Verdict, narrow, native_input};
use proof_compiler::ir::Type;
use proof_compiler::languages::Program;
use proof_compiler::replay::{self, Native};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

const SWAPS: [(&str, &str); 22] = [
    (" + ", " - "), (" - ", " + "), (" < ", " <= "), (" > ", " >= "), (" >= ", " > "), (" == ", " != "),
    (" & ", " | "), (" | ", " & "), (" ^ ", " | "), (" << ", " >> "), (" >> ", " << "), (" && ", " || "),
    (" || ", " && "), (" ? ", " ? 1 + "), ("++", "--"), ("(int64_t)", ""), ("uint8_t i", "int8_t i"),
    ("0", "1"), ("1", "2"), ("8", "7"), ("p[1]", "p[0]"), ("else ", ""),
];

/// Every single-token change, one mutant per function body it falls in.
fn mutants(source: &str) -> Vec<(String, String)> {
    let start = source.find("uint32_t average").unwrap();
    let (head, body) = source.split_at(start);
    let mut out = vec![];
    // Function bodies start in column zero, so this finds each definition.
    let mut defs = vec![];
    let mut at = 0;
    for line in body.split_inclusive('\n') {
        if line.starts_with(|c: char| c.is_ascii_alphabetic()) {
            defs.push(at);
        }
        at += line.len();
    }
    defs.push(body.len());
    for w in defs.windows(2) {
        let def = &body[w[0]..w[1]];
        let open = def.find('{').unwrap();
        let name = def[..def.find('(').unwrap()].rsplit([' ', '*']).next().unwrap();
        for (from, to) in SWAPS {
            for (i, _) in def.match_indices(from).filter(|(i, _)| *i > open || from.contains("_t ")) {
                let changed = format!("{}{to}{}", &def[..i], &def[i + from.len()..]);
                out.push((name.to_string(), format!("{head}{changed}")));
            }
        }
    }
    out
}

/// Runs both versions natively; true if some input tells them apart. Inputs that
/// never finish are outside a bounded claim, and only count against a full one.
fn observably_different(a: &Program, b: &Program, name: &str, bounded: bool) -> bool {
    let (fa, fb) = (a.module.function(name).unwrap(), b.module.function(name).unwrap());
    let mut rnd = Random(4242);
    let (mut ia, mut ib) = (vec![], vec![]);
    for _ in 0..1000 {
        let memory: Vec<(u64, u8)> = (0..64).map(|k| (0x300000 + k, rnd.interesting(8) as u8)).collect();
        let args: Vec<u64> = fa
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| match p.ty {
                Type::Ptr => 0x300010 + 16 * i as u64,
                Type::Int(64) if fa.params.len() > 1 => rnd.below(5),
                // Stay within the default loop bound.
                _ if name == "factorial" => rnd.below(8),
                Type::Int(w) => rnd.interesting(w),
                _ => panic!("parameter type"),
            })
            .collect();
        ia.push(native_input(&a.module, fa, &args, &memory).unwrap());
        ib.push(native_input(&b.module, fb, &args, &memory).unwrap());
    }
    let (la, lb) = (a.library().unwrap(), b.library().unwrap());
    for (ia, ib) in ia.chunks(20).zip(ib.chunks(20)) {
        let ra = replay::run(&runner(), &la, name, ia).unwrap();
        let rb = replay::run(&runner(), &lb, name, ib).unwrap();
        for (x, y) in ra.into_iter().zip(rb) {
            if bounded && [&x, &y].contains(&&Native::TimedOut) {
                return false;
            }
            if narrow(&a.module, fa, x) != narrow(&b.module, fb, y) {
                return true;
            }
        }
    }
    false
}

#[test]
fn broken_versions_are_caught() {
    let source = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/pairs/equal.c")).unwrap();
    let rust = compile("pairs/equal.rs", "1");
    rust.library().unwrap();
    let all = mutants(&source);
    assert!(all.len() > 100, "only {} mutants", all.len());
    let next = AtomicUsize::new(0);
    let counts = [const { AtomicUsize::new(0) }; 3];
    let wrong = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get().div_ceil(2)) {
            s.spawn(|| {
                while let Some((name, text)) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
                    // Some changes do not compile; those say nothing.
                    let Ok(c) = compile_text(text, "c", "1") else { continue };
                    let opts = Options { timeout: Duration::from_secs(5), ..options() };
                    let mut r = check_pairs(&rust, &c, vec![(name.clone(), name.clone())], &opts);
                    let Some(r) = r.remove(name) else { continue };
                    match r.verdict {
                        Verdict::Different(_) => counts[0].fetch_add(1, Ordering::Relaxed),
                        Verdict::Unknown(why) => {
                            // A disagreement between model and machine is a bug here.
                            if why.contains("disagree") || why.contains("same result") {
                                wrong.lock().unwrap().push(format!("{name}: {why}\n{text}"));
                            }
                            counts[1].fetch_add(1, Ordering::Relaxed)
                        }
                        v @ (Verdict::Proved | Verdict::ProvedUpTo(_)) => {
                            if observably_different(&rust, &c, name, v != Verdict::Proved) {
                                wrong.lock().unwrap().push(format!("{name}: claimed {v:?}\n{text}"));
                            }
                            counts[2].fetch_add(1, Ordering::Relaxed)
                        }
                    };
                }
            });
        }
    });
    let [different, unknown, equal] = counts.map(|c| c.into_inner());
    eprintln!("{} mutants: {different} different, {equal} still equal, {unknown} unknown", all.len());
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} wrong verdicts\n{}", wrong.len(), wrong.join("\n---\n"));
    assert!(different > 80, "only {different} mutants were told apart");
}
