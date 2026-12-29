//! Breaks one side of known-equal pairs, one token at a time. If a broken version
//! is still reported as proven, running both on many inputs must agree with that.

mod common;
use common::*;
use proof_compiler::equiv::{Options, Predicted, Predictor, Side, Verdict, narrow, native_input};
use proof_compiler::ir::Type;
use proof_compiler::languages::Program;
use proof_compiler::replay::{self, Native};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

const SWAPS: [(&str, &str); 42] = [
    (" + ", " - "), (" - ", " + "), (" < ", " <= "), (" > ", " >= "), (" >= ", " > "), (" == ", " != "),
    (" & ", " | "), (" | ", " & "), (" ^ ", " | "), (" << ", " >> "), (" >> ", " << "), (" && ", " || "),
    (" || ", " && "), (" ? ", " ? 1 + "), ("++", "--"), ("(int64_t)", ""), ("uint8_t i", "int8_t i"),
    ("0", "1"), ("1", "2"), ("8", "7"), ("p[1]", "p[0]"), ("else ", ""),
    (" * ", " + "), (" += ", " -= "), (" *= ", " += "), (" / ", " * "), ("s += ", "s = "),
    // For loops that run backwards or in larger steps.
    ("(n--)", "(n-- > 1)"), ("(n--)", "(n && n-- != 3)"), ("(n--)", "(n-- && n != 4)"), ("p[n]", "p[n / 2]"), ("p[n]", "p[n ^ 1]"),
    ("p[i]", "p[i / 2]"), ("p[i]", "p[i ^ 1]"), ("+= p", "^= p"), ("^= p", "+= p"), ("s = 0", "s = n > 5"), ("= n;", "= n + (n == 6);"),
    ("*= 3", "+= n * 3"), ("s += p", "s += s ^ p"), ("n * n", "n * (n ^ (n > 6))"), ("s = p[n]", "s = n"),
];

/// Every single-token change, one mutant per function body it falls in.
fn mutants(source: &str, first: &str) -> Vec<(String, String)> {
    let start = source.find(first).unwrap();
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
        let (Some(open), Some(params)) = (def.find('{'), def.find('(')) else { continue };
        if params > open {
            continue;
        }
        let name = def[..params].rsplit([' ', '*']).next().unwrap();
        for (from, to) in SWAPS {
            for (i, _) in def.match_indices(from).filter(|(i, _)| *i > open || from.contains("_t ")) {
                let changed = format!("{}{to}{}", &def[..i], &def[i + from.len()..]);
                out.push((name.to_string(), format!("{head}{changed}")));
            }
        }
    }
    out
}

/// Runs both versions natively; true if some input covered by the claim tells
/// them apart.
fn observably_different(a: &Program, b: &Program, name: &str, bound: Option<u32>) -> bool {
    let (fa, fb) = (a.module.function(name).unwrap(), b.module.function(name).unwrap());
    let mut rnd = Random(4242);
    let (mut ia, mut ib) = (vec![], vec![]);
    // A bounded claim is only about inputs that keep both versions within it.
    let models = bound.map(|n| {
        [a, b].map(|p| Predictor::new(Side { label: "x", module: &p.module, function: name, library: None }, n).unwrap())
    });
    let covered = |args: &[u64], memory: &[(u64, u8)]| {
        models.iter().flatten().all(|m| m.predict(args, memory).is_some_and(|r| r != Predicted::Unknown))
    };
    for _ in 0..if bound.is_some() { 200 } else { 1000 } {
        let memory: Vec<(u64, u8)> = (0..64).map(|k| (0x300000 + k, rnd.interesting(8) as u8)).collect();
        let args: Vec<u64> = fa
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| match p.ty {
                Type::Ptr => 0x300010 + 16 * i as u64,
                Type::Int(64) if fa.params.len() > 1 => rnd.below(5),
                _ if ["n", "rows", "cols", "e", "steps"].contains(&fb.reg_names[fb.params[i].reg].as_str()) => rnd.below(9),
                Type::Float(w) => rnd.float(w),
                Type::Int(w) => rnd.interesting(w),
                _ => panic!("parameter type"),
            })
            .collect();
        if !covered(&args, &memory) {
            continue;
        }
        ia.push(native_input(&a.module, fa, &args, &memory).unwrap());
        ib.push(native_input(&b.module, fb, &args, &memory).unwrap());
    }
    let (la, lb) = (a.library().unwrap(), b.library().unwrap());
    for (ia, ib) in ia.chunks(20).zip(ib.chunks(20)) {
        let ra = replay::run(&runner(), &la, name, ia).unwrap();
        let rb = replay::run(&runner(), &lb, name, ib).unwrap();
        for (x, y) in ra.into_iter().zip(rb) {
            let (x, y) = (narrow(&a.module, fa, x), narrow(&b.module, fb, y));
            if x != y && !both_nan(&fa.ret, &x, &y) {
                return true;
            }
        }
    }
    false
}

fn both_nan(ret: &Type, x: &Native, y: &Native) -> bool {
    let nan = |n: &Native| match (n, ret) {
        (Native::Returned { value, .. }, Type::Float(32)) => f32::from_bits(*value as u32).is_nan(),
        (Native::Returned { value, .. }, Type::Float(_)) => f64::from_bits(*value).is_nan(),
        _ => false,
    };
    nan(x) && nan(y)
}

#[test]
fn broken_versions_are_caught() {
    let different = check_mutants("equal", "uint32_t average", "", 100);
    assert!(different > 80, "only {different} mutants were told apart");
}

/// The same for code that needs induction, floats or the heap.
#[test]
fn broken_loops_floats_and_heap_code_are_caught() {
    let different = check_mutants("extended_equal", "uint32_t loop_sum", "loop_ recursive_ float_ heap_local", 100);
    assert!(different > 80, "only {different} mutants were told apart");
}

/// The same for loops that match in reverse, two at a time, or as a formula.
#[test]
fn broken_loops_in_another_order_are_caught() {
    let different = check_mutants("loops", "uint32_t same_sum", "same_", 50);
    assert!(different > 40, "only {different} mutants were told apart");
}

/// Returns how many broken versions were recognised as different.
fn check_mutants(file: &str, first: &str, prefixes: &str, at_least: usize) -> usize {
    let source = std::fs::read_to_string(format!("{}/tests/pairs/{file}.c", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let rust = compile(&format!("pairs/{file}.rs"), "1");
    rust.library().unwrap();
    let mut all = mutants(&source, first);
    all.retain(|(n, _)| prefixes.is_empty() || prefixes.split(' ').any(|p| n.starts_with(p)));
    assert!(all.len() > at_least, "only {} mutants", all.len());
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
                            let bound = if let Verdict::ProvedUpTo(n) = v { Some(n) } else { None };
                            if observably_different(&rust, &c, name, bound) {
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
    eprintln!("{file}: {} mutants: {different} different, {equal} still equal, {unknown} unknown", all.len());
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} wrong verdicts\n{}", wrong.len(), wrong.join("\n---\n"));
    different
}
