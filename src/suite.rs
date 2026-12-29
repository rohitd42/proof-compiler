//! Checks many functions at once, callees first, so a proof about a function can
//! be reused inside its callers.

use crate::equiv::{Options, Proven, Report, Side, Verdict, check};
use crate::exec::Known;
use crate::ir::{Module, Value};
use crate::languages::Program;
use std::collections::{BTreeMap, BTreeSet};

const STACK_BYTES: usize = 256 << 20;

/// A function under its name on each side.
pub type Pair = (String, String);

/// Functions both modules define and export under the same name.
pub fn shared_functions(a: &Module, b: &Module) -> Vec<Pair> {
    let exported = |m: &Module| -> BTreeSet<String> {
        let own = m.functions.values().filter(|f| !f.blocks.is_empty() && !f.internal).map(|f| f.name.clone());
        own.chain(m.aliases.keys().filter(|n| m.function(n).is_some()).cloned()).collect()
    };
    exported(a).intersection(&exported(b)).map(|n| (n.clone(), n.clone())).collect()
}

fn callees<'a>(m: &'a Module, name: &str) -> Vec<&'a str> {
    let blocks = m.function(name).into_iter().flat_map(|f| &f.blocks);
    blocks
        .flat_map(|b| &b.insts)
        .filter_map(|i| match &i.op.as_call()?.callee {
            Value::Global(n) => Some(n.as_str()),
            _ => None,
        })
        .collect()
}

/// Groups pairs into rounds: each round only calls into earlier ones, except
/// where functions are mutually recursive.
fn rounds(a: &Module, b: &Module, pairs: &[Pair]) -> Vec<Vec<usize>> {
    // Looks through helpers that are not being checked themselves.
    let reach = |m: &Module, name: &str, targets: &BTreeMap<&str, usize>| {
        let mut seen = BTreeSet::new();
        let mut out = BTreeSet::new();
        let mut todo = vec![name.to_string()];
        while let Some(n) = todo.pop() {
            for c in callees(m, &n) {
                if let Some(&i) = targets.get(c) {
                    out.insert(i);
                } else if seen.insert(c.to_string()) {
                    todo.push(c.into());
                }
            }
        }
        out
    };
    let names_a: BTreeMap<&str, usize> = pairs.iter().enumerate().map(|(i, p)| (p.0.as_str(), i)).collect();
    let names_b: BTreeMap<&str, usize> = pairs.iter().enumerate().map(|(i, p)| (p.1.as_str(), i)).collect();
    let needs: Vec<BTreeSet<usize>> =
        pairs.iter().map(|p| &reach(a, &p.0, &names_a) | &reach(b, &p.1, &names_b)).collect();
    let mut left: BTreeSet<usize> = (0..pairs.len()).collect();
    let mut out = vec![];
    while !left.is_empty() {
        let mut ready: Vec<usize> =
            left.iter().copied().filter(|&i| needs[i].iter().all(|d| *d == i || !left.contains(d))).collect();
        if ready.is_empty() {
            ready.extend(&left);
        }
        ready.iter().for_each(|i| {
            left.remove(i);
        });
        out.push(ready);
    }
    out
}

pub fn check_all(a: Side, b: Side, pairs: &[Pair], opts: &Options) -> Vec<Report> {
    let mut proven = Proven::default();
    let mut reports: Vec<Option<Report>> = vec![None; pairs.len()];
    for round in rounds(a.module, b.module, pairs) {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let workers = std::thread::available_parallelism().map_or(4, |n| n.get().div_ceil(2)).min(round.len());
        let done = std::sync::Mutex::new(vec![]);
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| {
                    while let Some(&i) = round.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        let r = isolated(|| {
                            check_one(Side { function: &pairs[i].0, ..a }, Side { function: &pairs[i].1, ..b }, &proven, opts)
                        });
                        done.lock().unwrap().push((i, r));
                    }
                });
            }
        });
        for (i, r) in done.into_inner().unwrap() {
            if let Some(total) = r.reusable {
                let (x, y) = &pairs[i];
                let known = Known { common: format!("{x}={y}"), total };
                proven.a.insert(a.module.function(x).unwrap().name.clone(), known.clone());
                proven.b.insert(b.module.function(y).unwrap().name.clone(), known);
            }
            reports[i] = Some(r);
        }
    }
    reports.into_iter().map(Option::unwrap).collect()
}

/// Runs a check on a thread of its own. Z3 keeps one context per thread, and what
/// a context has already seen affects how fast it answers; sharing one would make
/// a function's result depend on the others in the file. The large stack is for
/// deeply recursive functions.
fn isolated<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let t = std::thread::Builder::new().stack_size(STACK_BYTES).spawn_scoped(s, f).expect("starting a thread");
        t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

fn check_one(a: Side, b: Side, proven: &Proven, opts: &Options) -> Report {
    let r = check(a, b, proven, opts);
    // With callees treated as unknown functions, "equal" is conclusive but
    // "different" is not: look inside them before saying so.
    if r.reused.is_empty() || matches!(r.verdict, Verdict::Proved) {
        return r;
    }
    check(a, b, &Proven::default(), opts)
}

/// How a report names a call into code that is not there.
const MISSING_BODY: &str = "call to external function";

/// Checks pairs from two compiled programs, looking inside library functions
/// only where a proof got stuck on one.
pub fn check_programs(a: &Program, b: &Program, labels: [&str; 2], pairs: &[Pair], opts: &Options) -> Vec<Report> {
    let (lib_a, lib_b) = (|| a.library(), || b.library());
    let sides = |x, y| {
        let a = Side { label: labels[0], module: x, function: "", library: Some(&lib_a) };
        (a, Side { label: labels[1], module: y, function: "", library: Some(&lib_b) })
    };
    let (x, y) = sides(&a.module, &b.module);
    let mut reports = check_all(x, y, pairs, opts);
    let stuck: Vec<usize> = (0..pairs.len()).filter(|&i| matches!(&reports[i].verdict, Verdict::Unknown(why) if why.contains(MISSING_BODY))).collect();
    if stuck.is_empty() {
        return reports;
    }
    let (x, y) = std::thread::scope(|s| {
        let x = s.spawn(|| a.whole());
        let y = b.whole();
        (x.join().unwrap(), y)
    });
    // This was only an attempt to do better, so failing at it is no error.
    let (x, y) = (x.and_then(Result::ok), y.and_then(Result::ok));
    if x.is_none() && y.is_none() {
        return reports;
    }
    let some: Vec<Pair> = stuck.iter().map(|&i| pairs[i].clone()).collect();
    let (x, y) = sides(x.as_ref().unwrap_or(&a.module), y.as_ref().unwrap_or(&b.module));
    for (i, r) in stuck.into_iter().zip(check_all(x, y, &some, opts)) {
        reports[i] = r;
    }
    reports
}
