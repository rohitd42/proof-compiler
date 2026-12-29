//! Checks the checker: whatever the model predicts for a concrete input must be
//! what the compiled code really does.

mod common;
use common::*;
use proof_compiler::equiv::{Predicted, Predictor, Side, narrow, native_input};
use proof_compiler::ir::Type;
use proof_compiler::languages::Program;
use proof_compiler::replay::{self, Native};
use std::fmt::Write;

const BUFFER: u64 = 0x200000;
const BUFFER_LEN: u64 = 64;

#[derive(Default, Debug)]
struct Tally {
    compared: usize,
    aborted: usize,
    undefined: usize,
}

/// Compares model and machine for every exported function of a program. Pointer
/// parameters receive one shared buffer; other parameters get `width`-limited
/// values, or small ones when named `n`.
fn compare(p: &Program, unwind: u32, inputs: usize, seed: u64) -> Tally {
    let library = || p.library();
    let lib = p.library().unwrap();
    // Mangled names are library code pulled in by unoptimised Rust; it is still
    // exercised through its callers.
    let mut names: Vec<_> = p
        .module
        .functions
        .values()
        .filter(|f| !f.blocks.is_empty() && !f.internal && !f.name.starts_with("_R") && !f.name.starts_with("_ZN"))
        .map(|f| &f.name)
        .collect();
    names.sort();
    assert!(!names.is_empty());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let total = std::sync::Mutex::new(Tally::default());
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                while let Some(name) = names.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let f = &p.module.functions[*name];
                    let side = Side { label: "x", module: &p.module, function: name, library: Some(&library) };
                    let model = Predictor::new(side, unwind).unwrap_or_else(|e| panic!("{name}: {e}"));
                    assert!(model.gave_up().is_empty(), "{name}: {:?}", model.gave_up());
                    let mut rnd = Random(seed ^ name.bytes().fold(7u64, |h, b| h.wrapping_mul(31).wrapping_add(b.into())));
                    let (mut shown, mut calls, mut predictions) = (vec![], vec![], vec![]);
                    let mut t = Tally::default();
                    for _ in 0..inputs {
                        let has_ptr = f.params.iter().any(|p| p.ty == Type::Ptr);
                        let memory: Vec<(u64, u8)> = if has_ptr {
                            (0..BUFFER_LEN).map(|k| (BUFFER + k, rnd.interesting(8) as u8)).collect()
                        } else {
                            vec![]
                        };
                        let args: Vec<u64> = f
                            .params
                            .iter()
                            .map(|p| match p.ty {
                                Type::Ptr => BUFFER + 16 * rnd.below(3),
                                _ if f.reg_names[p.reg] == "n" => rnd.below(5),
                                Type::Int(w) => rnd.interesting(w),
                                Type::Float(w) => rnd.float(w),
                                _ => panic!("{name}: parameter type"),
                            })
                            .collect();
                        match model.predict(&args, &memory) {
                            None => {}
                            Some(Predicted::Unknown) => panic!("{name}{args:?}: outside the model"),
                            Some(Predicted::Undefined) => t.undefined += 1,
                            Some(want) => {
                                calls.push(native_input(&p.module, f, &args, &memory).unwrap());
                                shown.push(args);
                                predictions.push(want);
                            }
                        }
                    }
                    let native = replay::run(&runner(), &lib, name, &calls).unwrap();
                    for ((args, want), got) in shown.iter().zip(&predictions).zip(native) {
                        let got = match narrow(&p.module, f, got) {
                            Native::Returned { value, memory, .. } => {
                                let value = (f.ret != Type::Void).then_some(u128::from(value));
                                Predicted::Returned { value, memory }
                            }
                            Native::Aborted => {
                                t.aborted += 1;
                                Predicted::Aborted
                            }
                            other => panic!("{name}{args:?}: predicted {want:?}, got {other:?}"),
                        };
                        // Which NaN comes out is not specified.
                        let nan = |p: &Predicted| match (p, &f.ret) {
                            (Predicted::Returned { value: Some(v), .. }, Type::Float(32)) => f32::from_bits(*v as u32).is_nan(),
                            (Predicted::Returned { value: Some(v), .. }, Type::Float(_)) => f64::from_bits(*v as u64).is_nan(),
                            _ => false,
                        };
                        if !(nan(&got) && nan(want)) {
                            assert_eq!(&got, want, "{name}{args:x?}");
                        }
                        t.compared += 1;
                    }
                    assert!(t.compared > 0, "{name}: undefined or ruled out for every input");
                    let mut all = total.lock().unwrap();
                    all.compared += t.compared;
                    all.aborted += t.aborted;
                    all.undefined += t.undefined;
                }
            });
        }
    });
    let t = total.into_inner().unwrap();
    eprintln!("{} functions: {t:?}", names.len());
    t
}

/// One small function per operation, width and flag combination.
fn arithmetic_ir(widths: &[u32]) -> String {
    let mut s = String::new();
    for &w in widths {
        let ops = [
            ("add", &["", "nsw", "nuw", "nuw nsw"][..]),
            ("sub", &["", "nsw", "nuw"]),
            ("mul", &["", "nsw", "nuw"]),
            ("udiv", &["", "exact"]),
            ("sdiv", &["", "exact"]),
            ("urem", &[""]),
            ("srem", &[""]),
            ("shl", &["", "nsw", "nuw"]),
            ("lshr", &["", "exact"]),
            ("ashr", &["", "exact"]),
            ("and", &[""]),
            ("or", &["", "disjoint"]),
            ("xor", &[""]),
        ];
        for (op, flags) in ops {
            for (i, fl) in flags.iter().enumerate() {
                writeln!(s, "define i{w} @{op}_{w}_{i}(i{w} %a, i{w} %b) {{\n  %r = {op} {fl} i{w} %a, %b\n  ret i{w} %r\n}}").unwrap();
            }
        }
        for p in ["eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle", "samesign ult"] {
            let name = p.replace(' ', "_");
            writeln!(s, "define i1 @icmp_{name}_{w}(i{w} %a, i{w} %b) {{\n  %r = icmp {p} i{w} %a, %b\n  ret i1 %r\n}}").unwrap();
        }
        for (op, to) in [("zext", 64), ("sext", 64), ("zext nneg", 64)] {
            if w < to {
                let name = op.replace(' ', "_");
                writeln!(s, "define i{to} @{name}_{w}(i{w} %a) {{\n  %r = {op} i{w} %a to i{to}\n  ret i{to} %r\n}}").unwrap();
            }
        }
        for (i, op) in ["trunc", "trunc nuw", "trunc nsw"].iter().enumerate() {
            if w > 5 {
                writeln!(s, "define i5 @trunc{i}_{w}(i{w} %a) {{\n  %r = {op} i{w} %a to i5\n  ret i5 %r\n}}").unwrap();
            }
        }
    }
    s
}

fn intrinsics_ir(w: u32) -> String {
    let mut s = String::new();
    let t = format!("i{w}");
    let mut define = |name: &str, params: &str, args: &str, sig: &str| {
        let id = name.replace('.', "_");
        writeln!(s, "declare {t} @llvm.{name}.{t}({sig})\ndefine {t} @{id}_{w}({params}) {{\n  %r = call {t} @llvm.{name}.{t}({args})\n  ret {t} %r\n}}").unwrap();
    };
    let two = (format!("{t} %a, {t} %b"), format!("{t}, {t}"));
    for n in ["umax", "umin", "smax", "smin", "uadd.sat", "usub.sat", "sadd.sat", "ssub.sat", "ushl.sat", "sshl.sat"] {
        define(n, &two.0, &two.0, &two.1);
    }
    for n in ["fshl", "fshr"] {
        define(n, &format!("{t} %a, {t} %b, {t} %c"), &format!("{t} %a, {t} %b, {t} %c"), &format!("{t}, {t}, {t}"));
    }
    for n in ["ctpop", "bitreverse"] {
        define(n, &format!("{t} %a"), &format!("{t} %a"), &t);
    }
    if w >= 16 {
        define("bswap", &format!("{t} %a"), &format!("{t} %a"), &t);
    }
    for n in ["ctlz", "cttz", "abs"] {
        define(n, &format!("{t} %a"), &format!("{t} %a, i1 false"), &format!("{t}, i1"));
    }
    for n in ["ctlz", "cttz", "abs"] {
        writeln!(s, "define {t} @{n}_strict_{w}({t} %a) {{\n  %r = call {t} @llvm.{n}.{t}({t} %a, i1 true)\n  ret {t} %r\n}}").unwrap();
    }
    for n in ["uadd", "usub", "umul", "sadd", "ssub", "smul"] {
        writeln!(s, "declare {{ {t}, i1 }} @llvm.{n}.with.overflow.{t}({t}, {t})").unwrap();
        for (i, ty) in [(0, t.as_str()), (1, "i1")] {
            writeln!(s, "define {ty} @{n}_overflow{i}_{w}({t} %a, {t} %b) {{\n  %p = call {{ {t}, i1 }} @llvm.{n}.with.overflow.{t}({t} %a, {t} %b)\n  %r = extractvalue {{ {t}, i1 }} %p, {i}\n  ret {ty} %r\n}}").unwrap();
        }
    }
    for n in ["scmp", "ucmp"] {
        writeln!(s, "declare i8 @llvm.{n}.i8.{t}({t}, {t})\ndefine i8 @{n}_{w}({t} %a, {t} %b) {{\n  %r = call i8 @llvm.{n}.i8.{t}({t} %a, {t} %b)\n  ret i8 %r\n}}").unwrap();
    }
    s
}

fn check_ir(text: &str, inputs: usize) -> Tally {
    compare(&compile_text(text, "ll", "0").unwrap(), 10, inputs, 1)
}

#[test]
fn arithmetic_narrow() {
    let t = check_ir(&arithmetic_ir(&[1, 3, 8, 13]), 60);
    assert!(t.compared > 3000 && t.undefined > 500, "{t:?}");
}

#[test]
fn arithmetic_wide() {
    let t = check_ir(&arithmetic_ir(&[16, 32, 64]), 60);
    assert!(t.compared > 3000 && t.undefined > 500, "{t:?}");
}

#[test]
fn intrinsics() {
    let text: String = [8, 16, 32, 64].map(intrinsics_ir).concat();
    let t = check_ir(&text, 60);
    assert!(t.compared > 5000, "{t:?}");
}

fn floats_ir() -> String {
    let mut s = String::new();
    for (t, w) in [("float", 32), ("double", 64)] {
        let mut define = |name: &str, ret: &str, params: usize, body: String| {
            let params: Vec<String> = ["%a", "%b", "%c"][..params].iter().map(|p| format!("{t} {p}")).collect();
            writeln!(s, "define {ret} @{name}_{w}({}) {{\n  %r = {body}\n  ret {ret} %r\n}}", params.join(", ")).unwrap();
        };
        for op in ["fadd", "fsub", "fmul", "fdiv"] {
            define(op, t, 2, format!("{op} {t} %a, %b"));
        }
        define("fneg", t, 1, format!("fneg {t} %a"));
        define("constants", t, 1, format!("fadd {t} %a, 1.5e+00"));
        define("nnan", t, 2, format!("fadd nnan ninf {t} %a, %b"));
        for p in ["oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult", "ule", "une", "uno"] {
            define(&format!("fcmp_{p}"), "i1", 2, format!("fcmp {p} {t} %a, %b"));
        }
        for i in ["i8", "i32", "i64"] {
            for op in ["fptosi", "fptoui"] {
                define(&format!("{op}_{i}"), i, 1, format!("{op} {t} %a to {i}"));
            }
        }
        define("bits", &format!("i{w}"), 1, format!("bitcast {t} %a to i{w}"));
        let calls = |s: &mut String, name: &str, n: usize| {
            let id = name.replace('.', "_");
            let types = vec![t; n].join(", ");
            let params: Vec<String> = ["%a", "%b", "%c"][..n].iter().map(|p| format!("{t} {p}")).collect();
            let params = params.join(", ");
            writeln!(s, "declare {t} @llvm.{name}.f{w}({types})\ndefine {t} @{id}_{w}({params}) {{\n  %r = call {t} @llvm.{name}.f{w}({params})\n  ret {t} %r\n}}").unwrap();
        };
        for n in ["sqrt", "fabs", "floor", "ceil", "trunc", "rint", "nearbyint", "round", "roundeven"] {
            calls(&mut s, n, 1);
        }
        // Not minimumnum and maximumnum: clang 21 compiles maximumnum(2, 1) to 1
        // on x86. Rust's f32::max uses them, so rust_programs covers them.
        for n in ["copysign", "minimum", "maximum"] {
            calls(&mut s, n, 2);
        }
        calls(&mut s, "fma", 3);
        calls(&mut s, "fmuladd", 3);
        for i in ["i8", "i32", "i64"] {
            for op in ["sitofp", "uitofp"] {
                writeln!(s, "define {t} @{op}_{i}_{w}({i} %a) {{\n  %r = {op} {i} %a to {t}\n  ret {t} %r\n}}").unwrap();
            }
            for op in ["fptosi", "fptoui"] {
                writeln!(s, "declare {i} @llvm.{op}.sat.{i}.f{w}({t})\ndefine {i} @{op}_sat_{i}_{w}({t} %a) {{\n  %r = call {i} @llvm.{op}.sat.{i}.f{w}({t} %a)\n  ret {i} %r\n}}").unwrap();
            }
        }
        writeln!(s, "declare i1 @llvm.is.fpclass.f{w}({t}, i32 immarg)").unwrap();
        for bit in 0..10 {
            writeln!(s, "define i1 @class{bit}_{w}({t} %a) {{\n  %r = call i1 @llvm.is.fpclass.f{w}({t} %a, i32 {})\n  ret i1 %r\n}}", 1 << bit).unwrap();
        }
    }
    s += "define float @narrow(double %a) {\n  %r = fptrunc double %a to float\n  ret float %r\n}\n";
    s + "define double @widen(float %a) {\n  %r = fpext float %a to double\n  ret double %r\n}\n"
}

#[test]
fn floats() {
    let t = check_ir(&floats_ir(), 100);
    assert!(t.compared > 8000 && t.undefined > 200, "{t:?}");
}

#[test]
fn memory_and_control_flow_ir() {
    let t = check_ir(include_str!("semantics/memory.ll"), 80);
    assert!(t.compared > 500, "{t:?}");
}

fn check_source(file: &str, unwind: u32) {
    std::thread::scope(|s| {
        for opt in ["0", "1", "2"] {
            s.spawn(move || {
                let t = compare(&compile(file, opt), unwind, 40, 99);
                assert!(t.compared > 300, "-O{opt}: {t:?}");
                assert!(t.aborted > 0, "-O{opt}: {t:?}");
            });
        }
    });
}

#[test]
fn c_programs() {
    check_source("semantics/programs.c", 8);
}

#[test]
fn rust_programs() {
    check_source("semantics/programs.rs", 20);
}
