#![allow(dead_code)]

use proof_compiler::equiv::{Options, Report, Side};
use proof_compiler::languages::{Languages, Program};
use proof_compiler::suite;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub fn runner() -> PathBuf {
    env!("CARGO_BIN_EXE_proof-compiler").into()
}

pub fn options() -> Options {
    Options { runner: Some(runner()), timeout: Duration::from_secs(60), ..Options::default() }
}

pub fn compile(file: &str, opt: &str) -> Program {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(file);
    Languages::load(None).unwrap().compile(&path, opt).unwrap_or_else(|e| panic!("{e:#}"))
}

/// Compiles source text by writing it to a temporary file first.
pub fn compile_text(text: &str, ext: &str, opt: &str) -> anyhow::Result<Program> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join(format!("source.{ext}"));
    std::fs::write(&path, text)?;
    let p = Languages::load(None)?.compile(&path, opt)?;
    // The library is built lazily, so do it while the source still exists.
    let _ = p.library();
    Ok(p)
}

pub fn check_programs(a: &Program, b: &Program, opts: &Options) -> BTreeMap<String, Report> {
    check_pairs(a, b, suite::shared_functions(&a.module, &b.module), opts)
}

pub fn check_pairs(a: &Program, b: &Program, pairs: Vec<suite::Pair>, opts: &Options) -> BTreeMap<String, Report> {
    let (la, lb) = (|| a.library(), || b.library());
    let reports = suite::check_all(
        Side { label: "a", module: &a.module, function: "", library: Some(&la) },
        Side { label: "b", module: &b.module, function: "", library: Some(&lb) },
        &pairs,
        opts,
    );
    pairs.into_iter().map(|p| p.0).zip(reports).collect()
}

/// Small deterministic generator, so failures can be reproduced.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 16) % n
    }
    /// Bits of a floating-point number, often a special one.
    pub fn float(&mut self, width: u32) -> u64 {
        let special = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, -2.5, 0.1, 3.0e9, -3.0e9, 255.5, 1e-40, f64::INFINITY, f64::NEG_INFINITY, f64::NAN];
        let bits = |v: f64| if width == 32 { (v as f32).to_bits().into() } else { v.to_bits() };
        match self.below(8) {
            0..4 => bits(special[self.below(special.len() as u64) as usize]),
            4 | 5 => bits(self.below(2000) as f64 / 8.0 - 100.0),
            _ if width == 32 => self.next() & 0xffff_ffff,
            _ => self.next(),
        }
    }
    /// Mixes boundary values with random ones; bugs live at the boundaries.
    pub fn interesting(&mut self, width: u32) -> u64 {
        let mask = if width >= 64 { u64::MAX } else { (1 << width) - 1 };
        let top = 1u64 << (width - 1);
        let v = match self.below(10) {
            0 => 0,
            1 => 1,
            2 => mask,
            3 => top,
            4 => top - 1,
            5 | 6 => self.below(2 * u64::from(width)),
            _ => self.next(),
        };
        v & mask
    }
}
