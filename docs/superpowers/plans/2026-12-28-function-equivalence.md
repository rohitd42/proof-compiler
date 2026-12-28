# Function Equivalence Checker Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A Rust CLI that proves two functions from different languages equivalent, or shows inputs where they differ.

**Architecture:** Each source is compiled to textual LLVM IR and read by our own version-tolerant parser. A symbolic executor turns a function into one merged Z3 formula per side (loops unrolled to a bound, paths joined with if-then-else). The two formulas share inputs and initial memory; Z3 searches for an input where the outcomes differ, and a child process replays it natively.

**Tech Stack:** Rust 2024 edition, `z3` crate on system libz3, clap, serde/toml, libc.

**Spec:** `docs/superpowers/specs/2026-12-28-function-equivalence-design.md`

## Global Constraints

- The engine never branches on source language; only `languages.toml` names one.
- Anything not modelled ends that path as "gave up" and can never yield PROVED.
- Exit codes: 0 PROVED, 1 DIFFERENT, 2 UNKNOWN, 3 PROVED UP TO N, 64 usage or compile error.
- Default loop bound 8, default solver timeout 30 s.

## Review Focus

- No input finishes within the bound: must be UNKNOWN, not a vacuous proof (Task 3).
- Newer LLVM syntax the parser has never seen: UNKNOWN for functions using it, others unaffected (Task 1).
- The two signatures differ: UNKNOWN naming both signatures (Task 3).
- Function missing from the IR, such as Rust without `#[no_mangle]`: an error listing available names (Task 4).
- Compiler missing or source fails to compile: show the compiler's own message (Task 4).

---

### Task 1: LLVM IR reader

**Files:** `src/ir.rs` (data types), `src/lexer.rs`, `src/parser.rs`; tests inline.

**Produces:** `parser::parse_module(&str) -> Result<ir::Module, String>`; `ir::Module::{types, globals, functions, size_of, align_of, field_offset}`; an instruction that cannot be read becomes `Inst::Unsupported(reason)`.

- [ ] Tests: implicit entry-block numbering, flags, phi, multi-line switch, GEP constant expressions, attribute groups, metadata ranges, and an unknown instruction leaving its neighbours intact.
- [ ] Implement, run `cargo test --lib`, commit.

### Task 2: Symbolic executor

**Files:** `src/sym.rs` (values, folding helpers), `src/memory.rs`, `src/exec.rs`, `src/intrinsics.rs`, `src/cfg.rs` (weak topological order, liveness).

**Consumes:** `ir::Module`. **Produces:** `exec::run(&Module, &Function, &Inputs, &Options) -> Outcome`, where `Outcome` holds mutually exclusive conditions for return, abort, undefined, bound exceeded and gave up, plus the merged return value and memory.

- [ ] Tests: weak topological order of nested loops; liveness.
- [ ] Implement; commit.

### Task 3: Equivalence queries and verdicts

**Files:** `src/equiv.rs`; test `tests/pairs.rs` with sources in `tests/pairs/`.

**Produces:** `equiv::check(&Side, &Side, &Options) -> Report`, `Report.verdict: Verdict::{Proved, ProvedUpTo(u32), Different(Counterexample), Unknown(String)}`.

- [ ] Tests: known-equal pairs, known-different pairs, vacuous bound, signature mismatch.
- [ ] Implement; commit.

### Task 4: Languages, native replay, CLI

**Files:** `languages.toml`, `src/languages.rs`, `src/replay.rs`, `src/main.rs`; test `tests/cli.rs`.

- [ ] Tests: exit code per verdict, custom language from a config file, missing function lists names, compile error is shown.
- [ ] Implement; commit.

### Task 5: Trust tests and proof reuse

**Files:** `tests/semantics.rs`, `tests/mutants.rs`, `src/equiv.rs`.

- [ ] Compare the executor against native execution for every supported instruction on edge-case and random inputs.
- [ ] Systematically break one side of equal pairs; no real change may be reported PROVED.
- [ ] Without `--fn`, check every shared function callees first, reusing proven pure functions as opaque symbols and falling back to inlining if that finds a difference.
- [ ] Commit.

### Task 6: README, CI, publish

- [ ] README with verified example output, GitHub Actions running the tests, public repo `rohitd42/proof-compiler`, push `main`.
