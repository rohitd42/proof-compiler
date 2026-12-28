# Function equivalence checker: design

Status: approved 2026-12-28.

## Intent

Decide whether two functions written in different compiled languages behave the
same. C vs Rust comes first, to establish that the verifier is trustworthy.
The end use is comparing a new language against Rust, where a mismatch has to
point at the new language and not at the verifier.

## Goals

- Compare functions: same arguments, same behaviour. Whole programs are out of
  scope, but proven functions can be reused when proving their callers.
- Language agnostic: the engine sees only LLVM IR. A language is a config entry
  holding its compile command.
- Fast: written in Rust, with Z3 linked in as a library.
- Never overclaim. Four answers:
  - **PROVED**: equal for every input.
  - **PROVED UP TO N**: equal for every input that needs at most N iterations of
    each loop.
  - **DIFFERENT**: concrete inputs, confirmed by running the compiled code where
    that is safe.
  - **UNKNOWN**: timeout or unsupported feature, with the reason.

## Non-goals (first version)

Floats, vectors, heap allocation, threads, I/O, mutable globals and exception
unwinding. Reaching one of these gives UNKNOWN.

## Behaviour that is compared

- Return value, memory written through pointers, and panics/aborts.
- Undefined behaviour is an outcome of its own. Undefined on one side only is
  DIFFERENT; `--ignore-undefined` skips those inputs.
- Facts a signature promises (non-null, alignment, valid size, value range,
  non-overlap) restrict the inputs considered, and are printed.

## Approaches considered

1. **Own IR reader and encoder, in Rust, on Z3 (chosen).** Accepts IR from
   different LLVM versions, and stays small. We own the semantics, so they have to
   be tested against real execution.
2. **Alive2.** Mature semantics, but tied to a specific LLVM build and designed for
   checking LLVM's own optimisations.
3. **Differential testing only.** Easy, but can only find differences, never prove
   their absence.

MLIR was considered as the common level. `rustc` does not emit it; MLIR lowers to
LLVM IR, so an MLIR-based language still fits.

## Trust

- Known-equal and known-different C/Rust pairs, and broken variants that must be
  caught.
- The IR semantics are checked against natively compiled code on many inputs.
