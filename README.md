# proof-compiler

Checks whether two functions written in different languages behave the same, and
proves it when they do.

It compiles both to LLVM IR, turns each function into a formula, and asks the
[Z3](https://github.com/Z3Prover/z3) solver for an input where they differ. The
engine only ever sees LLVM IR, so any language that can produce it will work.

```
$ proof-compiler check examples/average.rs examples/average.c
DIFFERENT       add
    a = 2097155
    b = 2145386493
    rust: panics/aborts
       c: undefined behaviour
    confirmed by running the defined side
DIFFERENT       average
    a = 4294967268 (-28)
    b = 4294967204 (-92)
    rust: returns 2147483588
       c: returns 4294967236 (-60)
    confirmed by running both
PROVED          popcount
PROVED UP TO 8  sum  (inputs needing at most 8 iterations of each loop)
```

`popcount` is one instruction in Rust and a loop in C, and is still proven equal
for all 2³² inputs.

## Answers

| Answer | Exit code | Meaning |
|---|---|---|
| `PROVED` | 0 | Same behaviour for every input. |
| `DIFFERENT` | 1 | The inputs shown give different results. Confirmed by running the compiled code where possible; the output says so if not. |
| `UNKNOWN` | 2 | No claim, with the reason: a timeout or an unsupported feature. |
| `PROVED UP TO N` | 3 | Same behaviour for every input that needs at most N iterations of each loop. Nothing is claimed about the rest. |

Exit code 64 means a usage or compile error. With several functions, the worst
answer sets the exit code: different, then unknown, then bounded.

"Behaviour" means the return value, memory written through pointers, and whether
the function panics or aborts. Undefined behaviour on one side only counts as a
difference; `--ignore-undefined` skips those inputs.

Some proofs print a line starting with `assuming`. Those are promises in a
function's signature, such as a Rust reference never being null. Inputs that break
them are not considered.

## Install

Linux, with Rust, clang and Z3's library (`apt install clang libz3-dev`):

```
cargo install --git https://github.com/rohitd42/proof-compiler
```

Add `--features download-z3` to fetch a prebuilt Z3 instead of using the system's.

## Use

```
proof-compiler check a.rs b.c                    # every function both files export
proof-compiler check a.rs b.c --fn sum           # one function
proof-compiler check a.rs b.c --fn sum=add_all   # with different names
proof-compiler check a.rs b.c --unwind 50        # cover longer loops
```

Rust functions need `#[no_mangle]`, and `extern "C"` if they take or return structs.

When checking a whole file, functions are proven callees first. A proven function
that does not touch memory is then treated as a known quantity inside its callers,
so larger pieces can be proven from smaller ones.

## Add a language

Put a `proof-compiler.toml` in the directory you run from:

```toml
[language.mylang]
extensions = ["my"]
# Must write textual LLVM IR to {output}.
ir = ["mylangc", "--emit-llvm", "{input}", "-o", "{output}"]
# Optional: a shared library, so differences can be confirmed by running them.
shared = ["mylangc", "--shared", "{input}", "-o", "{output}"]
```

For a language built on MLIR, lower to the LLVM dialect and finish with
`mlir-translate --mlir-to-llvmir`. The built-in entries are in
[`languages.toml`](languages.toml).

A panic is recognised as a call to a function marked `noreturn` that is not defined
in the module, or as `llvm.trap`.

## Limits

- These give `UNKNOWN`: floats, vectors, heap allocation, mutable globals, threads,
  I/O, function pointers, and calls to functions whose body is not in the file.
- Loops whose length depends on the input are normally only proven up to a bound.
- Heavy arithmetic, such as two different ways of multiplying 64-bit numbers, can
  time out.
- The claim is about the LLVM IR at the chosen `--opt-level`, not about the source
  or the final machine code. Optimisers can remove undefined behaviour, so
  `--opt-level 0` shows more of it.
- Memory contents are not compared when a function panics.
- An uninitialised value is treated as one arbitrary value per read, and type-based
  alias rules are ignored.

## Why trust it

A proof is only as good as the model of LLVM IR behind it, so the tests go after
the model:

- `tests/semantics.rs` predicts the result of every supported integer operation and
  most intrinsics on boundary and random inputs, plus C and Rust programs at three
  optimisation levels, and compares each prediction with a native run.
- `tests/mutants.rs` breaks known-equal functions one token at a time. A broken
  version that still gets a proof must also behave the same when run.
- `tests/pairs.rs` holds C and Rust pairs with known answers.

```
cargo test --release
```
