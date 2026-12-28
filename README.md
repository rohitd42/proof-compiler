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
PROVED          sum
    by induction, for any number of iterations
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

"Behaviour" means the return value, memory written or freed through pointers, global
variables, input and output, and whether the function panics or aborts. Undefined behaviour on one side only counts as a
difference; `--ignore-undefined` skips those inputs.

Some proofs print a line starting with `assuming`. Those are promises in a
function's signature, such as a Rust reference never being null, or facts about the
surroundings, such as no other thread interfering. The claim holds only where they do.

## What it covers

- **Loops and recursion** are proven for any number of iterations by induction. The
  tool pairs up the loops, works out how the variables on both sides relate, and
  checks that one iteration keeps that relation and both sides take the same next
  step. Two functions that both run forever count as equal. When no relation is found,
  the answer is `PROVED UP TO N` with the reason.
- **Floats** follow IEEE 754, including rounding, infinities, signed zeros and NaN. All
  NaNs count as equal. `sin` and similar functions are only known to give the same
  result for the same input.
- **Heap** allocations are separate objects. Out-of-bounds access, use after free and
  double free are undefined behaviour. A function that returns new memory is compared
  by what is in it, not by its address. Leaks are not reported.
- **Global variables** are matched by name, start with the same unknown contents, and
  must end the same.
- **Input and output** are a history of events, such as "read from file 0" or "write
  these bytes to file 1". Both sides must produce the same history, and what they read
  can be any function of it. `puts("hi")` equals printing `h`, `i` and a newline one
  by one. A call to a function that neither file defines is an event too.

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
that has no side effects and does not touch memory is then treated as a known quantity inside its callers,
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
# Optional: runtime functions that do nothing a caller can see.
ignore = ["mylang_marker"]
```

For a language built on MLIR, lower to the LLVM dialect and finish with
`mlir-translate --mlir-to-llvmir`. The built-in entries are in
[`languages.toml`](languages.toml).

A panic is recognised as a call to a function marked `noreturn` that is not defined
in the module, or as `llvm.trap`. An allocator is recognised by LLVM's `allockind`
attribute or as `malloc`, `calloc`, `realloc` and `free`.

## Limits

- These give `UNKNOWN`: vectors, threads, volatile access, function pointers, and
  exception unwinding.
- Rust's `println!` also gives `UNKNOWN`, because it goes through function pointers in
  the standard library. Direct calls such as `putchar` or `write` work.
- Rust code that uses `Vec` usually needs `--opt-level 2`, so that the library code is
  inlined.
- Induction needs loops that correspond. A loop against a formula, or against a loop
  that does the work in another order, is only proven up to a bound.
- Functions with side effects are never run to confirm a difference.
- Where LLVM leaves a float result open, such as the sign of `min(+0, -0)`, both sides
  are taken to choose the same.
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

- `tests/semantics.rs` predicts the result of the supported integer and float
  operations and most intrinsics on boundary and random inputs, plus C and Rust programs at three
  optimisation levels, and compares each prediction with a native run.
- `tests/mutants.rs` breaks known-equal functions one token at a time. A broken
  version that still gets a proof must also behave the same when run.
- `tests/pairs.rs` holds C and Rust pairs with known answers, and traps for induction:
  functions that differ only after 100 iterations, or only in whether they end.

```
cargo test --release
```
