# proof-compiler

Checks whether two functions written in different languages behave the same, and
proves it when they do.

It compiles both to LLVM IR, turns each function into a formula, and asks the
[Z3](https://github.com/Z3Prover/z3) solver for an input where they differ. The
engine only ever sees LLVM IR, so any language that can produce it will work.

```
$ proof-compiler check examples/average.rs examples/average.c
DIFFERENT       add
    a = 2145386493
    b = 2097155
    rust: panics/aborts
       c: undefined behaviour
    confirmed by running the defined side
DIFFERENT       average
    a = 4294967200 (-96)
    b = 4294967200 (-96)
    rust: returns 2147483552
       c: returns 4294967200 (-96)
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
| `PROVED UP TO N` | 3 | Same behaviour for every input that needs at most N iterations of each loop. A copy or text of varying length counts as a loop, with 8 bytes copied or 4 characters read per iteration. Nothing is claimed about the rest. |

Exit code 64 means a usage or compile error. With several functions, the worst
answer sets the exit code: different, then unknown, then bounded.

"Behaviour" means the return value, memory written or freed through pointers, global
variables, input and output, and whether the function panics or aborts. Undefined behaviour on one side only counts as a
difference; `--ignore-undefined` skips those inputs.

Some proofs print a line starting with `assuming`. Those are promises in a
function's signature, such as a Rust reference never being null, or facts about the
surroundings, such as memory not running out. The claim holds only where they do.

## What it covers

- **Loops and recursion** are proven for any number of iterations by induction. The
  tool pairs up the loops, works out how the variables on both sides relate, and
  checks that one iteration keeps that relation and both sides take the same next
  step. Two functions that both run forever count as equal. When no relation is found,
  the answer is `PROVED UP TO N` with the reason.
- **Loops that do not match one to one** can be proven too: one side unrolled or
  vectorised, a loop against a formula (`0 + 1 + ... + (n-1)` against `n*(n-1)/2`), or
  a loop that runs in the opposite order, when the order of its steps does not matter.
- **Floats** follow IEEE 754, including rounding, infinities, signed zeros and NaN. All
  NaNs count as equal. `sin` and similar functions are only known to give the same
  result for the same input. C's `long double` is covered for x86.
- **Heap** allocations are separate objects. Out-of-bounds access, use after free and
  double free are undefined behaviour. A function that returns new memory is compared
  by what is in it, not by its address. Leaks are not reported.
- **Global variables** are matched by name and must end the same. They start with the
  same unknown contents, since other calls may have changed them. If the two
  definitions give different first values, the first call is checked as well.
- **Input and output** are a history of events, such as "read from file 0" or "write
  these bytes to file 1". Both sides must produce the same history, and what they read
  can be any function of it. How the program ends is part of it: `exit(1)`, `exit(2)`
  and `abort()` all differ. `puts("hi")` equals printing `h`, `i` and a newline one
  by one. A call to a function that neither file defines is an event too, and may
  read and change any memory it can reach.
- **`println!` and `printf`** are compared by the text they print, so
  `println!("x = {x:>5}")` equals `printf("x = %5d\n", x)`.
- **Threads:** atomic operations are events that other threads can see and respond to,
  so both sides must perform the same ones in the same order. `--single-thread` assumes
  there are no other threads. Data races are not looked for.
- **Volatile** reads and writes must match one for one.
- **Function pointers**, including Rust's `dyn` calls and callbacks passed in as
  arguments, and **vectors** are followed. So are **exceptions** (`invoke` and
  `landingpad`), though the built-in C++ setup compiles without them.
- **Library code** such as Rust's `Vec` is included when a proof needs to look inside it.

## Install

Linux, with Rust and clang (`apt install clang`):

```
cargo install --git https://github.com/rohitd42/proof-compiler
```

The build downloads a prebuilt [Z3](https://github.com/Z3Prover/z3/releases). To use
the system's instead (`apt install libz3-dev`), add `--no-default-features`; versions
before 4.15 prove less.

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
# Optional: like ir, but with the library functions the program uses included.
whole = ["mylangc", "--emit-llvm", "--with-library", "{input}", "-o", "{output}"]
# Optional: a shared library, so differences can be confirmed by running them.
shared = ["mylangc", "--shared", "{input}", "-o", "{output}"]
# Optional: runtime functions that do nothing a caller can see.
ignore = ["mylang_marker"]
# Optional: runtime functions that end the program abnormally, such as the panic
# handler. Give whole names; * stands for any text.
aborts = ["mylang_panic", "mylang_check_*"]
```

For a language built on MLIR, lower to the LLVM dialect and finish with
`mlir-translate --mlir-to-llvmir`. The built-in entries are in
[`languages.toml`](languages.toml).

A panic is a call to a function that is marked `noreturn` and listed under `aborts`,
or `llvm.trap`. C's `abort` is always on the list. All of these count as the same way
to end. Any other function that does not return is an event, compared by its name and
arguments. An allocator is recognised by LLVM's `allockind`
attribute or as `malloc`, `calloc`, `realloc` and `free`.

## Limits

- No tool can decide equality for all programs, so some equal functions will always end
  in `UNKNOWN` or `PROVED UP TO N`.
- Loops that do different work each round, such as filling a list and then adding it up
  against adding directly, are usually only proven up to a bound.
- Inline assembly gives `UNKNOWN`.
- Two sides that use atomics differently, but where no other thread could tell, are not
  proven without `--single-thread`.
- Printed numbers are compared by value and layout. When the languages spell a value
  differently, as with `NaN` and `nan`, that is reported as a difference. A few layouts
  that happen to print the same text give `UNKNOWN`.
- Functions with side effects other than printing are never run to confirm a difference.
- Where LLVM leaves a float result open, such as the sign of `min(+0, -0)` or the bits
  of a NaN, the same operation on the same operands is taken to give the same on both
  sides. For which NaN comes out, `a + b` and `b + a` count as the same operation.
- `a * b + c` gives `UNKNOWN` where the compiler is free to round only once and the
  processor can do that: with clang on Arm, or on x86-64 with `-mfma`.
- If one side writes a value back to memory that already holds it and the other does
  not, that counts as equal, with a line saying that this memory must be writable.
- Heavy arithmetic, such as two different ways of multiplying 64-bit numbers, can
  time out.
- The claim is about the LLVM IR at the chosen `--opt-level`, not about the source
  or the final machine code. Optimisers can remove undefined behaviour, so
  `--opt-level 0` shows more of it.
- Memory contents are not compared when a function panics or ends the program.
- `realloc(p, 0)` in C is taken to free `p` and return null, as glibc does. `stdin`,
  `stdout` and `stderr` are taken to never be reassigned.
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
  functions that differ only after many iterations, or only in whether they end. The
  `audit`, `numbers`, `addresses`, `flags` and `caught` files hold differences that an earlier
  version missed.

```
cargo test --release
```
