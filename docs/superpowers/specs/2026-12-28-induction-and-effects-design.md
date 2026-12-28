# Induction, floats, heap, globals and I/O: design

Status: requested 2026-12-28; extends the function equivalence design.

## Loops

Bounded unrolling still runs first: it finds differences quickly and shows that the
claim is not about an empty set of inputs. If it can only prove a bound, induction
is tried.

- Every loop that needed the bound is cut at a block all its iterations pass.
  Loops are matched between the sides by position.
- A relation over both sides' live values is inferred at each cut: linear equalities
  modulo 2^n (this finds `p = base + 4*i` and `i + k = n`), and orderings between
  values. Candidates start too strong and are weakened by solver counterexamples
  until what remains is preserved by one iteration.
- Then every segment between cuts must keep the sides in step: same next cut, or the
  same outcome.
- No shrinking measure is needed. Two deterministic programs that stay in step
  either both finish, equally, or both run forever. "Both run forever" counts as equal.
- Recursion: the recursive calls on both sides are one unknown function that can
  return, abort, be undefined or diverge. Equality for every such function gives
  equality by induction on call depth.
- Products and quotients of two unknowns are first treated as unknown functions of their
  operands, which is far cheaper. What holds for every function holds for the real one;
  exact arithmetic is the fallback.
- Failing to find a relation proves nothing; the bounded answer stands.

## Floats

IEEE 754 half, float and double, default rounding, no flush-to-zero. Results that
are NaN are equal whatever their payload. Where LLVM leaves a choice open (NaN
payload, sign of `min(+0,-0)`), both sides are taken to choose the same for the same
operands. Library functions such as `sin` are the same unknown function on both sides.

## Heap

Each allocation is a separate object with its own size, contents and live flag.
Allocation is assumed to succeed up to 2^46 bytes and to fail above. Freeing memory
the caller passed in is visible to the caller. Allocators are recognised by LLVM's
`allockind` attribute or by C name, never by source language.

## Globals

Mutable globals are matched by name (ignoring case and mangling) and size, start with
the same unknown contents, and must end equal. Atomics are treated as ordinary accesses
on one thread, which is stated as an assumption.

## I/O

The outside world is a history. Each external action extends it, and its result is a
function of the history so far. Two runs are equal only if the histories are. Standard
output is compared byte by byte, so `puts("hi")` equals three `putchar` calls. A history
before a panic counts too. Functions that perform I/O are never run natively.

## Non-goals

Vectors, threads, volatile access, exception unwinding, and matching one language's
formatted-printing library against another's.
