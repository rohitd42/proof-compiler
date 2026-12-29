# Wider coverage: design

Status: requested 2026-12-28; extends the induction and effects design. Goal: remove the
limits that design listed.

## Outside code and threads

An unknown function, a callback, or another thread can read and write the caller's
memory, globals, and any local object whose address got out. Such a step takes all of
that as input and leaves an unknown result in its place. The unknown is the same on both
sides when the inputs were, which is all equality needs.

- Calls, volatile accesses and atomic operations are events in the history.
- Between two events a thread's plain writes are not observable, because looking would be
  a data race. So plain accesses may be reordered between atomics but not across them.
- If the atomics differ, the check is repeated for one thread. That result is only
  reported as a proof with `--single-thread`.

## Printing

`printf` and Rust's formatting templates become the same events: literal bytes, or "this
number in this layout". Digits of an unknown number are not modelled. A difference found
this way counts only if running both functions prints different text.

## Loops that do not match

- **Uneven steps.** One side may take several trips for one of the other's, up to 8. This
  covers unrolling and vectorising. Partial results in vector lanes are related to the
  scalar by sum, xor, or, and, minimum or maximum.
- **Loop against formula.** The side without a loop waits at the loop's entry. Relations
  may include products of variables. The loop must also be shown to end, by a measure
  that decreases.
- **Opposite order.** One loop is run backwards if any two of its trips can be swapped
  from any state, and the number of trips is the same. Loops with events, allocation or
  recursion are refused.
- Candidate relations are learnt from concrete runs. As before, a wrong candidate
  costs time but cannot give a wrong proof: every relation is proven afterwards.

## Library code

When a proof stops at a function that has no body, the program is compiled again with its
libraries (`whole` in `languages.toml`) and only the stuck functions are checked again.

## Solver

Each question is put to Z3 in up to three ways: bit by bit, after simplification, and as
integer arithmetic. From the integer mode only "no counterexample" is accepted. A test
compares it with exhaustive search on small widths. Z3 is downloaded by default because
older versions lack this mode.

## Non-goals

Inline assembly, detecting data races, and relating loops that build a data structure to
ones that do not.
