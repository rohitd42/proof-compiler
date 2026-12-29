// Pairs an audit of the checker found, against audit_b.c. Those called
// `different` were once reported as proven.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <stdatomic.h>
#include <math.h>

void die(int) __attribute__((noreturn));
void ext(void);
void foo(void);
extern void maybe(void) __attribute__((weak));

// How a program ends.
int different_exit_code(int x) { if (x == 7) exit(1); return x; }
int different_quick_exit(int x) { if (x == 7) quick_exit(1); return x; }
int different_death(int x) { if (x == 7) die(1); return x; }
int different_exit_or_abort(int x) { if (x == 7) exit(134); return x; }
int same_exit(int x) { if (x == 7) quick_exit(3); return x; }
int same_death(int x) { if (x == 7) die(x); return x; }
int same_abort(int x) { if (x == 7) abort(); return x; }

// Printing.
int different_count(void) { return printf("ab"); }
int same_count(int x) { return printf("n=%d\n", x); }
int same_known_count(void) { return printf("abc"); }
int bounded_count_of_text(const char *s) { return printf("<%s>", s); }
void different_wide_text(void) { printf("%ls", (wchar_t *)L"ab"); }
void different_argument_size(int x) { printf("%ld\n", x); }
void different_argument_kind(long x) { printf("%f\n", x); }
void different_empty_zero(int x) { printf("%1.0d\n", x); }

// Addresses.
int different_function_address(void (*p)(void)) { return p == foo; }
int same_function_address(void (*p)(void)) { return p == foo; }
int same_function_not_null(void) { return foo != 0; }
long different_high_address(long *p) { return *p + ((unsigned long)p >> 46); }
long same_high_address(long *p) { return *p + ((unsigned long)p >> 47); }
int different_weak(void) { if (maybe) maybe(); return 1; }
int same_weak(void) { if (maybe) maybe(); return 1; }

// Variables.
extern int only_here;
int different_changed_outside(void) { int a = only_here; ext(); return only_here - a; }
static int hidden;
void set_hidden(void) { hidden = 1; }
int different_changed_by_callback(void) { int a = hidden; ext(); return hidden - a; }
extern int both;
int same_changed_outside(void) { int a = both; ext(); return both - a; }
static _Thread_local int tally;
int different_thread_local(void) { return ++tally; }
static _Thread_local int own;
int same_thread_local(void) { return ++own; }
static int start = 5;
int different_start(void) { return start++; }
static int reset = 5;
int same_despite_start(void) { reset = 1; return reset; }

// Memory.
void different_fence(int *p, int *q, int *r) { *p = 1; atomic_thread_fence(memory_order_seq_cst); *r = *q; }
void same_signal_fence(int *p, int *q, int *r) { *p = 1; atomic_signal_fence(memory_order_seq_cst); *r = *q; }
struct S { long a[3]; };
void different_volatile_copies(struct S *p) { struct S z = {{0}}; *(volatile struct S *)p = z; *(volatile struct S *)p = z; }
void same_volatile_copy(struct S *p) { struct S z = {{0}}; *(volatile struct S *)p = z; }
int different_overlap(char *d, char *s, unsigned long n, int k) { if (n < 2000) return 0; memcpy(d, s, n); int t = 0; for (int i = 0; i < k; i++) t ^= i; return t; }
int same_long_copy(char *d, char *s, unsigned long n, int k) { if (n < 2000) return 0; memcpy(d, s, n); int t = 0; for (int i = 0; i < k; i++) t ^= i; return t; }
int different_order_of_bytes(char *a, char *b, unsigned long n, int k) { if (n < 2000) return 0; int t = memcmp(a, b, n) < 0; for (int i = 0; i < k; i++) t ^= i; return t; }
int same_equal_bytes(char *a, char *b, unsigned long n, int k) { if (n < 2000) return 0; int t = memcmp(a, b, n) == 0; for (int i = 0; i < k; i++) t ^= i; return t; }
void *different_empty_realloc(unsigned long n) { char *p = malloc(1); return realloc(p, n == 0 ? 0 : 8); }
void noted_same_value(int *p) { if (*p != 0) *p = 0; }
void silent_same_value(int *p) { *p = 0; }
int noted_overlap(int *restrict a, int *restrict b, int n) { int s = 0; for (int i = 0; i < n; i++) { a[i] = i; s ^= b[i]; } return s; }
