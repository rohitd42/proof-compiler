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

int different_exit_code(int x) { if (x == 7) exit(0); return x; }
int different_quick_exit(int x) { if (x == 7) quick_exit(0); return x; }
int different_death(int x) { if (x == 7) die(2); return x; }
int different_exit_or_abort(int x) { if (x == 7) abort(); return x; }
int same_exit(int x) { if (x == 7) quick_exit(x - 4); return 0 + x; }
int same_death(int x) { if (x == 7) die(7); return x; }
int same_abort(int x) { if (x == 7) __builtin_trap(); return x; }

int different_count(void) { printf("a"); return printf("b"); }
int same_count(int x) { return fprintf(stdout, "n=%d\n", x); }
int same_known_count(void) { printf("abc"); return 3; }
int bounded_count_of_text(const char *s) { return fprintf(stdout, "<%s%c", s, '>'); }
void different_wide_text(void) { printf("%s", (char *)L"ab"); }
void different_argument_size(int x) { printf("%d\n", x); }
void different_argument_kind(long x) { double d; memcpy(&d, &x, 8); printf("%f\n", d); }
void different_empty_zero(int x) { printf("%.0d\n", x); }

int different_function_address(void (*p)(void)) { return 0; }
int same_function_address(void (*p)(void)) { return foo == p ? 1 : 0; }
int same_function_not_null(void) { return 1; }
long different_high_address(long *p) { return *p; }
long same_high_address(long *p) { return *p; }
int different_weak(void) { maybe(); return 1; }
int same_weak(void) { if (!maybe) return 1; maybe(); return 1; }

int different_changed_outside(void) { ext(); return 0; }
int different_changed_by_callback(void) { ext(); return 0; }
extern int both;
int same_changed_outside(void) { int a = both; ext(); return -a + both; }
static int tally;
int different_thread_local(void) { return ++tally; }
static _Thread_local int own;
int same_thread_local(void) { own += 1; return own; }
static int start = 7;
int different_start(void) { return start++; }
static int reset = 7;
int same_despite_start(void) { reset = 1; return 1; }

void different_fence(int *p, int *q, int *r) { *p = 1; atomic_signal_fence(memory_order_seq_cst); *r = *q; }
void same_signal_fence(int *p, int *q, int *r) { *p = 1; atomic_signal_fence(memory_order_seq_cst); int v = *q; *r = v; }
struct S { long a[3]; };
void different_volatile_copies(struct S *p) { struct S z = {{0}}; *(volatile struct S *)p = z; }
void same_volatile_copy(struct S *p) { struct S z; memset(&z, 0, sizeof z); *(volatile struct S *)p = z; }
int different_overlap(char *d, char *s, unsigned long n, int k) { if (n < 2000) return 0; memmove(d, s, n); int t = 0; for (int i = 0; i < k; i++) t ^= i; return t; }
int same_long_copy(char *d, char *s, unsigned long n, int k) { if (n < 2000) return 0; memcpy(d, s, n); int t = 0; for (int i = 0; i < k; i++) t = i ^ t; return t; }
int different_order_of_bytes(char *a, char *b, unsigned long n, int k) { if (n < 2000) return 0; int t = bcmp(a, b, n) < 0; for (int i = 0; i < k; i++) t ^= i; return t; }
int same_equal_bytes(char *a, char *b, unsigned long n, int k) { if (n < 2000) return 0; int t = bcmp(a, b, n) == 0; for (int i = 0; i < k; i++) t ^= i; return t; }
void *different_empty_realloc(unsigned long n) { char *p = malloc(1); void *q = realloc(p, n == 0 ? 0 : 8); if (!q) abort(); return q; }
void noted_same_value(int *p) { *p = 0; }
void silent_same_value(int *p) { *p = 0; }
int noted_overlap(int *restrict a, int *restrict b, int n) { int s = 0; for (int i = 0; i < n; i++) { s ^= b[i]; a[i] = i; } return s; }
