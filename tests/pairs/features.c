#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
void seen(const int *); int fill(int *, int); void say(const char *, size_t); int lock(void *); int unlock(void *);
static int inc(int x) { return (unsigned)x + 1; }
static int dbl(int x) { return (unsigned)x * 2; }
struct shape { uint32_t (*area)(const struct shape *); uint32_t a, b; };
static uint32_t square(const struct shape *s) { return s->a * s->a; }
static uint32_t rect(const struct shape *s) { return s->a * s->b; }
struct big { long a[5]; };
static _Atomic uint32_t flag;

int same_apply(int (*f)(int), int x) { int y = f(x); return f(y); }
int same_table(uint32_t i, int x) { static int (*const t[2])(int) = {inc, dbl}; return t[i % 2](x); }
uint32_t same_dynamic(uint32_t k, uint32_t a, uint32_t b) { struct shape s = {k ? rect : square, a, b}; return s.area(&s); }
unsigned same_volatile(volatile unsigned *p) { *p = 1; unsigned a = *p, b = *p; return a ^ b; }
int same_local(int x) { int a = (unsigned)x * 2; seen(&a); return a; }
int same_filled(int n) { int b[4] = {0}; int r = fill(b, n); if (r < 0) return -1; return b[0] ^ b[3]; }
void same_words(int x) { if (x > 0) say("yes", 3); else say("no", 2); }
void same_locked(void *m, int *c) { lock(m); *c = (unsigned)*c + 1; unlock(m); }
int same_counted(atomic_int *c, int n) { return atomic_fetch_add(c, n); }
void same_publish(int *d, atomic_int *f, int v) { *d = v; atomic_store_explicit(f, 1, memory_order_release); }
void same_spin(void) { uint32_t z; do z = 0; while (!atomic_compare_exchange_strong_explicit(&flag, &z, 1, memory_order_acquire, memory_order_relaxed)); atomic_store_explicit(&flag, 0, memory_order_release); }
const char *same_name(int k) { return k == 0 ? "zero" : "other"; }
long same_by_value(struct big b, long k) { return b.a[0] ^ b.a[4] ^ k; }
void same_each(const int *p, unsigned n, void (*f)(int)) { for (unsigned i = 0; i < n; i++) f(p[i]); }
void same_print(int x) { printf("x = %d!\n", x); }
void same_layout(uint8_t a, long b, unsigned c) { printf("%u %8ld %08x 0x%x %-5ld| \n", a, b, c, c, b); }
void same_order(int a, int b) { printf("%d%d%d %d %d\n", a, a, b, a, b); }
void same_marks(unsigned b) { printf("0xFF 0o17 0b101 0x%X 0o%o\n", b, b); }
void same_error(int x) { fprintf(stderr, "bad: %d\n", x); }

int different_apply(int (*f)(int), int x) { f(x); return f(x); }
int different_table(uint32_t i, int x) { static int (*const t[2])(int) = {dbl, inc}; return t[i % 2](x); }
void different_volatile(volatile unsigned *p) { *p = 1; }
int different_local(int x) { int a = (unsigned)x * 3; seen(&a); return (unsigned)x * 2; }
void different_words(int x) { if (x > 0) say("yes", 3); else say("No", 2); }
void different_locked(void *m, int *c) { int v = *c; lock(m); *c = (unsigned)v + 1; unlock(m); }
void different_publish(int *d, atomic_int *f, int v) { atomic_store_explicit(f, 1, memory_order_release); *d = v; }
const char *different_name(int k) { return k == 0 ? "zero" : "others"; }
long different_by_value(struct big b, long k) { return b.a[0] ^ b.a[3] ^ k; }
void different_each(const int *p, unsigned n, void (*f)(int)) { while (n--) f(p[n]); }
void different_print(int x) { printf("x = %d\n", x); }
void different_side(int x) { printf("%5d\n", x); }
void different_marks(void) { printf("0XFF\n"); }
void different_nan(double x) { printf("%.2f\n", x); }
