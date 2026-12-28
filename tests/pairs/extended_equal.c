#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

uint32_t loop_sum(const uint32_t *p, uint32_t n) { uint32_t s = 0; for (uint32_t i = 0; i < n; i++) s += p[i]; return s; }
uint32_t loop_slice_sum(const uint32_t *p, size_t n) {
    if (n == 0 || n > (size_t)1 << 40) return 0;
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) s += p[i];
    return s;
}
void loop_fill(uint32_t *p, uint32_t n, uint32_t v) { for (uint32_t i = 0; i < n; i++) p[i] = i ^ v; }
uint32_t loop_power(uint32_t b, uint32_t e) { uint32_t r = 1; while (e--) r *= b; return r; }
uint32_t loop_gcd(uint32_t a, uint32_t b) { while (b) { uint32_t t = a % b; a = b; b = t; } return a; }
uint32_t loop_collatz(uint64_t n) { uint32_t s = 0; for (; n > 1; s++) n = n & 1 ? 3 * n + 1 : n >> 1; return s; }
uint32_t loop_matrix(const uint32_t *m, uint32_t rows, uint32_t cols) {
    uint32_t s = 0;
    for (uint32_t r = 0; r < rows; r++)
        for (uint32_t c = 0; c < cols; c++) s += m[c] * r;
    return s;
}
uint32_t loop_two(uint8_t *p, uint32_t n) {
    uint32_t s = 0;
    for (uint32_t i = 0; i < n; i++) p[i] *= 3;
    for (uint32_t i = 0; i < n; i++) s += p[i];
    return s;
}
uint32_t recursive_factorial(uint32_t n) { return n ? n * recursive_factorial(n - 1) : 1; }
uint32_t recursive_fib(uint32_t n) { return n < 2 ? n : recursive_fib(n - 1) + recursive_fib(n - 2); }

double float_lerp(double a, double b, double t) { return a + t * (b - a); }
double float_mixed(double a, float b) { return (1.5 + a) * b - sqrt(a); }
float float_clamp(float x) { return x < 0 ? 0 : x > 1 ? 1 : x; }
bool float_is_nan(double x) { return x != x; }
uint32_t float_bits(float x) { x = fabsf(x); uint32_t b; memcpy(&b, &x, 4); return b; }
double float_from_int(int32_t a, uint64_t b) { return (double)a / (double)b; }
int32_t float_to_int(double x) { return x >= -1000 && x <= 1000 ? (int32_t)x : 0; }
double float_trig(double x) { double s = sin(x), c = cos(x); return s * s + c * c; }
float float_halve(float x) { return x * 0.5f; }
double float_dot(const double *a, const double *b, uint32_t n) { double s = 0; for (uint32_t i = 0; i < n; i++) s += a[i] * b[i]; return s; }

uint32_t heap_local(uint32_t x) {
    uint32_t *p = malloc(8);
    if (!p) return 0;
    p[0] = x; p[1] = x ^ 7;
    uint32_t r = p[0] + p[1];
    free(p);
    return r;
}
uint32_t *heap_new(uint32_t x) { uint32_t *p = malloc(4); if (!p) abort(); *p = x; return p; }
void heap_delete(uint32_t *p) { free(p); }
struct node { uint64_t value; struct node *next; };
struct node *heap_node(uint64_t value, struct node *next) { struct node *n = malloc(sizeof *n); if (!n) abort(); n->next = next; n->value = value; return n; }
void heap_push(struct node **head, uint64_t value) { struct node *n = malloc(sizeof *n); if (!n) abort(); n->value = value; n->next = *head; *head = n; }
uint32_t heap_length(const struct node *n) { uint32_t k = 0; for (; n; n = n->next) k++; return k; }
void heap_free_list(struct node *n) { while (n) { struct node *next = n->next; free(n); n = next; } }
uint64_t heap_squares(uint32_t n) {
    uint32_t *v = malloc(n * sizeof *v);
    if (!v) abort();
    for (uint32_t i = 0; i < n; i++) v[i] = i * i;
    uint64_t s = 0;
    for (uint32_t i = 0; i < n; i++) s += v[i];
    free(v);
    return s;
}

uint32_t COUNTER = 5;
static uint64_t total;
uint32_t TABLE[64];
uint32_t global_bump(uint32_t x) { return COUNTER += x; }
uint64_t global_total(uint32_t x) { return total += (uint64_t)COUNTER * x; }
uint32_t global_table(uint32_t i, uint32_t v) { uint32_t old = TABLE[i % 64]; TABLE[i % 64] = v; return old; }
void global_loop(uint32_t n) { for (uint32_t i = 0; i < n; i++) total = total * 31 + i; }

void io_hello(void) { puts("hi"); }
ssize_t io_write(void) { return write(1, "done", 4); }
void io_upper(void) { int c; while ((c = getchar()) >= 0) putchar(c >= 'a' && c <= 'z' ? c - 32 : c); }
int io_copy(void) {
    char b[16];
    ssize_t n;
    while ((n = read(0, b, sizeof b)) > 0)
        if (write(1, b, n) != n) return -2;
    return n;
}
