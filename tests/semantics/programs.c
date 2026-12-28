#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t tag; int32_t value; uint16_t extra; } Item;

int32_t mixed_arithmetic(int32_t a, int32_t b) { return (a ^ b) / ((b & 15) + 1) - (a >> 3) * 5; }
uint64_t wide_mix(uint64_t a, uint32_t b) { return (a * 0x9e3779b97f4a7c15u) ^ (a >> 29) ^ ((uint64_t)b << 17); }
int8_t narrow_types(int8_t a, uint8_t b) { return (int8_t)(a * 3 - b / 7); }
bool logic(int32_t a, int32_t b, bool c) { return (a < b && c) || (a == -b && !c); }
int64_t remainders(int64_t a, int64_t b) { if (b == 0 || b == -1) abort(); return a % b + a / b; }

uint32_t switch_table(uint8_t x) {
    switch (x % 9) { case 0: return 11; case 1: return 22; case 2: return 5; case 3: return 77; case 5: return 1; case 7: return 900; default: return x; }
}
static __attribute__((noinline)) uint32_t helper(uint32_t x, uint32_t *out) { *out = x * 3; return x ^ 0x55; }
uint32_t calls_with_out_param(uint32_t x) { uint32_t t; uint32_t r = helper(x, &t); return r + t; }
uint32_t recursion(uint8_t n) { return n < 2 ? n : recursion(n / 2) * 2 + recursion(n / 3); }

int32_t struct_pointer(Item *p) { p->value ^= p->tag; p->extra++; return p->value; }
uint32_t local_array(uint32_t x, uint8_t i) {
    uint8_t t[8];
    for (int k = 0; k < 8; k++) t[k] = (uint8_t)(x >> k * 3);
    t[i & 7] = 99;
    uint32_t r = 0;
    for (int k = 0; k < 8; k++) r = r * 7 + t[k];
    return r;
}
int32_t sum(const int32_t *p, size_t n) { uint32_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
void reverse(uint8_t *p, size_t n) { for (size_t i = 0; i < n / 2; i++) { uint8_t t = p[i]; p[i] = p[n - 1 - i]; p[n - 1 - i] = t; } }
void sort(int16_t *p, size_t n) {
    for (size_t i = 1; i < n; i++)
        for (size_t j = i; j > 0 && p[j - 1] > p[j]; j--) { int16_t t = p[j]; p[j] = p[j - 1]; p[j - 1] = t; }
}
void copy(uint8_t *restrict a, const uint8_t *restrict b, size_t n) { memcpy(a, b, n); }
void shift_up(uint8_t *p, size_t n) { memmove(p + 1, p, n); }
void clear(uint32_t *p, size_t n) { memset(p, 0, n * sizeof *p); }
uint32_t count(const uint8_t *p, uint8_t x, size_t n) { uint32_t c = 0; while (n--) c += *p++ == x; return c; }
uint8_t aliasing(uint8_t *a, uint8_t *b) { *a = 1; *b = 2; return *a; }
uint8_t checked_index(const uint8_t *p, uint8_t i) { if (i >= 8) abort(); return p[i]; }
uint32_t dispatch(uint32_t x, uint8_t steps) {
    int state = 0;
    for (int i = 0; i < (steps & 7); i++) {
        switch (state) {
        case 0: x += 7; state = x & 1 ? 1 : 2; break;
        case 1: x = x * 3 + 1; state = 2; break;
        case 2: x >>= 1; state = x > 100 ? 0 : 1; break;
        }
    }
    return x;
}

double float_steps(double a, float b, int32_t c) { return sqrt(fabs(a)) * b - c / 3.0 + floorf(b); }
float float_average(const float *p, size_t n) { float s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return n ? s / n : -1; }
int32_t float_order(double a, double b) { return a < b ? -1 : a > b ? 1 : a == b ? 0 : 2; }
uint32_t heap_reverse(const uint8_t *p, size_t n) {
    uint8_t *t = malloc(n + 1);
    if (!t) abort();
    for (size_t i = 0; i < n; i++) t[n - 1 - i] = p[i];
    t[n] = 5;
    uint32_t r = 0;
    for (size_t i = 0; i <= n; i++) r = r * 31 + t[i];
    free(t);
    return r;
}
uint32_t heap_grow(uint32_t x) {
    uint32_t *p = calloc(2, 4);
    if (!p) abort();
    p[0] = x;
    p = realloc(p, 16);
    if (!p) abort();
    p[2] = p[0] + p[1];
    p[3] = 9;
    uint32_t r = p[0] ^ p[2] * p[3];
    free(p);
    return r;
}
uint32_t text_length(uint8_t a, uint8_t b) { char t[4] = {(char)a, (char)b, 'x', 0}; return strlen(t); }
