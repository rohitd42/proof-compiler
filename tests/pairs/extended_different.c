#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

uint32_t loop_off_by_one(const uint32_t *p, uint32_t n) { uint32_t s = 0; for (uint32_t i = 1; i < n; i++) s += p[i]; return s; }
uint32_t loop_late(uint32_t n) { uint32_t r = 0; for (uint32_t i = 0; i < n; i++) r = r * 3 ^ i; return r; }
void loop_order(uint32_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[n - 1 - i] = i; }
uint32_t recursive_base(uint32_t n) { return n ? recursive_base(n - 1) * 3 + n : 2; }

float float_associative(float a, float b, float c) { return a + (b + c); }
float float_nan_max(float a) { return a <= 0 ? 0 : a; }
bool float_less(double a, double b) { return !(a >= b); }
float float_minus_zero(float a) { return a; }
int32_t float_to_int(float a) { return (int32_t)a; }
float float_rounding(float a) { return a / 10.0f; }

uint32_t *heap_value(uint32_t x) { uint32_t *p = malloc(4); if (!p) abort(); *p = x + 1; return p; }
uint32_t *heap_size(uint32_t x) { uint32_t *p = malloc(4); if (!p) abort(); *p = x; return p; }
uint32_t heap_forgets(uint32_t *p) { return *p; }
uint32_t heap_use_after(uint32_t *p) { free(p); return *p; }
uint32_t *heap_alias(uint32_t x, uint32_t *out) { *out = x; return out; }

uint32_t COUNTER, OTHER;
uint32_t global_step(uint32_t x) { COUNTER += x + 1; return x; }
void global_wrong(uint32_t x) { OTHER = x; }
void global_loop(uint32_t n) { for (uint32_t i = 0; i < n; i++) COUNTER = COUNTER * 31 + i + (i == 5); }

void io_text(void) { puts("hi!"); }
void io_order(int a) { write(1, "x", 1); putchar(a & 127); }
void io_upper(void) { int c; while ((c = getchar()) >= 0) putchar(c >= 'a' && c <= 'z' ? c - 32 : c); }
int io_short_write(void) { char b[8] = {0}; ssize_t n = read(0, b, sizeof b); if (n <= 0) return 0; return write(1, b, sizeof b); }
void io_exit(uint8_t x) { if (x > 3) exit(2); }
void io_before_panic(uint32_t x) { if (x == 9) abort(); putchar(65); }
