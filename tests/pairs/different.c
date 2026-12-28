#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

uint32_t average_overflows(uint32_t a, uint32_t b) { return ((uint64_t)a + b) / 2; }
int32_t signed_shift(int32_t x) { return (uint32_t)x >> 4; }
uint32_t one_value_off(uint32_t x) { return x == 0xdeadbeef ? 0 : x; }
int32_t division_rounds(int32_t x) { return x >> 1; }
int32_t sign_extension(int8_t x) { return x; }
bool comparison_edge(int32_t x) { return x >= 1000; }
uint8_t misses_panic(uint8_t i) { return i < 3 ? (i + 1) * 10 : 0; }
int32_t off_by_one(const int32_t *p, size_t n) {
    uint32_t s = 0;
    for (size_t i = 1; i < n; i++) s += p[i];
    return s;
}
void extra_write(uint8_t *p) { p[0] = 1; p[1] = 2; }
void aliasing_matters(int32_t *a, int32_t *b) { *a = *(uint32_t *)a + 2u * *b; }
uint8_t fifth_element(const uint8_t *p) { return p[0] ^ p[1] ^ p[2] ^ p[3]; }

int32_t undefined_overflow(int32_t a, int32_t b) { return a + b; }
uint32_t undefined_division(uint32_t a, uint32_t b) { return a / b; }
uint32_t undefined_shift(uint32_t a, uint32_t b) { return a << b; }
