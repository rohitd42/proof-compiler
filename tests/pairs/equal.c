#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

uint32_t average(uint32_t a, uint32_t b) { return (a & b) + ((a ^ b) >> 1); }
uint32_t abs_diff(int32_t a, int32_t b) { return a > b ? (uint32_t)a - (uint32_t)b : (uint32_t)b - (uint32_t)a; }
bool is_power_of_two(uint32_t x) { return x && !(x & (x - 1)); }
uint32_t popcount(uint32_t x) {
    uint32_t n = 0;
    for (; x; x &= x - 1) n++;
    return n;
}
uint32_t leading_zeros(uint32_t x) {
    uint32_t n = 32;
    while (x) { x >>= 1; n--; }
    return n;
}
uint8_t reverse_bits(uint8_t x) {
    uint8_t r = 0;
    for (int i = 0; i < 8; i++) r |= ((x >> i) & 1) << (7 - i);
    return r;
}
uint32_t swap_bytes(uint32_t x) { return x << 24 | (x & 0xff00) << 8 | (x >> 8 & 0xff00) | x >> 24; }
uint32_t rotate(uint32_t x, uint32_t n) { return x << (n & 31) | x >> (-n & 31); }
int32_t clamp(int32_t x) { if (x > 100) return 100; if (x < -100) return -100; return x; }
int32_t sign(int64_t x) { return (x > 0) - (x < 0); }
int32_t saturating(int32_t a, int32_t b) {
    int64_t s = (int64_t)a + b;
    return s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : (int32_t)s;
}
int32_t max3(int32_t a, int32_t b, int32_t c) {
    int32_t m = c;
    if (b > m) m = b;
    if (a > m) m = a;
    return m;
}
bool leap_year(uint32_t y) { return y % 400 == 0 || (y % 4 == 0 && y % 100 != 0); }
uint8_t days_in_month(uint8_t m) {
    static const uint8_t days[] = {0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    return m < 13 ? days[m] : 0;
}
int32_t checked_div(int32_t a, int32_t b) {
    if (b == 0 || (b == -1 && a == INT32_MIN)) abort();
    return a / b;
}
uint32_t table_lookup(uint8_t i) {
    switch (i) {
    case 0: return 3;
    case 1: case 3: return 1;
    case 2: return 4;
    case 4: return 5;
    case 5: return 9;
    case 6: return 2;
    case 7: return 6;
    default: abort();
    }
}
int32_t sum(const int32_t *p, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) s += p[i];
    return s;
}
void swap(int32_t *a, int32_t *b) { int32_t x = *a, y = *b; *a = y; *b = x; }
void sort3(uint8_t *p) {
    uint8_t a = p[0], b = p[1], c = p[2];
    uint8_t lo = a < b ? a : b, hi = a < b ? b : a;
    uint8_t top = hi > c ? hi : c, rest = hi > c ? c : hi;
    p[0] = lo < rest ? lo : rest;
    p[1] = lo < rest ? rest : lo;
    p[2] = top;
}
ptrdiff_t find(const uint8_t *p, size_t n, uint8_t x) {
    for (const uint8_t *q = p; n; q++, n--)
        if (*q == x) return q - p;
    return -1;
}
void fill(uint16_t *p, size_t n, uint16_t x) { while (n--) *p++ = x; }
uint32_t factorial(uint32_t n) {
    uint32_t r = 1;
    for (; n > 1; n--) r *= n;
    return r;
}
uint8_t crc8(uint8_t c) {
    for (int i = 0; i < 8; i++) c = (uint8_t)(c << 1) ^ (-(c >> 7) & 0x07);
    return c;
}
uint8_t gcd(uint8_t a, uint8_t b) { return b ? gcd(b, a % b) : a; }
bool same_bytes(const uint8_t *p, const uint8_t *q, size_t n) {
    uint8_t d = 0;
    for (size_t i = 0; i < n; i++) d |= p[i] ^ q[i];
    return d == 0;
}
