#include <stddef.h>
#include <stdint.h>

uint32_t average(uint32_t a, uint32_t b) {
    return (a & b) + ((a ^ b) >> 1);
}

uint32_t popcount(uint32_t x) {
    uint32_t n = 0;
    for (; x; x &= x - 1) n++;
    return n;
}

int32_t sum(const int32_t *p, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) s += p[i];
    return s;
}

int32_t add(int32_t a, int32_t b) {
    return a + b;
}
