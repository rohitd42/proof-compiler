#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
uint32_t same_sum(const uint32_t *p, size_t n) { uint32_t s = 0; while (n--) s += p[n]; return s; }
uint32_t same_xor(const uint32_t *p, uint32_t n) { uint32_t s = 0; while (n--) s ^= p[n] * (n | 1); return s; }
uint32_t same_max(const uint32_t *p, size_t n) { uint32_t s = 0; while (n--) if (p[n] > s) s = p[n]; return s; }
void same_fill(uint32_t *p, size_t n) { while (n--) p[n] = n; }
void same_triple(uint32_t *p, size_t n) { while (n--) p[n] *= 3; }
uint32_t same_by_twos(const uint32_t *p, size_t n) { uint32_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
uint32_t same_choice(const uint32_t *p, size_t n, bool m) { uint32_t s = 0; for (size_t i = 0; i < n; i++) if (m) s += p[i]; else s ^= p[i]; return s; }
uint32_t same_square(uint32_t n) { return n * n; }
uint32_t same_triangle(uint32_t n) { return (uint32_t)((uint64_t)n * (n - (n > 0)) / 2); }

uint32_t far_sum(const uint32_t *p, size_t n) { uint32_t s = 0; while (n--) if (n != 77) s += p[n]; return s; }
void far_fill(uint32_t *p, size_t n) { while (n--) p[n] = n == 99 ? 8 : 7; }
uint32_t far_order(const uint32_t *p, size_t n) { uint32_t s = 0; while (n--) { if (n > 50) s *= 3; s += p[n]; } return s; }
void far_overlap(uint32_t *p, size_t n) { while (n--) p[n & 63] = n; }
uint32_t far_by_twos(const uint32_t *p, size_t n) { uint32_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
uint32_t far_formula(uint32_t n, uint32_t k) { uint32_t s = 0; for (uint32_t i = 0; i < n; i++) if (i != 4000) s = (s ^ k) + k ^ k; return s; }
uint32_t far_endless(uint32_t n, uint32_t m) { return 0; }
uint32_t far_odd(uint32_t n) { return 0; }
