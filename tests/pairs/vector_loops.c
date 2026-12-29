// Compared with vector_loops.ll: this file as clang -O2 vectorises it.
#include <stddef.h>
#include <stdint.h>
uint32_t sum(const uint32_t *p, size_t n) { uint32_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
uint32_t mix(const uint32_t *p, uint32_t n) { uint32_t s = 0; for (uint32_t i = 0; i < n; i++) s ^= p[i] * 3; return s; }
void bump(uint32_t *p, size_t n) { for (size_t i = 0; i < n; i++) p[i] += 5; }
