#include <stdint.h>
#include <stdlib.h>
int different_reused_heap(void) { char *p = malloc(24); if (!p) return 0; uintptr_t a = (uintptr_t)p; free(p); char *q = malloc(24); uintptr_t b = (uintptr_t)q; free(q); return a == b; }
int same_two_heap(void) { char *p = malloc(24), *q = malloc(24); int r = p && q && (uintptr_t)p == (uintptr_t)q; free(p); free(q); return r; }
static int g1[2], g2[2];
void same_set(int i, int j) { g1[i & 1] = j; g2[i & 1] = i; }
int different_past_end(int i, int j) { return &g1[i & 3] == &g2[j & 1]; }
int same_inside(int i, int j) { return &g1[i & 1] == &g2[j & 1]; }
int different_loop_heap(int n) { uintptr_t prev = 0; int moved = 0; char *keep[2] = {0, 0};
  for (int i = 0; i < n; i++) { char *p = malloc(8); if (!p) break; moved |= prev != 0 && (uintptr_t)p != prev; prev = (uintptr_t)p; free(keep[i & 1]); keep[i & 1] = p; }
  free(keep[0]); free(keep[1]); return moved; }
int different_loop_leak(int n) { uintptr_t prev = 0; int moved = 0;
  for (int i = 0; i < n; i++) { char *p = malloc(8); moved |= prev != 0 && (uintptr_t)p != prev; prev = (uintptr_t)p; }
  return moved; }
