#include <stdint.h>
#include <stdlib.h>
int different_reused_heap(void) { char *p = malloc(24); if (!p) return 0; free(p); char *q = malloc(24); free(q); return 0; }
int same_two_heap(void) { char *p = malloc(24), *q = malloc(24); free(q); free(p); return 0; }
static int g1[2], g2[2];
void same_set(int i, int j) { g1[i & 1] = j; g2[i & 1] = i; }
int different_past_end(int i, int j) { return 0; }
int same_inside(int i, int j) { return 0; }
int different_loop_heap(int n) { char *keep[2] = {0, 0};
  for (int i = 0; i < n; i++) { char *p = malloc(8); if (!p) break; free(keep[i & 1]); keep[i & 1] = p; }
  free(keep[0]); free(keep[1]); return 0; }
int different_loop_leak(int n) { 
  for (int i = 0; i < n; i++) { char *p = malloc(8); }
  return 0; }
