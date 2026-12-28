#include <stdint.h>
int next_event(int kind);
void update(uint32_t *p, uint32_t by);
int same_events(uint32_t n) { int s = 0; for (uint32_t i = 0; i < n; i++) s = (unsigned)s + next_event(i); return s; }
uint32_t same_memory(uint32_t *p) { update(p, 3); return *p; }
void different_order(int a, int b) { next_event(b); next_event(a); }
uint32_t different_memory(uint32_t *p) { update(p, 3); return *p; }
