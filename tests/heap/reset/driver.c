/* SPEC-v3 §2.4, §2.11: `--trap=return` and `clv_reset` from a C host. Every export of
 * reset.clvr returns a status (0 ok, 1 overflow, 3 index out of bounds, 11 out of memory,
 * 255 trapped and not reset) and writes its result through its last pointer parameter.
 * Prints one line per step; tests/heap/reset/run.sh compares them with reset.expect. */
#include <stdint.h>
#include <stdio.h>

typedef unsigned __int128 u128;
uint32_t grow(uint64_t n, uint64_t *out);
uint32_t sum(uint64_t a, uint64_t b, uint64_t *out);
uint32_t poke(uint64_t *a, uint64_t i);
uint32_t wide(uint64_t a, uint64_t b, u128 *out);
uint32_t clv_trap_status(void);
void clv_reset(void);

static void show_(const char *what, uint32_t st, uint64_t v) {
  if (st == 0) printf("%s: ok %llu\n", what, (unsigned long long)v);
  else printf("%s: status %u\n", what, st);
}
/* the call runs before its result is read: function arguments are evaluated in an unspecified
 * order (gcc reads `r` first, so `show_(.., sum(2, 3, &r), r)` would print the old `r`) */
#define show(what, call, v) do { uint32_t st_ = (call); show_((what), st_, (v)); } while (0)

int main(void) {
  uint64_t r = 0;
  show("sum 2 3", sum(2, 3, &r), r);
  show("sum max 1", sum(UINT64_MAX, 1, &r), r);
  show("sum 2 3 before reset", sum(2, 3, &r), r);
  printf("trap status: %u\n", clv_trap_status());
  clv_reset();
  printf("trap status after reset: %u\n", clv_trap_status());
  show("sum 2 3", sum(2, 3, &r), r);
  show("grow 32768", grow(32768, &r), r);
  show("grow 32769", grow(32769, &r), r);
  clv_reset();
  show("grow 32768", grow(32768, &r), r);
  uint64_t a[4] = {1, 2, 3, 4};
  show("poke 2", poke(a, 2), a[2]);
  show("poke 4", poke(a, 4), 0);
  clv_reset();
  u128 w = 0;
  uint32_t st = wide(UINT64_MAX, UINT64_MAX, &w);
  printf("wide max max: %s %016llx%016llx\n", st == 0 ? "ok" : "status", (unsigned long long)(w >> 64),
         (unsigned long long)w);
  /* a long-running host: the out-of-memory point never moves */
  int good = 0;
  for (int k = 0; k < 100; k++) {
    if (grow(32769, &r) == 11) { clv_reset(); if (grow(32768, &r) == 0 && r == 32768) good++; }
  }
  printf("cycles: %d of 100 trap at 32769 and then fit 32768\n", good);
  return 0;
}
