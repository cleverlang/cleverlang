/* SPEC-v3 §2.4, §2.6: out of memory inside arenas with `--trap=return`, from a C host.
 * Compiled together with the C of tests/cases/mem_limit_arena.clvr built with
 * `--trap=return` (included, so `clv_heap_used` and `clv_arena_cur` are visible): a trap
 * inside nested arenas skips their exits, and `clv_reset` must release them, so the
 * out-of-memory points never move. Prints the lines of reset.expect. */
#include CLV_GENERATED

#include <stdio.h>

static void show(const char *what, uint32_t st, uint64_t v) {
  if (st == 0) printf("%s: ok %llu\n", what, (unsigned long long)v);
  else printf("%s: status %u\n", what, st);
}

int main(void) {
  uint64_t r = 0;
  show("grow 16384", grow(16384, &r), r);
  show("grow 16385", grow(16385, &r), r);
  printf("arena open after the trap: %s\n", clv_arena_cur ? "yes" : "no");
  clv_reset();
  printf("after clv_reset: arena open %s, clv_heap_used %llu\n", clv_arena_cur ? "yes" : "no",
         (unsigned long long)clv_heap_used);
  show("grow 16384", grow(16384, &r), r);
  show("nested 16384 8193", nested(16384, 8193, &r), r);
  clv_reset();
  show("nested 16384 8192", nested(16384, 8192, &r), r);
  int good = 0;
  for (int k = 0; k < 100; k++) {
    if (nested(16384, 8193, &r) == 11) {
      clv_reset();
      if (grow(16384, &r) == 0 && r == 16384 && clv_heap_used == 0 && !clv_arena_cur &&
          plain(32768, &r) == 0 && r == 32768)
        good++;
    }
  }
  printf("cycles: %d of 100 trap inside nested arenas and then fit again\n", good);
  return 0;
}
