/* SPEC-v3 §2.6: scoped arenas from C. Compiled together with the C of
 * tests/cases/heap_arena.clvr (included below, so `clv_heap_used` and `clv_arena_cur`,
 * statics of the runtime, are visible): every export runs a few times, must give the value
 * of heap_arena.expect, and leave the heap empty (`clv_heap_used == 0`, every arena
 * released) after each call. tests/heap/arena/run.sh builds it plain and with ASan + UBSan. */
#include CLV_GENERATED

#include <stdio.h>

static int fails;

static void report(const char *name, uint64_t a, uint64_t b, int round, uint64_t got, uint64_t want) {
  if (got != want || clv_heap_used != 0 || clv_arena_cur != 0) {
    printf("FAIL %s(%llu, %llu) round %d: %llu (want %llu), clv_heap_used = %llu, arena %s\n", name,
           (unsigned long long)a, (unsigned long long)b, round, (unsigned long long)got,
           (unsigned long long)want, (unsigned long long)clv_heap_used, clv_arena_cur ? "open" : "closed");
    fails++;
  }
}

static void check1(const char *name, uint64_t (*f)(uint64_t), uint64_t n, uint64_t want) {
  for (int round = 0; round < 3; round++) report(name, n, 0, round, f(n), want);
}

static void check2(const char *name, uint64_t (*f)(uint64_t, uint64_t), uint64_t a, uint64_t b,
                   uint64_t want) {
  for (int round = 0; round < 3; round++) report(name, a, b, round, f(a, b), want);
}

int main(void) {
  check1("scratch", scratch, 100000, 12842320u);
  check1("strings", strings, 200, 7576432416142190969u);
  check2("mapStats", mapStats, 2000, 77, 50016932u);
  check1("nested", nested, 120, 576790u);
  check1("outerRead", outerRead, 5000, 1270435345u);
  check2("early", early, 300, 90, 4095u);
  check2("early", early, 10, 105, 999u);
  check1("returns", returns, 9, 400u);
  check1("repeated", repeated, 40, 25279680u);
  check1("shapes", shapes, 4, 4050482u);
  check1("shapes", shapes, 5, 4060572u);
  check1("scratchShared", scratchShared, 1000, 252252u);
  check1("sharedReads", sharedReads, 300, 69148u);
  check1("generic", generic, 4, 14u);
  check1("lambda", lambda, 5, 6u);
  if (!fails) printf("ok   heap_arena: every export, 3 calls each, clv_heap_used == 0 and no arena open after each\n");
  return fails ? 1 : 0;
}
