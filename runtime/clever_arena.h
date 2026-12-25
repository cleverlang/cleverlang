/* Clever arenas (SPEC-v3 §2.6): `Inst.arenaEnter` and `Inst.arenaExit`, and the arena half
 * of `halloc` / `hfree` / `hrealloc`.
 *
 * The C backend prints this file right before the heap runtime (runtime/clever_heap.h or
 * runtime/clever_heap_host.h), after `#define CLV_HEAP_ARENAS 1`, into a unit whose program
 * has an `arena { .. }`. The heap runtime defines the three hooks declared below and, under
 * CLV_HEAP_ARENAS, sends every allocation made while an arena is open here, and every
 * `hfree` / `hrealloc` of an arena block (recognised by the tag in its prefix) too.
 *
 * An arena is a bump region: a list of chunks from the heap runtime's raw allocator (not
 * counted), the first of which also holds the arena's record. A block is a 16-byte prefix
 * {requested size, CLV_ARENA_TAG | depth} and its bytes, rounded up to 16, so every arena
 * block is 16-aligned: the alignment of every `halloc` Lower emits (an `align` above 16 is
 * not served here). The prefix's
 * second word sits where every other block of every heap runtime keeps a word whose high
 * half is never the tag's (native: alignment << 32 | offset, alignment <= 2^30; wasm32: the
 * size, below 2^32; host list: the same metadata word), so `clv_arena_owns` tells them
 * apart; the native slab blocks, which have no prefix, are recognised by their address
 * first (clever_heap.h checks them before asking this file).
 *
 * Accounting is the one of SPEC-v3 §2.4/§2.6, identical to the interpreter's: the heap
 * runtime counts and checks the limit for an arena block exactly as for any other (so `out
 * of memory` happens at the same allocation), the arena adds the cost to its own sum,
 * `hfree` of an arena block does nothing, `hrealloc` of one makes a new block of the same
 * arena (in place when it is the arena's last block and the chunk has room) while the old
 * one stays counted, and `arenaExit` takes the whole sum off `clv_heap_used` at once and
 * returns the chunks: O(1) for an arena that fit in one chunk (that chunk is kept for the
 * next arena). A block of another heap (an outer value moved into the arena) is freed and
 * resized as usual, never adopted.
 *
 * Arenas nest (a recursion can open one per call), linked through their records; their
 * stack is per thread natively. `clv_arena_reset` (called by `clv_reset`, `--trap=return`)
 * drops every open arena after a trap skipped their exits.
 */
#ifndef CLV_ARENA_H
#define CLV_ARENA_H

#if defined(__wasm32__)
#define CLV_ARENA_TLS
#else
#define CLV_ARENA_TLS _Thread_local
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_ARENA_POISON(p, n) do { size_t clv_apn_ = (size_t)(n); if (clv_apn_ != 0) __builtin_memset((p), 0xA5, clv_apn_); } while (0)
#else
#define CLV_ARENA_POISON(p, n) ((void)0)
#endif

/* hooks, defined by the heap runtime: `n` bytes (16-aligned, not counted; a failure is a
 * runtime abort) and their release; `clv_heap_used -= c` */
static uint8_t *clv_arena_chunk_new(uint64_t n);
static void clv_arena_chunk_del(uint8_t *c);
static void clv_heap_uncharge(uint64_t c);

#define CLV_ARENA_TAG UINT64_C(0xC1A4E4A000000000)
#define CLV_ARENA_TAG_MASK UINT64_C(0xFFFFFFFF00000000)
/* the first chunk of an arena; larger chunks double up to CLV_ARENA_CHUNK_MAX */
#define CLV_ARENA_CHUNK (UINT64_C(64) << 10)
#define CLV_ARENA_CHUNK_MAX (UINT64_C(4) << 20)

typedef struct clv_arena_s {
  struct clv_arena_s *parent;  /* the arena open around this one */
  uint8_t *chunk;              /* the current chunk: {previous chunk, size} then blocks */
  uint8_t *top, *lim;          /* the bump cursor and the end of the current chunk */
  uint8_t *last;               /* the last block handed out (grows in place) */
  uint64_t charged;            /* the cost of every block of the arena, live or dead */
  uint32_t depth;              /* 1 for the outermost open arena */
} clv_arena_t;

#define CLV_ARENA_REC ((sizeof(clv_arena_t) + 15u) & ~(size_t)15u)

static CLV_ARENA_TLS clv_arena_t *clv_arena_cur;
/* one released first chunk (of CLV_ARENA_CHUNK bytes), kept for the next arena */
static CLV_ARENA_TLS uint8_t *clv_arena_spare;

#define CLV_ARENA_OPEN (clv_arena_cur != 0)

static __attribute__((noinline, cold, noreturn, unused)) void clv_arena_fatal(void) {
  /* an `arenaExit` of an arena that is not the innermost, or an arena block whose arena is
   * closed: a compiler bug (the interpreter reports it as an error) */
  __builtin_trap();
}

static inline __attribute__((unused)) uint64_t clv_arena_ld(const uint8_t *p) {
  uint64_t v;
  __builtin_memcpy(&v, p, 8);
  return v;
}
static inline __attribute__((unused)) void clv_arena_st(uint8_t *p, uint64_t v) {
  __builtin_memcpy(p, &v, 8);
}

/* Is `p` (a block start, not a native slab block) a block of an arena? */
static inline __attribute__((unused)) int clv_arena_owns(const uint8_t *p) {
  return (clv_arena_ld(p - 8) & CLV_ARENA_TAG_MASK) == CLV_ARENA_TAG;
}

static __attribute__((unused)) uint32_t clv_arena_enter(void) {
  uint8_t *c = clv_arena_spare;
  uint64_t n = CLV_ARENA_CHUNK;
  if (c) clv_arena_spare = 0;
  else c = clv_arena_chunk_new(n);
  clv_arena_st(c, 0);
  clv_arena_st(c + 8, n);
  clv_arena_t *a = (clv_arena_t *)(void *)(c + 16);
  a->parent = clv_arena_cur;
  a->chunk = c;
  a->top = c + 16 + CLV_ARENA_REC;
  a->lim = c + n;
  a->last = 0;
  a->charged = 0;
  a->depth = clv_arena_cur ? clv_arena_cur->depth + 1u : 1u;
  clv_arena_cur = a;
  return a->depth;
}

/* A new chunk for `a` with room for `need` bytes (a block and its prefix). */
static __attribute__((noinline)) void clv_arena_grow(clv_arena_t *a, uint64_t need) {
  uint64_t n = clv_arena_ld(a->chunk + 8) * 2u;
  if (n > CLV_ARENA_CHUNK_MAX) n = CLV_ARENA_CHUNK_MAX;
  if (n < need + 16u) n = (need + 16u + 4095u) & ~UINT64_C(4095);
  uint8_t *c = clv_arena_chunk_new(n);
  clv_arena_st(c, (uint64_t)(uintptr_t)a->chunk);
  clv_arena_st(c + 8, n);
  a->chunk = c;
  a->top = c + 16;
  a->lim = c + n;
}

/* A block of `size` bytes of arena `a`, costing `cost` (counted by the caller): zero-filled
 * when `zero`, else unspecified. */
static uint8_t *clv_arena_alloc_in(clv_arena_t *a, uint64_t size, uint64_t cost, int zero) {
  uint64_t need = ((size + 15u) & ~UINT64_C(15)) + 16u;
  if ((uint64_t)(a->lim - a->top) < need) clv_arena_grow(a, need);
  uint8_t *p = a->top + 16;
  a->top += need;
  clv_arena_st(p - 16, size);
  clv_arena_st(p - 8, CLV_ARENA_TAG | (uint64_t)a->depth);
  if (zero) __builtin_memset(p, 0, (size_t)size);
  else CLV_ARENA_POISON(p, size);
  a->last = p;
  a->charged += cost;
  return p;
}

/* `halloc` / `hrealloc` of nothing while an arena is open: a block of the innermost one. */
static __attribute__((unused)) uint8_t *clv_arena_alloc(uint64_t size, uint64_t cost, int zero) {
  return clv_arena_alloc_in(clv_arena_cur, size, cost, zero);
}

/* `hrealloc` of the arena block `p` (the new size costing `cost`, counted by the caller with
 * nothing refunded): a block of the same arena holding the first min(size, old) bytes. */
static __attribute__((unused)) uint8_t *clv_arena_realloc(uint8_t *p, uint64_t size, uint64_t cost) {
  uint64_t old = clv_arena_ld(p - 16);
  uint32_t d = (uint32_t)clv_arena_ld(p - 8);
  clv_arena_t *a = clv_arena_cur;
  while (a && a->depth != d) a = a->parent;
  if (!a) clv_arena_fatal();
  if (p == a->last) {
    uint64_t room = ((size + 15u) & ~UINT64_C(15));
    if ((uint64_t)(a->lim - p) >= room) {
      a->top = p + room;
      clv_arena_st(p - 16, size);
      if (size > old) CLV_ARENA_POISON(p + old, size - old);
      a->charged += cost;
      return p;
    }
  }
  uint8_t *n = clv_arena_alloc_in(a, size, cost, 0);
  uint64_t keep = old < size ? old : size;
  if (keep) __builtin_memcpy(n, p, (size_t)keep);
  return n;
}

/* Release the chunks of `a`, newest first; the first (which holds `a`) may become the spare. */
static void clv_arena_release(clv_arena_t *a, int keep_spare) {
  uint8_t *c = a->chunk;
  while (c) {
    uint8_t *prev = (uint8_t *)(uintptr_t)clv_arena_ld(c);
    if (!prev && keep_spare && !clv_arena_spare && clv_arena_ld(c + 8) == CLV_ARENA_CHUNK)
      clv_arena_spare = c;
    else
      clv_arena_chunk_del(c);
    c = prev;
  }
}

static __attribute__((unused)) void clv_arena_exit(uint32_t d) {
  clv_arena_t *a = clv_arena_cur;
  if (!a || a->depth != d) clv_arena_fatal();
  clv_arena_cur = a->parent;
  clv_heap_uncharge(a->charged);
  clv_arena_release(a, 1);
}

/* `clv_reset` (`--trap=return`): drop the arenas a trap left open (the heap runtime's reset
 * then sets the counter back to 0). */
static __attribute__((unused)) void clv_arena_reset(void) {
  while (clv_arena_cur) {
    clv_arena_t *a = clv_arena_cur;
    clv_arena_cur = a->parent;
    clv_arena_release(a, 0);
  }
  if (clv_arena_spare) {
    clv_arena_chunk_del(clv_arena_spare);
    clv_arena_spare = 0;
  }
}

#endif
