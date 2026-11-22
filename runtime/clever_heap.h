/* Clever heap runtime (SPEC-v3 §2.4, §2.5): the primitives `Inst.halloc`, `Inst.hfree`
 * and `Inst.hrealloc`. Everything else about heap values (reference counts, copy-on-write,
 * growth, drops) is ordinary code that Lower generates, so this file is all a backend needs.
 *
 * The C backend prints this file into every translation unit that allocates, after
 * `#define CLV_HEAP_LIMIT <bytes>` (the program's `@limits(heap = ..)`, default 64 MiB).
 *
 * Accounting. `clv_heap_used` is the abstract `heapUsed` of SPEC-v3 §2.4: a block of `s`
 * bytes costs `alignUp(s, 16) + 16`, whatever the real allocator spends. An allocation that
 * would take it above CLV_HEAP_LIMIT is the trap `out of memory` (`__builtin_trap()`), at
 * exactly the allocation where the interpreter traps. A real allocation failure below the
 * limit is a runtime abort (an undersized host), never a trap.
 *
 * Native: blocks of up to 512 bytes (with align <= 16) come from size-class slabs (below);
 * larger blocks, over-aligned blocks (align > 16), and every block of a unit whose tasks
 * run on several threads, from calloc/malloc/realloc/free with a 16-byte prefix right
 * before the returned pointer (size + offset/alignment metadata for accounting, alignment
 * preservation on realloc, and freeing). wasm32 (freestanding): size-class free lists
 * (powers of two from 32 bytes) over a region that starts at the end of linear memory at
 * the first allocation and grows with `memory.grow`, so buffers a host placed above
 * `__heap_base` before calling in are never reused. Blocks are at least 16-byte aligned
 * (and aligned to `align` when `align > 16`); `clv_halloc`'s are zero-filled.
 *
 * `clv_hrealloc(p, size)` is `Inst.hrealloc` (SPEC-v3 §2.4, "Uninitialized capacity"): a
 * block of `size` bytes holding the first min(size, old size) bytes of `p`, the other bytes
 * unspecified (never cleared), and `p` released; `p = 0` gives a fresh block whose bytes are
 * all unspecified (malloc). The limit check is `halloc`'s with the old block still counted,
 * so it traps exactly where `halloc(size)` then `hfree(p)` would; then the counter moves by
 * cost(size) - cost(old). Native: `realloc` for a standard malloc'd block (or, for growth
 * to 1 MiB or more once a block that large was freed, malloc + copy + free: see
 * clv_hrealloc); over-aligned blocks preserve their alignment; a slab block stays where it
 * is while the size keeps its class, else moves (copy) to the right one. wasm32: a block
 * stays where it is while it fits its power of two.
 *
 * Poison. With `-DCLEVER_HEAP_POISON` every unspecified byte is 0xA5 instead (fresh,
 * reused and grown regions of `hrealloc`, and the slack of a zero-filled slab block past
 * its requested size, which a growth within the class hands out): tests/run.sh runs the
 * heap and std programs so against the interpreter (whose unspecified bytes are zero), so
 * any reader of memory that nothing wrote shows up as a difference.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_POISON(p, n) do { size_t clv_pn_ = (size_t)(n); if (clv_pn_ != 0) __builtin_memset((p), 0xA5, clv_pn_); } while (0)
#else
#define CLV_POISON(p, n) ((void)0)
#endif
/* the bytes of a zero-filled slab block past its requested size: unspecified (a later
 * `hrealloc` within the class hands them out), so poisoned too */
#define CLV_POISON_SLACK(b, size, cls) CLV_POISON((b) + (size), (cls) - (size))

static uint64_t clv_heap_used;

static inline __attribute__((unused)) uint8_t *clv_ptr_ld(const uint8_t *p) {
  uint8_t *v;
  __builtin_memcpy(&v, p, sizeof v);
  return v;
}
static inline __attribute__((unused)) void clv_ptr_st(uint8_t *p, uint8_t *v) {
  __builtin_memcpy(p, &v, sizeof v);
}
static inline __attribute__((unused)) uint32_t clv_u32_ld(const uint8_t *p) {
  uint32_t v;
  __builtin_memcpy(&v, p, sizeof v);
  return v;
}
static inline __attribute__((unused)) void clv_u32_st(uint8_t *p, uint32_t v) {
  __builtin_memcpy(p, &v, sizeof v);
}

static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}

/* Compute cost(s) without uint64_t wraparound; returns 0 if cost overflows or exceeds CLV_HEAP_LIMIT. */
static inline __attribute__((unused)) int clv_heap_cost_checked(uint64_t s, uint64_t *out) {
  if (s > UINT64_MAX - 31u) return 0;
  uint64_t c = ((s + 15u) & ~(uint64_t)15u) + 16u;
  if (c > (uint64_t)CLV_HEAP_LIMIT) return 0;
  *out = c;
  return 1;
}

static inline __attribute__((unused)) uint32_t clv_norm_align(uint32_t align) {
  if (align <= 16u) return 16u;
  if (align > (1u << 30)) return 0;
  uint32_t a = 16u;
  while (a < align) a <<= 1;
  return a;
}

#if defined(__wasm32__)

static uintptr_t clv_heap_top, clv_heap_end;
static uint8_t *clv_heap_free[32];

static __attribute__((noinline)) void clv_heap_abort(void) { __builtin_trap(); }

/* A block of `size` bytes aligned to `align` (not counted here): zero-filled when `zero`. */
static uint8_t *clv_wblock(uint64_t size, uint32_t align, int zero) {
  uint32_t a = clv_norm_align(align);
  if (!a) clv_heap_abort();
  uint64_t extra = a > 16u ? (uint64_t)(a - 1u) : 0u;
  if (size > UINT64_MAX - 16u - extra) clv_heap_abort();
  uint64_t total = size + 16u + extra;
  unsigned k = 5;
  while (k < 32 && ((uint64_t)1 << k) < total) k++;
  if (k >= 32) clv_heap_abort();
  uint8_t *blk = clv_heap_free[k];
  if (blk) {
    clv_heap_free[k] = clv_ptr_ld(blk + 16);
    if (zero) __builtin_memset(blk, 0, (size_t)1 << k);
    else CLV_POISON(blk + 16, ((size_t)1 << k) - 16u);
  } else {
    if (clv_heap_top == 0) {
      clv_heap_top = clv_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    uintptr_t need = (uintptr_t)1 << k;
    if (clv_heap_end - clv_heap_top < need) {
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      if (__builtin_wasm_memory_grow(0, pages) == (uintptr_t)-1) clv_heap_abort();
      clv_heap_end += pages * 65536u;
    }
    /* fresh memory: zero */
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
    if (!zero) CLV_POISON(blk + 16, need - 16u);
  }
  uintptr_t base = (uintptr_t)blk + 16u;
  uintptr_t aligned = a > 16u ? ((base + (uintptr_t)(a - 1u)) & ~(uintptr_t)(a - 1u)) : base;
  uint8_t *p = (uint8_t *)aligned;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)blk);
  /* 16-byte prefix right before p: {size class k (4B), offset from blk (4B), requested size (8B)} */
  clv_u32_st(p - 16, k);
  clv_u32_st(p - 12, off);
  __builtin_memcpy(p - 8, &size, 8);
  return p;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost) || cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used)
    __builtin_trap();
  clv_heap_used += cost;
  return clv_wblock(size, align, 1);
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
  unsigned k = clv_u32_ld(p - 16);
  uint32_t off = clv_u32_ld(p - 12);
  uint64_t size;
  __builtin_memcpy(&size, p - 8, 8);
  uint8_t *blk = p - off;
  clv_heap_used -= clv_heap_cost(size);
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
}

static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost) || cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used)
    __builtin_trap();
  if (!p) {
    clv_heap_used += cost;
    return clv_wblock(size, 16u, 0);
  }
  unsigned k = clv_u32_ld(p - 16);
  uint32_t off = clv_u32_ld(p - 12);
  uint64_t old;
  __builtin_memcpy(&old, p - 8, 8);
  uint8_t *blk = p - off;
  clv_heap_used = clv_heap_used + cost - clv_heap_cost(old);
  uint64_t cap = ((uint64_t)1 << k) - (uint64_t)off;
  if (size <= cap) {
    __builtin_memcpy(p - 8, &size, 8);
    if (size > old) CLV_POISON(p + old, size - old);
    return p;
  }
  uint32_t preserve_align = off > 16u ? off : 16u;
  uint8_t *n = clv_wblock(size, preserve_align, 0);
  if (old && size) __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
  return n;
}

#else

#include <stdlib.h>

/* A module whose suspend tasks run on several threads (SPEC-v3 §10.9 C5; the C backend
 * defines CLV_HEAP_TASKS for it, CLEVER_SIM turns it off) counts with atomic operations:
 * the check and the addition are one compare-and-swap, so the limit holds; which
 * allocation of which task crosses it then depends on the schedule (§10.2). */
#if defined(CLV_HEAP_TASKS) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
#define CLV_HEAP_ATOMIC 1
#endif

/* Slabs (SPEC-v3 §2.4, "Allocators"). A block of 1 to 512 bytes (with align <= 16) is in
 * class c = (size - 1) / 16 and takes exactly 16 (c + 1) bytes: no prefix, since the class
 * gives the accounting at free (cost(size) = 16 (c + 1) + 16 for every size of the class).
 * A class activates its slab lazily after CLV_SLAB_WARM allocations (earlier small blocks
 * use calloc/malloc and grow in place with realloc), so short-lived programs and growing
 * buffers that pass through small sizes once never pay mmap/mprotect/page-fault startup
 * overhead. Once any class warms up, the unit reserves (PROT_NONE, no backing store) one
 * 64 KiB-aligned span of 2^k >= CLV_HEAP_LIMIT bytes per class, so a block's class is its
 * offset in the reservation shifted right by k; a class never needs more than its span,
 * since live blocks cost more (cost >= slot + 16) than the 64-byte chunk header + slack
 * (< 1% at c=31 vs 3.03% cost overhead) and filled/empty chunks are reused first. Each warm
 * class mprotects its span 1 MiB at a time and carves 64 KiB chunks (`clv_chunk_t` at the
 * chunk base). Within a chunk, freed blocks stay on the chunk's own free list, and
 * completely empty chunks are reset to bump-allocate sequentially in L1-friendly order across
 * reuse cycles (avoiding global LIFO cache-line scatter). A chunk's `clean_off` tracks how
 * far pages have been dirtied, so fresh kernel-zeroed tails avoid memset. */
#if defined(__SANITIZE_ADDRESS__)
#define CLV_HEAP_NO_SLABS 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(memory_sanitizer)
#define CLV_HEAP_NO_SLABS 1
#endif
#endif
#if !defined(CLV_HEAP_ATOMIC) && !defined(CLV_HEAP_NO_SLABS) && defined(__has_include)
#if __has_include(<sys/mman.h>)
#include <sys/mman.h>
#if defined(MAP_ANON) || defined(MAP_ANONYMOUS)
#define CLV_HEAP_SLABS 1
#endif
#endif
#endif

#ifdef CLV_HEAP_SLABS
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif
#ifndef MAP_NORESERVE
#define MAP_NORESERVE 0
#endif
#define CLV_SLAB_CLASSES 32u
#define CLV_SLAB_STEP ((uint64_t)1 << 20)
#define CLV_SLAB_WARM 32u
#define CLV_CHUNK_SIZE ((uint64_t)1 << 16)
#define CLV_CHUNK_HDR 64u

typedef struct clv_chunk {
  uint8_t *free_list;
  struct clv_chunk *prev;
  struct clv_chunk *next;
  uint32_t used;
  uint32_t bump_off;
  uint32_t clean_off;
  uint8_t in_partial;
} clv_chunk_t;

static uint8_t *clv_slab_base;   /* the reservation: CLV_SLAB_CLASSES spans of 2^shift */
static uint64_t clv_slab_size;   /* its size; 0 until reserved (or when unavailable) */
static unsigned clv_slab_shift;
static int clv_slab_tried;
static uint8_t *clv_slab_top[CLV_SLAB_CLASSES], *clv_slab_lim[CLV_SLAB_CLASSES];
static clv_chunk_t *clv_slab_cur[CLV_SLAB_CLASSES];
static clv_chunk_t *clv_slab_partial[CLV_SLAB_CLASSES];
static clv_chunk_t *clv_slab_empty[CLV_SLAB_CLASSES];
static uint8_t clv_slab_warm[CLV_SLAB_CLASSES];

/* Allocate one slot of size `slot` (bytes) for request `size` inside chunk `ch`, zero-filling
 * when `zero` (skipping the tail above `clean_off`, which is still kernel-zeroed). Returns 0
 * if `ch` has no free slots left. */
static inline __attribute__((unused)) uint8_t *clv_chunk_take(
    clv_chunk_t *ch, uint64_t size, size_t slot, int zero) {
  (void)size;
  uint8_t *b = ch->free_list;
  if (b) {
    ch->free_list = clv_ptr_ld(b);
    ch->used++;
    if (zero) {
      __builtin_memset(b, 0, slot);
      CLV_POISON_SLACK(b, size, slot);
    } else CLV_POISON(b, slot);
    return b;
  }
  uint32_t off = ch->bump_off;
  if (off <= (uint32_t)(CLV_CHUNK_SIZE - slot)) {
    ch->bump_off = off + (uint32_t)slot;
    ch->used++;
    b = (uint8_t *)ch + off;
    if (off < ch->clean_off) {
      if (zero) {
        __builtin_memset(b, 0, slot);
        CLV_POISON_SLACK(b, size, slot);
      } else CLV_POISON(b, slot);
    } else {
      ch->clean_off = off + (uint32_t)slot;
      if (!zero) CLV_POISON(b, slot);
      else CLV_POISON_SLACK(b, size, slot);
    }
    return b;
  }
  return 0;
}

/* Slow path for class `c`: reuse a partial chunk, else a reset empty chunk, else carve a new
 * chunk (mapping/mprotecting lazily once CLV_SLAB_WARM is reached); 0 means calloc/malloc. */
static __attribute__((noinline, unused)) uint8_t *clv_slab_refill(
    unsigned c, uint64_t size, int zero) {
  (void)size;
  size_t slot = (size_t)(c + 1u) * 16u;
  clv_slab_cur[c] = 0;
  clv_chunk_t *ch = clv_slab_partial[c];
  if (ch) {
    clv_slab_partial[c] = ch->next;
    if (ch->next) ch->next->prev = 0;
    ch->prev = ch->next = 0;
    ch->in_partial = 0;
    clv_slab_cur[c] = ch;
    return clv_chunk_take(ch, size, slot, zero);
  }
  ch = clv_slab_empty[c];
  if (ch) {
    clv_slab_empty[c] = ch->next;
    ch->next = 0;
    clv_slab_cur[c] = ch;
    return clv_chunk_take(ch, size, slot, zero);
  }
  if (clv_slab_warm[c] < CLV_SLAB_WARM) {
    clv_slab_warm[c]++;
    return 0;
  }
  if (!clv_slab_tried) {
    clv_slab_tried = 1;
    unsigned sh = 20;
    while (sh <= 39 && ((uint64_t)1 << sh) < (uint64_t)CLV_HEAP_LIMIT) sh++;
    if (sh <= 39 && sizeof(size_t) >= 8) {
      void *m = mmap(0, ((size_t)CLV_SLAB_CLASSES << sh) + (size_t)CLV_CHUNK_SIZE, PROT_NONE,
                     MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
      if (m != MAP_FAILED) {
        uintptr_t aligned = ((uintptr_t)m + (uintptr_t)(CLV_CHUNK_SIZE - 1u)) &
                            ~(uintptr_t)(CLV_CHUNK_SIZE - 1u);
        clv_slab_base = (uint8_t *)aligned;
        clv_slab_shift = sh;
        clv_slab_size = (uint64_t)CLV_SLAB_CLASSES << sh;
        for (unsigned k = 0; k < CLV_SLAB_CLASSES; k++)
          clv_slab_top[k] = clv_slab_lim[k] = clv_slab_base + ((uint64_t)k << sh);
      }
    }
  }
  if (clv_slab_size == 0) return 0;
  uint8_t *end = clv_slab_base + ((uint64_t)(c + 1u) << clv_slab_shift);
  if ((uint64_t)((uintptr_t)clv_slab_lim[c] - (uintptr_t)clv_slab_top[c]) < CLV_CHUNK_SIZE) {
    uint64_t step = (uint64_t)((uintptr_t)end - (uintptr_t)clv_slab_lim[c]);
    if (step > CLV_SLAB_STEP) step = CLV_SLAB_STEP;
    if ((uint64_t)((uintptr_t)(clv_slab_lim[c] + step) - (uintptr_t)clv_slab_top[c]) < CLV_CHUNK_SIZE)
      return 0;
    if (mprotect(clv_slab_lim[c], (size_t)step, PROT_READ | PROT_WRITE) != 0) return 0;
    clv_slab_lim[c] += step;
  }
  ch = (clv_chunk_t *)clv_slab_top[c];
  clv_slab_top[c] += CLV_CHUNK_SIZE;
  ch->free_list = 0;
  ch->prev = ch->next = 0;
  ch->in_partial = 0;
  ch->used = 1u;
  ch->bump_off = CLV_CHUNK_HDR + (uint32_t)slot;
  ch->clean_off = CLV_CHUNK_HDR + (uint32_t)slot;
  clv_slab_cur[c] = ch;
  uint8_t *b = (uint8_t *)ch + CLV_CHUNK_HDR;
  if (!zero) CLV_POISON(b, slot);
  else CLV_POISON_SLACK(b, size, slot);
  return b;
}

/* Return slab block `p` to its owning chunk in class `c`, moving completely empty chunks to
 * `empty[c]` (reset for sequential bump reuse) and partially freed full chunks to `partial[c]`. */
static inline __attribute__((unused)) void clv_slab_free_block(unsigned c, uint8_t *p) {
  clv_chunk_t *ch = (clv_chunk_t *)((uintptr_t)p & ~(uintptr_t)(CLV_CHUNK_SIZE - 1u));
  if (--ch->used == 0u) {
    ch->free_list = 0;
    ch->bump_off = CLV_CHUNK_HDR;
    if (ch != clv_slab_cur[c]) {
      if (ch->in_partial) {
        if (ch->prev) ch->prev->next = ch->next;
        else clv_slab_partial[c] = ch->next;
        if (ch->next) ch->next->prev = ch->prev;
        ch->prev = ch->next = 0;
        ch->in_partial = 0;
      }
      ch->next = clv_slab_empty[c];
      clv_slab_empty[c] = ch;
    }
    return;
  }
  clv_ptr_st(p, ch->free_list);
  ch->free_list = p;
  if (ch != clv_slab_cur[c] && !ch->in_partial) {
    clv_chunk_t *head = clv_slab_partial[c];
    ch->prev = 0;
    ch->next = head;
    if (head) head->prev = ch;
    clv_slab_partial[c] = ch;
    ch->in_partial = 1u;
  }
}
#endif

/* Count a block costing `cost` bytes in place of one that cost `refund` (0: none): the trap
 * `out of memory` when the counter plus cost exceeds the limit (the old block still
 * counted), else counter += cost - refund. The caller checked cost <= CLV_HEAP_LIMIT. */
static inline __attribute__((unused)) void clv_heap_charge_cost(uint64_t cost, uint64_t refund) {
#ifdef CLV_HEAP_ATOMIC
  uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
  do {
    if (cost > (uint64_t)CLV_HEAP_LIMIT - old) __builtin_trap();
  } while (!__atomic_compare_exchange_n(&clv_heap_used, &old,
                                        old + cost - refund, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED));
#else
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) __builtin_trap();
  clv_heap_used = clv_heap_used + cost - refund;
#endif
}

static inline __attribute__((unused)) uint64_t clv_heap_pack_meta(uint32_t align, uint32_t off) {
  return ((uint64_t)align << 32) | (uint64_t)off;
}

/* A block of `size` bytes aligned to `align` (counted by the caller): zero-filled when
 * `zero`, else unspecified. */
static inline __attribute__((unused)) uint8_t *clv_hblock(uint64_t size, uint32_t align, int zero) {
  uint32_t a = clv_norm_align(align);
  if (!a) abort();
#ifdef CLV_HEAP_SLABS
  if (a <= 16u && size - 1u < 16u * CLV_SLAB_CLASSES) {
    unsigned c = (unsigned)((size - 1u) >> 4);
    size_t slot = (size_t)(c + 1u) * 16u;
    clv_chunk_t *ch = clv_slab_cur[c];
    if (ch) {
      uint8_t *b = clv_chunk_take(ch, size, slot, zero);
      if (b) return b;
    }
    uint8_t *b = clv_slab_refill(c, size, zero);
    if (b) return b;
  }
#endif
  if (a <= 16u) {
    if (size > (uint64_t)SIZE_MAX - 16u) abort();
    uint8_t *raw = (uint8_t *)(zero ? calloc(1, (size_t)size + 16u) : malloc((size_t)size + 16u));
    if (!raw) abort();
    uint64_t meta = clv_heap_pack_meta(16u, 16u);
    __builtin_memcpy(raw, &size, 8);
    __builtin_memcpy(raw + 8, &meta, 8);
    if (!zero) CLV_POISON(raw + 16, size);
    return raw + 16;
  }
  uint64_t pad = (uint64_t)(a - 1u);
  if (size > (uint64_t)SIZE_MAX - 16u - pad) abort();
  size_t total = (size_t)(size + 16u + pad);
  uint8_t *raw = (uint8_t *)(zero ? calloc(1, total) : malloc(total));
  if (!raw) abort();
  uintptr_t base = (uintptr_t)raw + 16u;
  uintptr_t aligned = (base + (uintptr_t)pad) & ~(uintptr_t)pad;
  uint8_t *p = (uint8_t *)aligned;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)raw);
  uint64_t meta = clv_heap_pack_meta(a, off);
  __builtin_memcpy(p - 16, &size, 8);
  __builtin_memcpy(p - 8, &meta, 8);
  if (!zero) CLV_POISON(p, size);
  return p;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) __builtin_trap();
  clv_heap_charge_cost(cost, 0);
  return clv_hblock(size, align, 1);
}

/* The largest malloc'd block freed so far, once it is CLV_BIG_COPY bytes or more: growth up
 * to that size copies instead of calling realloc (clv_hrealloc). */
#define CLV_BIG_COPY (UINT64_C(1) << 20)
static uint64_t clv_big_freed;

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
#ifdef CLV_HEAP_SLABS
  uint64_t off_slab = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off_slab < clv_slab_size) {
    unsigned c = (unsigned)(off_slab >> clv_slab_shift);
    clv_heap_used -= (uint64_t)(c + 1) * 16u + 16u;
    clv_slab_free_block(c, p);
    return;
  }
#endif
  uint64_t size, meta;
  __builtin_memcpy(&size, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
#ifdef CLV_HEAP_ATOMIC
  __atomic_fetch_sub(&clv_heap_used, clv_heap_cost(size), __ATOMIC_RELAXED);
#else
  clv_heap_used -= clv_heap_cost(size);
#endif
  free(p - off);
  if (size >= CLV_BIG_COPY && size > __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED))
    __atomic_store_n(&clv_big_freed, size, __ATOMIC_RELAXED);
}

/* `Inst.hrealloc` (the comment at the top). */
static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) __builtin_trap();
  if (!p) {
    clv_heap_charge_cost(cost, 0);
    return clv_hblock(size, 16u, 0);
  }
#ifdef CLV_HEAP_SLABS
  uint64_t off_slab = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off_slab < clv_slab_size) {
    unsigned c = (unsigned)(off_slab >> clv_slab_shift);
    uint64_t have = (uint64_t)(c + 1) * 16u;
    clv_heap_charge_cost(cost, have + 16u);
    /* the same class: the block has the room already (all sizes of a class cost the same) */
    if (size - 1u < 16u * CLV_SLAB_CLASSES && (unsigned)((size - 1u) >> 4) == c) return p;
    uint8_t *n = clv_hblock(size, 16u, 0);
    if (have && size) __builtin_memcpy(n, p, (size_t)(have < size ? have : size));
    clv_slab_free_block(c, p);
    return n;
  }
#endif
  uint64_t old, meta;
  __builtin_memcpy(&old, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
  uint32_t align = (uint32_t)(meta >> 32);
  clv_heap_charge_cost(cost, clv_heap_cost(old));
  if (align > 16u || off != 16u) {
    uint8_t *n = clv_hblock(size, align > 16u ? align : 16u, 0);
    if (old && size) __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
    free(p - off);
    if (size > old) CLV_POISON(n + old, size - old);
    return n;
  }
  if (size > (uint64_t)SIZE_MAX - 16u) abort();
  /* Large growth. realloc extends a block in place where it can (no copy), but on macOS
   * the extension is fresh pages, each a zero-fill fault; malloc hands out a freed block of
   * the size whose pages are still mapped. So: realloc until this process has freed a block
   * at least this large, then malloc and copy (docs/perf/HASHMAP.md, "Buf growth"). */
  uint8_t *raw;
  if (size > old && size >= CLV_BIG_COPY &&
      size <= __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED)) {
    raw = (uint8_t *)malloc((size_t)size + 16u);
    if (raw) {
      __builtin_memcpy(raw, p - 16, (size_t)old + 16u);
      free(p - 16);
    }
  } else raw = (uint8_t *)realloc(p - 16, (size_t)size + 16u);
  if (!raw) abort();
  uint64_t new_meta = clv_heap_pack_meta(16u, 16u);
  __builtin_memcpy(raw, &size, 8);
  __builtin_memcpy(raw + 8, &new_meta, 8);
  if (size > old) CLV_POISON(raw + 16 + old, size - old);
  return raw + 16;
}
#endif
