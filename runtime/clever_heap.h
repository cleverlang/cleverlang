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
 * preservation on realloc, and freeing); on Linux a block of 2 MiB or more is a mapping of its
 * own instead, advised huge pages (CLV_HEAP_BIGMAP and clv_huge_advise below). wasm32 (freestanding): size-class free lists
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
 * Arenas (SPEC-v3 §2.6). With CLV_HEAP_ARENAS, runtime/clever_arena.h is printed before this
 * file: while an arena is open `halloc` (and `hrealloc` of nothing) takes its block from the
 * innermost arena after counting it as usual, `hfree` of an arena block does nothing, and
 * `hrealloc` of one asks the arena (counted with nothing refunded). This file supplies the
 * arena's hooks: chunks from malloc (native) or the free lists (wasm32), and the uncount.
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
      uintptr_t cur = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
      if (cur != clv_heap_end) {
        clv_heap_top = clv_heap_end = cur;
      }
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      uintptr_t old = __builtin_wasm_memory_grow(0, pages);
      if (old == (uintptr_t)-1) clv_heap_abort();
      uintptr_t old_bytes = old * 65536u;
      if (old_bytes != clv_heap_end) {
        clv_heap_top = old_bytes;
        clv_heap_end = old_bytes + pages * 65536u;
      } else {
        clv_heap_end += pages * 65536u;
      }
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
#ifdef CLV_HEAP_ARENAS
  if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 1);
#endif
  return clv_wblock(size, align, 1);
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) return;
#endif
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
#ifdef CLV_HEAP_ARENAS
    if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 0);
#endif
    return clv_wblock(size, 16u, 0);
  }
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) {
    clv_heap_used += cost;
    return clv_arena_realloc(p, size, cost);
  }
#endif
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

#ifdef CLV_HEAP_ARENAS
static uint8_t *clv_arena_chunk_new(uint64_t n) { return clv_wblock(n, 16u, 0); }
static void clv_arena_chunk_del(uint8_t *c) {
  unsigned k = clv_u32_ld(c - 16);
  uint8_t *blk = c - clv_u32_ld(c - 12);
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
}
static void clv_heap_uncharge(uint64_t c) { clv_heap_used -= c; }
#endif

#else

#include <stdlib.h>

/* 1 once a trap was the heap limit's (`out of memory`): an executable's trap report says so
 * (runtime/clever_io.c). Weak: one variable however many units include this header. */
__attribute__((weak)) volatile int clv_trap_reason;
static __attribute__((noinline, cold, noreturn, unused)) void clv_heap_abort(void) {
  clv_trap_reason = 1;
  __builtin_trap();
}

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
 * span of 2^k >= CLV_HEAP_LIMIT bytes per class, so a block's class is its offset in the
 * reservation shifted right by k; a class never needs more than its span, since its live
 * blocks cost more than they take and the class reuses its freed blocks first. Each warm
 * class bumps through its span, made readable and writable 1 MiB at a time, and keeps its
 * freed blocks on a list threaded through their first word; a reused block is zeroed again
 * (by `halloc`). Early calloc/malloc blocks lie outside [clv_slab_base, clv_slab_base +
 * clv_slab_size) and coexist safely with slab blocks of the same class. Not with tasks on
 * several threads (CLV_HEAP_ATOMIC: the lists are not shared), nor under AddressSanitizer
 * or MemorySanitizer (calloc's blocks keep their redzones and checks), nor when the
 * reservation fails or would exceed 2^44 bytes (a heap limit above 512 GiB) or the host
 * has no anonymous mmap: then every block comes from calloc. The slabs never return memory
 * to the system; the accounting is unchanged. */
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

/* Per-thread small-block freelist cache for multi-core suspend tasks (CLV_HEAP_ATOMIC):
 * caches up to CLV_TCACHE_MAX freed blocks per 16-byte class (16..256 B) in TLS so hot
 * coroutine frames and actor messages avoid calloc/free and global clv_heap_used CAS.
 * Cached blocks remain charged against clv_heap_used (conservative) and are flushed on OOM. */
#if defined(CLV_HEAP_ATOMIC) && !defined(CLV_HEAP_NO_SLABS) && !defined(CLEVER_HEAP_POISON)
#define CLV_HEAP_TCACHE 1
#define CLV_TCACHE_CLASSES 16u
#define CLV_TCACHE_MAX 32u
#define CLV_HEAP_CREDIT_BATCH UINT64_C(16384)
#define CLV_HEAP_CREDIT_MAX   UINT64_C(32768)
static _Thread_local uint8_t *clv_tcache_head[CLV_TCACHE_CLASSES];
static _Thread_local uint8_t clv_tcache_cnt[CLV_TCACHE_CLASSES];
static _Thread_local uint64_t clv_heap_credit;

static __attribute__((noinline, unused)) void clv_tcache_flush(void) {
  uint64_t refund = clv_heap_credit;
  clv_heap_credit = 0;
  for (unsigned c = 0; c < CLV_TCACHE_CLASSES; c++) {
    uint8_t *p = clv_tcache_head[c];
    clv_tcache_head[c] = 0;
    clv_tcache_cnt[c] = 0;
    uint64_t sz = (uint64_t)(c + 1u) * 16u;
    uint64_t bc = clv_heap_cost(sz);
    while (p) {
      uint8_t *next = clv_ptr_ld(p);
      refund += bc;
      free(p - 16);
      p = next;
    }
  }
  if (refund) __atomic_fetch_sub(&clv_heap_used, refund, __ATOMIC_RELAXED);
}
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
static uint8_t *clv_slab_base;   /* the reservation: CLV_SLAB_CLASSES spans of 2^shift */
static uint64_t clv_slab_size;   /* its size; 0 until reserved (or when unavailable) */
static unsigned clv_slab_shift;
static int clv_slab_tried;
static uint8_t *clv_slab_top[CLV_SLAB_CLASSES], *clv_slab_lim[CLV_SLAB_CLASSES];
static uint8_t *clv_slab_free[CLV_SLAB_CLASSES];
static uint8_t clv_slab_warm[CLV_SLAB_CLASSES];

/* The bump pointer of class c reached its mapped limit: stay on calloc/malloc until class c
 * has seen CLV_SLAB_WARM allocations, then reserve on first use, map the next step, and
 * take a block; 0 means calloc/malloc instead. */
static __attribute__((noinline)) uint8_t *clv_slab_refill(unsigned c) {
  if (clv_slab_warm[c] < CLV_SLAB_WARM) {
    clv_slab_warm[c]++;
    return 0;
  }
  if (!clv_slab_tried) {
    clv_slab_tried = 1;
    unsigned sh = 20;
    while (sh <= 39 && ((uint64_t)1 << sh) < (uint64_t)CLV_HEAP_LIMIT) sh++;
    if (sh <= 39 && sizeof(size_t) >= 8) {
      void *m = mmap(0, (size_t)CLV_SLAB_CLASSES << sh, PROT_NONE,
                     MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
      if (m != MAP_FAILED) {
        clv_slab_base = (uint8_t *)m;
        clv_slab_shift = sh;
        clv_slab_size = (uint64_t)CLV_SLAB_CLASSES << sh;
        for (unsigned k = 0; k < CLV_SLAB_CLASSES; k++)
          clv_slab_top[k] = clv_slab_lim[k] = clv_slab_base + ((uint64_t)k << sh);
      }
    }
  }
  if (clv_slab_size == 0) return 0;
  uint64_t need = (uint64_t)(c + 1) * 16u;
  uint8_t *end = clv_slab_base + ((uint64_t)(c + 1) << clv_slab_shift);
  uint64_t step = (uint64_t)((uintptr_t)end - (uintptr_t)clv_slab_lim[c]);
  if (step > CLV_SLAB_STEP) step = CLV_SLAB_STEP;
  if ((uint64_t)((uintptr_t)(clv_slab_lim[c] + step) - (uintptr_t)clv_slab_top[c]) < need)
    return 0;
  if (mprotect(clv_slab_lim[c], (size_t)step, PROT_READ | PROT_WRITE) != 0) return 0;
  clv_slab_lim[c] += step;
  uint8_t *b = clv_slab_top[c];
  clv_slab_top[c] = b + need;
  return b;
}
#endif

/* Count a block costing `cost` bytes in place of one that cost `refund` (0: none): the trap
 * `out of memory` when the counter plus cost exceeds the limit (the old block still
 * counted), else counter += cost - refund. The caller checked cost <= CLV_HEAP_LIMIT. */
static inline __attribute__((unused)) void clv_heap_charge_cost(uint64_t cost, uint64_t refund) {
#ifdef CLV_HEAP_ATOMIC
#ifdef CLV_HEAP_TCACHE
  /* Fast thread-local byte-credit reserve when heap limit is >= 1 MiB: avoids hammering
   * global clv_heap_used CAS on every allocation while keeping total live memory strictly
   * bounded by CLV_HEAP_LIMIT (credit is already charged against clv_heap_used). */
  if ((uint64_t)CLV_HEAP_LIMIT >= (UINT64_C(1) << 20)) {
    if (cost <= clv_heap_credit) {
      clv_heap_credit -= cost;
      clv_heap_credit += refund;
      if (clv_heap_credit > CLV_HEAP_CREDIT_MAX) {
        uint64_t ret = clv_heap_credit - CLV_HEAP_CREDIT_BATCH;
        clv_heap_credit = CLV_HEAP_CREDIT_BATCH;
        __atomic_fetch_sub(&clv_heap_used, ret, __ATOMIC_RELAXED);
      }
      return;
    }
    if (cost <= CLV_HEAP_CREDIT_BATCH) {
      uint64_t topup = CLV_HEAP_CREDIT_BATCH;
      uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
      while (topup <= (uint64_t)CLV_HEAP_LIMIT - old) {
        if (__atomic_compare_exchange_n(&clv_heap_used, &old, old + topup, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
          clv_heap_credit += topup - cost + refund;
          return;
        }
      }
    }
  }
#endif
  int flushed = 0;
  uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
  do {
    if (cost > (uint64_t)CLV_HEAP_LIMIT - old) {
#ifdef CLV_HEAP_TCACHE
      if (!flushed) {
        flushed = 1;
        clv_tcache_flush();
        old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
        continue;
      }
#endif
      clv_heap_abort();
    }
  } while (!__atomic_compare_exchange_n(&clv_heap_used, &old,
                                        old + cost - refund, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED));
  (void)flushed;
#else
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) clv_heap_abort();
  clv_heap_used = clv_heap_used + cost - refund;
#endif
}

static inline __attribute__((unused)) uint64_t clv_heap_pack_meta(uint32_t align, uint32_t off) {
  return ((uint64_t)align << 32) | (uint64_t)off;
}

/* Huge pages (Linux; SPEC-v3 §2.4, "Allocators"). A block of CLV_HUGE_MIN (2 MiB) or more
 * from malloc/calloc/realloc gets madvise(MADV_HUGEPAGE), so where the system's transparent
 * huge pages are on for advised memory (the `madvise` mode, the default of many
 * distributions) the kernel backs its 2 MiB-aligned parts with 2 MiB pages: a large Buf
 * filled for the first time takes one page fault per 2 MiB instead of one per 4 KiB. A block
 * that starts a mapping of its own (`raw - 16` on a page boundary: the C library mapped it,
 * as it does large blocks) is advised whole, so the mapping stays one piece and `realloc`
 * can still move it with `mremap` (advising only part of it would split it, and the move
 * would become a copy); a block inside the C library's heap only on the 2 MiB-aligned part
 * of it, so no other block's memory is. A growing block is advised again where it lands. A
 * hint: the bytes, the accounting and the trap points are unchanged, and a failure is
 * ignored. `-DCLV_NO_HUGEPAGE` turns it off. (Under `-std=c11` the C library declares neither
 * `madvise` nor `MADV_HUGEPAGE`: the declaration and the Linux value, 14 on every
 * architecture but PA-RISC, are given here.) */
#define CLV_HUGE_MIN (UINT64_C(1) << 21)
#if !defined(CLV_NO_HUGEPAGE) && defined(__linux__) && !defined(__hppa__)
#define CLV_HEAP_HUGE 1
#ifndef MADV_HUGEPAGE
#define MADV_HUGEPAGE 14
#endif
extern int madvise(void *, size_t, int);
#endif
/* Large blocks mapped (Linux; SPEC-v3 §2.4, "Allocators"). A block of CLV_HUGE_MIN bytes or
 * more (align <= 16) is an anonymous mapping of its own instead of a malloc block: the block
 * starts CLV_BIGMAP_OFF bytes into it, so the elements of a `Buf` in it (after the value's
 * 32-byte header) start on a 64 KiB boundary, a page boundary whatever the page size. Its
 * prefix holds align 16 and that offset (no other block has both); it is advised huge pages
 * whole, grows and shrinks with mremap (no copy while the kernel can move or extend the
 * mapping; a copy when it cannot, as when part of it was replaced by a file's pages:
 * `Fs.mapInto`, runtime/clever_io.c), and is unmapped when freed. A block that grows past
 * CLV_HUGE_MIN moves into a mapping once (a copy). Not under the sanitizers (whose malloc
 * keeps its checks), and only where the anonymous-mapping flag is known (x86, Arm,
 * RISC-V); `-DCLV_NO_BIGMAP` or `-DCLV_NO_HUGEPAGE` turns it off. */
#if defined(CLV_HEAP_HUGE) && !defined(CLV_HEAP_NO_SLABS) && !defined(CLV_NO_BIGMAP) && \
    (defined(__x86_64__) || defined(__i386__) || defined(__aarch64__) || defined(__arm__) || \
     defined(__riscv))
#include <sys/mman.h>
#define CLV_HEAP_BIGMAP 1
#ifndef MAP_ANONYMOUS
#ifdef MAP_ANON
#define MAP_ANONYMOUS MAP_ANON
#else
#define MAP_ANONYMOUS 0x20
#endif
#endif
#ifndef MREMAP_MAYMOVE
#define MREMAP_MAYMOVE 1
#endif
extern void *mremap(void *, size_t, size_t, int, ...);
/* runtime/clever_io.c keeps the live mappings (start addresses), so that `Fs.mapInto` maps a
 * file's pages only into one of them (absent without the host runtime) */
extern void clv_bigmap_note(void *, int) __attribute__((weak));
#define CLV_BIGMAP_HEAD (UINT64_C(1) << 16)
#define CLV_BIGMAP_OFF ((uint32_t)CLV_BIGMAP_HEAD - 32u)
/* the mapping's length for a block of `size` bytes */
static inline __attribute__((unused)) size_t clv_bigmap_span(uint64_t size) {
  return (size_t)((CLV_BIGMAP_OFF + size + CLV_BIGMAP_HEAD - 1u) & ~(CLV_BIGMAP_HEAD - 1u));
}
static inline __attribute__((unused)) void clv_bigmap_head(uint8_t *p, uint64_t size) {
  uint64_t meta = clv_heap_pack_meta(16u, CLV_BIGMAP_OFF);
  __builtin_memcpy(p - 16, &size, 8);
  __builtin_memcpy(p - 8, &meta, 8);
}
/* a fresh (zero) mapped block, or 0 when the system refuses one. Its elements (64 KiB into
 * the mapping) start on a 2 MiB boundary: the mapping is taken 2 MiB larger and trimmed. Then
 * every 2 MiB of the elements can be one huge page, the anonymous ones and, after
 * `Fs.mapInto` (runtime/clever_io.c), the file's: a file mapped at an offset that is a
 * multiple of 2 MiB is mapped with 2 MiB entries where the page cache holds 2 MiB folios of
 * it (Linux), one page fault and one TLB entry for 512 pages. */
static __attribute__((unused)) uint8_t *clv_bigmap_new(uint64_t size) {
  if (size > (uint64_t)PTRDIFF_MAX - 2u * CLV_BIGMAP_HEAD - CLV_HUGE_MIN) return 0;
  size_t span = clv_bigmap_span(size);
  uint8_t *raw = mmap(0, span + (size_t)CLV_HUGE_MIN, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (raw == MAP_FAILED) return 0;
  uintptr_t el = ((uintptr_t)raw + (uintptr_t)CLV_BIGMAP_HEAD + (uintptr_t)(CLV_HUGE_MIN - 1u)) &
                 ~(uintptr_t)(CLV_HUGE_MIN - 1u);
  uint8_t *m = (uint8_t *)(el - (uintptr_t)CLV_BIGMAP_HEAD);
  if (m > raw) (void)munmap(raw, (size_t)(m - raw));
  if (raw + span + CLV_HUGE_MIN > m + span) (void)munmap(m + span, (size_t)(raw + span + CLV_HUGE_MIN - (m + span)));
  (void)madvise(m, span, MADV_HUGEPAGE);
  if (clv_bigmap_note) clv_bigmap_note(m, 1);
  uint8_t *p = (uint8_t *)m + CLV_BIGMAP_OFF;
  clv_bigmap_head(p, size);
  return p;
}
#endif

static inline __attribute__((unused)) void clv_huge_advise(uint8_t *raw, uint64_t total) {
#ifdef CLV_HEAP_HUGE
  if (total < CLV_HUGE_MIN) return;
  uintptr_t start = (uintptr_t)raw - 16u;
  if ((start & 4095u) == 0) {
    (void)madvise((void *)start, (size_t)total + 16u, MADV_HUGEPAGE);
    return;
  }
  uintptr_t lo = ((uintptr_t)raw + (uintptr_t)(CLV_HUGE_MIN - 1u)) & ~(uintptr_t)(CLV_HUGE_MIN - 1u);
  uintptr_t hi = ((uintptr_t)raw + (uintptr_t)total) & ~(uintptr_t)(CLV_HUGE_MIN - 1u);
  if (hi > lo) (void)madvise((void *)lo, (size_t)(hi - lo), MADV_HUGEPAGE);
#else
  (void)raw;
  (void)total;
#endif
}

/* A block of `size` bytes aligned to `align` (counted by the caller): zero-filled when
 * `zero`, else unspecified. */
static inline __attribute__((unused)) uint8_t *clv_hblock(uint64_t size, uint32_t align, int zero) {
  uint32_t a = clv_norm_align(align);
  if (!a) abort();
#ifdef CLV_HEAP_SLABS
  if (a <= 16u && size - 1u < 16u * CLV_SLAB_CLASSES) {
    unsigned c = (unsigned)((size - 1u) >> 4);
    uint8_t *b = clv_slab_free[c];
    if (b) {
      clv_slab_free[c] = clv_ptr_ld(b);
      if (zero) {
        __builtin_memset(b, 0, (size_t)(c + 1) * 16u);
        CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      } else CLV_POISON(b, (size_t)(c + 1) * 16u);
      return b;
    }
    /* a block the bump pointer has not passed yet is fresh mapped memory: zero */
    b = clv_slab_top[c];
    if ((uint64_t)((uintptr_t)clv_slab_lim[c] - (uintptr_t)b) >= (uint64_t)(c + 1) * 16u) {
      clv_slab_top[c] = b + (c + 1) * 16u;
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
    b = clv_slab_refill(c);
    if (b) {
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
  }
#endif
  if (a <= 16u) {
#ifdef CLV_HEAP_BIGMAP
    if (size >= CLV_HUGE_MIN) {
      uint8_t *p = clv_bigmap_new(size);
      if (p) {
        if (!zero) CLV_POISON(p, size);
        return p;
      }
    }
#endif
    if (size > (uint64_t)SIZE_MAX - 16u) abort();
    uint8_t *raw = (uint8_t *)(zero ? calloc(1, (size_t)size + 16u) : malloc((size_t)size + 16u));
    if (!raw) abort();
    clv_huge_advise(raw, size + 16u);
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
  clv_huge_advise(raw, (uint64_t)total);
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
#ifdef CLV_HEAP_TCACHE
  uint32_t a = clv_norm_align(align);
#ifdef CLV_HEAP_ARENAS
  if (!CLV_ARENA_OPEN && a <= 16u && size >= 1u && size <= 16u * CLV_TCACHE_CLASSES) {
#else
  if (a <= 16u && size >= 1u && size <= 16u * CLV_TCACHE_CLASSES) {
#endif
    unsigned c = (unsigned)((size - 1u) >> 4);
    uint8_t *p = clv_tcache_head[c];
    if (p) {
      clv_tcache_head[c] = clv_ptr_ld(p);
      clv_tcache_cnt[c]--;
      __builtin_memset(p, 0, (size_t)(c + 1u) * 16u);
      return p;
    }
    uint64_t rsize = (uint64_t)(c + 1u) * 16u;
    uint64_t cost;
    if (!clv_heap_cost_checked(rsize, &cost)) clv_heap_abort();
    clv_heap_charge_cost(cost, 0);
    return clv_hblock(rsize, 16u, 1);
  }
#endif
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) clv_heap_abort();
  clv_heap_charge_cost(cost, 0);
#ifdef CLV_HEAP_ARENAS
  if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 1);
#endif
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
    clv_ptr_st(p, clv_slab_free[c]);
    clv_slab_free[c] = p;
    return;
  }
#endif
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) return;
#endif
  uint64_t size, meta;
  __builtin_memcpy(&size, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
  uint32_t align = (uint32_t)(meta >> 32);
#ifdef CLV_HEAP_TCACHE
  if (align == 16u && off == 16u && size >= 16u && size <= 16u * CLV_TCACHE_CLASSES && (size & 15u) == 0) {
    unsigned c = (unsigned)((size >> 4) - 1u);
    if (clv_tcache_cnt[c] < CLV_TCACHE_MAX) {
      clv_ptr_st(p, clv_tcache_head[c]);
      clv_tcache_head[c] = p;
      clv_tcache_cnt[c]++;
      return;
    }
  }
#endif
#ifdef CLV_HEAP_ATOMIC
  uint64_t fcost = clv_heap_cost(size);
#ifdef CLV_HEAP_TCACHE
  if ((uint64_t)CLV_HEAP_LIMIT >= (UINT64_C(1) << 20) && fcost <= CLV_HEAP_CREDIT_BATCH) {
    clv_heap_credit += fcost;
    if (clv_heap_credit > CLV_HEAP_CREDIT_MAX) {
      uint64_t ret = clv_heap_credit - CLV_HEAP_CREDIT_BATCH;
      clv_heap_credit = CLV_HEAP_CREDIT_BATCH;
      __atomic_fetch_sub(&clv_heap_used, ret, __ATOMIC_RELAXED);
    }
  } else {
    __atomic_fetch_sub(&clv_heap_used, fcost, __ATOMIC_RELAXED);
  }
#else
  __atomic_fetch_sub(&clv_heap_used, fcost, __ATOMIC_RELAXED);
#endif
#else
  clv_heap_used -= clv_heap_cost(size);
#endif
#ifdef CLV_HEAP_BIGMAP
  if (align == 16u && off == CLV_BIGMAP_OFF) {
    if (clv_bigmap_note) clv_bigmap_note(p - off, 0);
    munmap(p - off, clv_bigmap_span(size));
    return;
  }
#endif
  (void)align;
  free(p - off);
  if (size >= CLV_BIG_COPY && size > __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED))
    __atomic_store_n(&clv_big_freed, size, __ATOMIC_RELAXED);
}

/* `Inst.hrealloc` (the comment at the top). */
static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) clv_heap_abort();
  if (!p) {
    clv_heap_charge_cost(cost, 0);
#ifdef CLV_HEAP_ARENAS
    if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 0);
#endif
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
    clv_ptr_st(p, clv_slab_free[c]);
    clv_slab_free[c] = p;
    return n;
  }
#endif
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) {
    clv_heap_charge_cost(cost, 0);
    return clv_arena_realloc(p, size, cost);
  }
#endif
  uint64_t old, meta;
  __builtin_memcpy(&old, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
  uint32_t align = (uint32_t)(meta >> 32);
  clv_heap_charge_cost(cost, clv_heap_cost(old));
#ifdef CLV_HEAP_BIGMAP
  if (align == 16u && off == CLV_BIGMAP_OFF) {
    size_t ospan = clv_bigmap_span(old);
    if (size >= CLV_HUGE_MIN) {
      size_t nspan = clv_bigmap_span(size);
      void *m = p - off;
      if (nspan != ospan) {
        /* unnoted while it moves: the old address may be anyone's once it is free */
        if (clv_bigmap_note) clv_bigmap_note(m, 0);
        m = mremap(p - off, ospan, nspan, MREMAP_MAYMOVE);
        if (clv_bigmap_note) clv_bigmap_note(m != MAP_FAILED ? m : (void *)(p - off), 1);
      }
      if (m != MAP_FAILED) {
        uint8_t *q = (uint8_t *)m + off;
        clv_bigmap_head(q, size);
        if (size > old) CLV_POISON(q + old, size - old);
        return q;
      }
    }
    /* smaller than a mapped block, or the mapping cannot move: a copy */
    uint8_t *n = clv_hblock(size, 16u, 0);
    if (old && size) __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
    if (clv_bigmap_note) clv_bigmap_note(p - off, 0);
    munmap(p - off, ospan);
    return n;
  }
  if (align <= 16u && off == 16u && size > old && size >= CLV_HUGE_MIN) {
    uint8_t *n = clv_bigmap_new(size);
    if (n) {
      if (old) __builtin_memcpy(n, p, (size_t)old);
      free(p - 16);
      CLV_POISON(n + old, size - old);
      return n;
    }
  }
#endif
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
      clv_huge_advise(raw, size + 16u);
      __builtin_memcpy(raw, p - 16, (size_t)old + 16u);
      free(p - 16);
    }
  } else {
    raw = (uint8_t *)realloc(p - 16, (size_t)size + 16u);
    if (raw && size > old) clv_huge_advise(raw, size + 16u);
  }
  if (!raw) abort();
  uint64_t new_meta = clv_heap_pack_meta(16u, 16u);
  __builtin_memcpy(raw, &size, 8);
  __builtin_memcpy(raw + 8, &new_meta, 8);
  if (size > old) CLV_POISON(raw + 16 + old, size - old);
  return raw + 16;
}
#ifdef CLV_HEAP_ARENAS
static uint8_t *clv_arena_chunk_new(uint64_t n) {
  if (n > (uint64_t)SIZE_MAX) abort();
  uint8_t *c = (uint8_t *)malloc((size_t)n);
  if (!c) abort();
  return c;
}
static void clv_arena_chunk_del(uint8_t *c) { free(c); }
static void clv_heap_uncharge(uint64_t c) {
#ifdef CLV_HEAP_ATOMIC
  __atomic_fetch_sub(&clv_heap_used, c, __ATOMIC_RELAXED);
#else
  clv_heap_used -= c;
#endif
}
#endif
#endif
