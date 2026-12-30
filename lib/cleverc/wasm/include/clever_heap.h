/* cleverc on wasm32: the heap of clv_halloc / clv_hrealloc / clv_hfree (the native runtime's
 * runtime/clever_heap.h) as size classes of powers of two over linear memory grown with
 * memory.grow; freed blocks go to their class's free list. The accounting is the native
 * one's (SPEC-v3 §2.4): clv_heap_used counts cost(s) = alignUp(s, 16) + 16 per live block of
 * s bytes, and an allocation that would take it above CLV_HEAP_LIMIT is `__builtin_trap()`
 * (which clv_rt.c makes the trap `out of memory`). clv_raw_alloc / clv_raw_free are blocks
 * outside the accounting (the cells of recursive enums). */
#include <stdint.h>
#include <stddef.h>
static uint64_t clv_heap_used;
extern unsigned char __heap_base;
static uintptr_t clv_w_top;
static void *clv_w_free[40];
static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}
/* count a block costing `cost` in place of one that cost `refund` (0: none) */
static inline __attribute__((unused)) void clv_heap_charge_cost(uint64_t cost, uint64_t refund) {
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) __builtin_trap();
  clv_heap_used = clv_heap_used + cost - refund;
}
/* the cost of `size`, trapping when it is above the limit (or would overflow) */
static inline uint64_t clv_w_cost(uint64_t size) {
  if (size > (uint64_t)CLV_HEAP_LIMIT) __builtin_trap();
  return clv_heap_cost(size);
}
/* A block has a 16-byte prefix: its size code and its requested size. A small block (a request
 * of up to 64 KiB with the prefix) has a power-of-two size 2^k, code k < 64; a large one is a
 * whole number of 64 KiB pages, code its size in bytes. A small block comes from its class's
 * free list, else from a larger small free block halved down to the class (the other halves go
 * to their lists), else from the top of the heap. A large block comes from the first free large
 * block that holds it (split when the rest is a page or more), else from the top. Free large
 * blocks are kept in address order and merged with their neighbours; a freed block at the top
 * moves the top back. A block at the top, or before a free large block, grows in place
 * (clv_hrealloc). A buffer that doubles asks for 2^k bytes and a little more: as a power of two
 * it would take twice that, and every block it leaves behind would serve only its own class. */
#define CLV_W_SMALL 16u
#define CLV_W_PAGE ((uintptr_t)65536)
static uint64_t *clv_w_big;   /* free large blocks, by address: b[0] size, b[2] next */
static unsigned clv_w_class(uint64_t n) { unsigned k = 5; while (((uint64_t)1 << k) < n + 16) k++; return k; }
static uintptr_t clv_w_bigsize(uint64_t n) { return ((uintptr_t)n + 16 + CLV_W_PAGE - 1) & ~(CLV_W_PAGE - 1); }
static int clv_w_isbig(uint64_t n) { return n + 16 > ((uint64_t)1 << CLV_W_SMALL); }
static uintptr_t clv_w_size(uint64_t *b) { return b[0] < 64 ? (uintptr_t)1 << b[0] : (uintptr_t)b[0]; }
/* linear memory up to `need` (grown with memory.grow) */
static void clv_w_reach(uintptr_t need) {
  uintptr_t have = (uintptr_t)__builtin_wasm_memory_size(0) * 65536;
  if (need > have) {
    uintptr_t pages = (need - have + 65535) / 65536;
    if (__builtin_wasm_memory_grow(0, pages) == (size_t)-1) __builtin_trap();
  }
}
static uintptr_t clv_w_take_top(uintptr_t sz) {
  if (!clv_w_top) clv_w_top = ((uintptr_t)&__heap_base + 15) & ~(uintptr_t)15;
  uintptr_t b = clv_w_top;
  if (sz > (uintptr_t)0x7FFFFFFF - b) __builtin_trap();
  clv_w_reach(b + sz);
  clv_w_top = b + sz;
  return b;
}
/* a free large block of `sz` bytes at `b`, merged with its neighbours (or given back to the top) */
static void clv_w_big_free(uint64_t *b, uintptr_t sz) {
  if ((uintptr_t)b + sz == clv_w_top) {
    clv_w_top = (uintptr_t)b;
    /* the highest free block may now end at the top */
    uint64_t **pp = &clv_w_big, *last = 0, **lastp = 0;
    while (*pp) { last = *pp; lastp = pp; pp = (uint64_t **)&(*pp)[2]; }
    if (last && (uintptr_t)last + (uintptr_t)last[0] == clv_w_top) { clv_w_top = (uintptr_t)last; *lastp = 0; }
    return;
  }
  uint64_t **pp = &clv_w_big, *prev = 0;
  while (*pp && *pp < b) { prev = *pp; pp = (uint64_t **)&(*pp)[2]; }
  uint64_t *next = *pp;
  b[0] = sz;
  b[2] = (uint64_t)(uintptr_t)next;
  *pp = b;
  if (next && (uintptr_t)b + (uintptr_t)b[0] == (uintptr_t)next) {
    b[0] += next[0];
    b[2] = next[2];
  }
  if (prev && (uintptr_t)prev + (uintptr_t)prev[0] == (uintptr_t)b) {
    prev[0] += b[0];
    prev[2] = b[2];
  }
}
/* a large block of `sz` bytes from the free list, or 0 */
static uint64_t *clv_w_big_take(uintptr_t sz) {
  uint64_t **pp = &clv_w_big;
  while (*pp && (uintptr_t)(*pp)[0] < sz) pp = (uint64_t **)&(*pp)[2];
  uint64_t *b = *pp;
  if (!b) return 0;
  uintptr_t have = (uintptr_t)b[0];
  if (have - sz >= CLV_W_PAGE) {
    uint64_t *rest = (uint64_t *)((uintptr_t)b + sz);
    rest[0] = have - sz;
    rest[2] = b[2];
    *pp = rest;
  } else {
    *pp = (uint64_t *)(uintptr_t)b[2];
    sz = have;
  }
  b[0] = sz;
  return b;
}
static uint8_t *clv_w_alloc(uint64_t n) {
  uint64_t *b = 0;
  if (clv_w_isbig(n)) {
    if (n > 0x7FFF0000u) __builtin_trap();
    uintptr_t sz = clv_w_bigsize(n);
    b = clv_w_big_take(sz);
    if (!b) { b = (uint64_t *)clv_w_take_top(sz); b[0] = sz; }
  } else {
    unsigned k = clv_w_class(n);
    if (clv_w_free[k]) { b = (uint64_t *)clv_w_free[k]; clv_w_free[k] = *(void **)b; }
    else {
      unsigned j = k + 1;
      while (j <= CLV_W_SMALL && !clv_w_free[j]) j++;
      if (j <= CLV_W_SMALL) {
        b = (uint64_t *)clv_w_free[j];
        clv_w_free[j] = *(void **)b;
        while (j > k) {
          j--;
          void *half = (uint8_t *)b + ((uintptr_t)1 << j);
          *(void **)half = clv_w_free[j];
          clv_w_free[j] = half;
        }
      } else {
        b = (uint64_t *)clv_w_take_top((uintptr_t)1 << k);
      }
    }
    b[0] = k;
  }
  b[1] = n;
  return (uint8_t *)(b + 2);
}
static void clv_w_release(uint8_t *p) {
  uint64_t *b = (uint64_t *)p - 2;
  if (b[0] >= 64) { clv_w_big_free(b, (uintptr_t)b[0]); return; }
  unsigned k = (unsigned)b[0];
  if ((uintptr_t)b + ((uintptr_t)1 << k) == clv_w_top) { clv_w_top = (uintptr_t)b; return; }
  *(void **)b = clv_w_free[k];
  clv_w_free[k] = b;
}
static __attribute__((unused)) uint8_t *clv_raw_alloc(uint64_t n) { return clv_w_alloc(n); }
static __attribute__((unused)) void clv_raw_free(uint8_t *p) { if (p) clv_w_release(p); }
static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  clv_heap_charge_cost(clv_w_cost(size), 0);
  uint8_t *p = clv_w_alloc(size);
  __builtin_memset(p, 0, (size_t)size);
  return p;
}
static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
  clv_heap_used -= clv_heap_cost(((uint64_t *)p)[-1]);
  clv_w_release(p);
}
static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost = clv_w_cost(size);
  if (!p) {
    clv_heap_charge_cost(cost, 0);
    return clv_w_alloc(size);
  }
  uint64_t *b = (uint64_t *)p - 2;
  uint64_t old = b[1];
  clv_heap_charge_cost(cost, clv_heap_cost(old));
  uintptr_t have = clv_w_size(b);
  if (size + 16 <= have && (b[0] >= 64 || !clv_w_isbig(size))) { b[1] = size; return p; }
  if (b[0] >= 64 && clv_w_isbig(size)) {
    uintptr_t sz = clv_w_bigsize(size);
    uintptr_t end = (uintptr_t)b + have;
    if (end == clv_w_top) {
      /* the block at the top grows in place */
      if (sz > (uintptr_t)0x7FFFFFFF - (uintptr_t)b) __builtin_trap();
      clv_w_reach((uintptr_t)b + sz);
      clv_w_top = (uintptr_t)b + sz;
      b[0] = sz;
      b[1] = size;
      return p;
    }
    /* or into the free block after it */
    uint64_t **pp = &clv_w_big;
    while (*pp && (uintptr_t)*pp < end) pp = (uint64_t **)&(*pp)[2];
    uint64_t *nx = *pp;
    if (nx && (uintptr_t)nx == end && have + (uintptr_t)nx[0] >= sz) {
      uintptr_t total = have + (uintptr_t)nx[0];
      if (total - sz >= CLV_W_PAGE) {
        uint64_t *rest = (uint64_t *)((uintptr_t)b + sz);
        uint64_t link = nx[2];
        rest[0] = total - sz;
        rest[2] = link;
        *pp = rest;
        b[0] = sz;
      } else {
        *pp = (uint64_t *)(uintptr_t)nx[2];
        b[0] = total;
      }
      b[1] = size;
      return p;
    }
  }
  uint8_t *q = clv_w_alloc(size);
  __builtin_memcpy(q, p, (size_t)(old < size ? old : size));
  clv_w_release(p);
  return q;
}
