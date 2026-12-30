/* cleverc on wasm32: the compiler-rt helpers of 128-bit arithmetic (no compiler-rt for this
 * target here), from 64-bit operations only */
#include <stdint.h>
typedef unsigned __int128 clv_w_u128;
typedef __int128 clv_w_i128;
typedef union { clv_w_u128 u; struct { uint64_t lo, hi; } s; } clv_w_parts;
static clv_w_u128 clv_w_mk(uint64_t hi, uint64_t lo) { clv_w_parts p; p.s.lo = lo; p.s.hi = hi; return p.u; }
static uint64_t clv_w_lo(clv_w_u128 x) { clv_w_parts p; p.u = x; return p.s.lo; }
static uint64_t clv_w_hi(clv_w_u128 x) { clv_w_parts p; p.u = x; return p.s.hi; }
static clv_w_u128 clv_w_mul64(uint64_t a, uint64_t b) {
  uint64_t a0 = (uint32_t)a, a1 = a >> 32, b0 = (uint32_t)b, b1 = b >> 32;
  uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
  uint64_t lo = (mid << 32) | (uint32_t)p00;
  uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
  return clv_w_mk(hi, lo);
}
clv_w_i128 __multi3(clv_w_i128 a, clv_w_i128 b) {
  clv_w_u128 x = (clv_w_u128)a, y = (clv_w_u128)b;
  clv_w_u128 r = clv_w_mul64(clv_w_lo(x), clv_w_lo(y));
  uint64_t hi = clv_w_hi(r) + clv_w_lo(x) * clv_w_hi(y) + clv_w_hi(x) * clv_w_lo(y);
  return (clv_w_i128)clv_w_mk(hi, clv_w_lo(r));
}
clv_w_i128 __ashlti3(clv_w_i128 a, int s) {
  uint64_t lo = clv_w_lo((clv_w_u128)a), hi = clv_w_hi((clv_w_u128)a);
  if (s == 0) return a;
  if (s >= 64) return (clv_w_i128)clv_w_mk(lo << (s - 64), 0);
  return (clv_w_i128)clv_w_mk((hi << s) | (lo >> (64 - s)), lo << s);
}
clv_w_i128 __lshrti3(clv_w_i128 a, int s) {
  uint64_t lo = clv_w_lo((clv_w_u128)a), hi = clv_w_hi((clv_w_u128)a);
  if (s == 0) return a;
  if (s >= 64) return (clv_w_i128)clv_w_mk(0, hi >> (s - 64));
  return (clv_w_i128)clv_w_mk(hi >> s, (lo >> s) | (hi << (64 - s)));
}
clv_w_i128 __ashrti3(clv_w_i128 a, int s) {
  uint64_t lo = clv_w_lo((clv_w_u128)a), hi = clv_w_hi((clv_w_u128)a);
  if (s == 0) return a;
  uint64_t sign = (uint64_t)((int64_t)hi >> 63);
  if (s >= 64) return (clv_w_i128)clv_w_mk(sign, (uint64_t)((int64_t)hi >> (s - 64)));
  return (clv_w_i128)clv_w_mk((uint64_t)((int64_t)hi >> s), (lo >> s) | (hi << (64 - s)));
}
static clv_w_u128 clv_w_udivmod(clv_w_u128 n, clv_w_u128 d, clv_w_u128 *rem) {
  uint64_t nh = clv_w_hi(n), nl = clv_w_lo(n), dh = clv_w_hi(d), dl = clv_w_lo(d);
  uint64_t qh = 0, ql = 0, rh = 0, rl = 0;
  for (int i = 127; i >= 0; i--) {
    /* r = r << 1 | bit i of n */
    rh = (rh << 1) | (rl >> 63);
    rl = (rl << 1) | ((i >= 64 ? nh >> (i - 64) : nl >> i) & 1);
    if (rh > dh || (rh == dh && rl >= dl)) {
      uint64_t b = rl < dl;
      rl -= dl; rh = rh - dh - b;
      if (i >= 64) qh |= (uint64_t)1 << (i - 64); else ql |= (uint64_t)1 << i;
    }
  }
  if (rem) *rem = clv_w_mk(rh, rl);
  return clv_w_mk(qh, ql);
}
clv_w_u128 __udivti3(clv_w_u128 a, clv_w_u128 b) { return clv_w_udivmod(a, b, 0); }
clv_w_u128 __umodti3(clv_w_u128 a, clv_w_u128 b) { clv_w_u128 r; clv_w_udivmod(a, b, &r); return r; }
clv_w_i128 __divti3(clv_w_i128 a, clv_w_i128 b) {
  int neg = (a < 0) != (b < 0);
  clv_w_u128 q = clv_w_udivmod(a < 0 ? (clv_w_u128)0 - (clv_w_u128)a : (clv_w_u128)a, b < 0 ? (clv_w_u128)0 - (clv_w_u128)b : (clv_w_u128)b, 0);
  return neg ? (clv_w_i128)((clv_w_u128)0 - q) : (clv_w_i128)q;
}
clv_w_i128 __modti3(clv_w_i128 a, clv_w_i128 b) {
  clv_w_u128 r;
  clv_w_udivmod(a < 0 ? (clv_w_u128)0 - (clv_w_u128)a : (clv_w_u128)a, b < 0 ? (clv_w_u128)0 - (clv_w_u128)b : (clv_w_u128)b, &r);
  return a < 0 ? (clv_w_i128)((clv_w_u128)0 - r) : (clv_w_i128)r;
}
/* checked signed 128-bit multiplication (`__builtin_mul_overflow` on __int128) */
clv_w_i128 __muloti4(clv_w_i128 a, clv_w_i128 b, int *overflow) {
  const clv_w_i128 min = (clv_w_i128)((clv_w_u128)1 << 127);
  clv_w_i128 r = (clv_w_i128)((clv_w_u128)a * (clv_w_u128)b);
  *overflow = 0;
  if (a == 0 || b == 0) return r;
  if ((a == -1 && b == min) || (b == -1 && a == min)) { *overflow = 1; return r; }
  if (r / b != a) *overflow = 1;
  return r;
}
