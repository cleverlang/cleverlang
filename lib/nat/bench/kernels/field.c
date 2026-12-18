// Kernel 3 (C twin of field.clvr): 2^255-19 multiplication with unsigned __int128.
#include <stdint.h>
#include <stdio.h>
typedef unsigned __int128 u128;
static inline uint64_t addc(uint64_t a, uint64_t b, int cin, int *cout) {
  u128 s = (u128)a + b + (unsigned)cin; *cout = (int)(s >> 64); return (uint64_t)s;
}
__attribute__((noinline)) static void feMul(uint64_t r[4], const uint64_t a[4], const uint64_t b[4]) {
  uint64_t t[8] = {0};
  for (int i = 0; i < 4; i++) {
    uint64_t carry = 0, ai = a[i];
    for (int j = 0; j < 4; j++) {
      u128 p = (u128)ai * b[j];
      uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64);
      int c1, c2;
      uint64_t s1 = addc(t[i + j], lo, 0, &c1);
      uint64_t s2 = addc(s1, carry, 0, &c2);
      t[i + j] = s2;
      carry = hi + (uint64_t)c1 + (uint64_t)c2;
    }
    t[i + 4] = carry;
  }
  uint64_t c = 0;
  for (int k = 0; k < 4; k++) {
    u128 p = (u128)t[k + 4] * 38;
    uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64);
    int c1, c2;
    uint64_t s1 = addc(t[k], lo, 0, &c1);
    uint64_t s2 = addc(s1, c, 0, &c2);
    t[k] = s2;
    c = hi + (uint64_t)c1 + (uint64_t)c2;
  }
  u128 mm = (u128)c * 38;
  uint64_t m0 = (uint64_t)mm, mh = (uint64_t)(mm >> 64);
  int d0, d1, d2, d3, e0, e1, e2, e3;
  uint64_t r0 = addc(t[0], m0, 0, &d0), r1 = addc(t[1], mh, d0, &d1);
  uint64_t r2 = addc(t[2], 0, d1, &d2), r3 = addc(t[3], 0, d2, &d3);
  uint64_t q0 = addc(r0, d3 ? 38 : 0, 0, &e0), q1 = addc(r1, 0, e0, &e1);
  uint64_t q2 = addc(r2, 0, e1, &e2), q3 = addc(r3, 0, e2, &e3);
  r[0] = q0; r[1] = q1; r[2] = q2; r[3] = q3;
}
int main(void) {
  uint64_t x[4] = {0x123456789abcdefull, 0xfedcba9876543210ull, 0x0f1e2d3c4b5a6978ull, 0x1122334455667788ull};
  const uint64_t y[4] = {0xdeadbeefcafebabeull, 0x0123456789abcdefull, 0x5555aaaa5555aaaaull, 0x7777888899990000ull};
  uint64_t z[4];
  for (uint64_t k = 0; k < 4194304; k++) { feMul(z, x, y); x[0] = z[0]; x[1] = z[1]; x[2] = z[2]; x[3] = z[3]; }
  printf("%llu\n%llu\n%llu\n%llu\n", (unsigned long long)x[0], (unsigned long long)x[1], (unsigned long long)x[2], (unsigned long long)x[3]);
  return 0;
}
