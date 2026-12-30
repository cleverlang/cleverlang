// Kernel 4 (C twin of chacha.clvr)
#include <stdint.h>
#include <stdio.h>
#define ROTL(x, n) (((x) << (n)) | ((x) >> (32 - (n))))
#define QR(a, b, c, d) a += b; d = ROTL(d ^ a, 16); c += d; b = ROTL(b ^ c, 12); a += b; d = ROTL(d ^ a, 8); c += d; b = ROTL(b ^ c, 7);
__attribute__((noinline)) static void block(uint32_t out[16], const uint32_t k[8], uint32_t ctr) {
  uint32_t x0 = 0x61707865, x1 = 0x3320646e, x2 = 0x79622d32, x3 = 0x6b206574;
  uint32_t x4 = k[0], x5 = k[1], x6 = k[2], x7 = k[3], x8 = k[4], x9 = k[5], x10 = k[6], x11 = k[7];
  uint32_t x12 = ctr, x13 = 0x09000000, x14 = 0x4a000000, x15 = 0;
  for (int r = 0; r < 10; r++) {
    QR(x0, x4, x8, x12) QR(x1, x5, x9, x13) QR(x2, x6, x10, x14) QR(x3, x7, x11, x15)
    QR(x0, x5, x10, x15) QR(x1, x6, x11, x12) QR(x2, x7, x8, x13) QR(x3, x4, x9, x14)
  }
  out[0] = x0 + 0x61707865; out[1] = x1 + 0x3320646e; out[2] = x2 + 0x79622d32; out[3] = x3 + 0x6b206574;
  out[4] = x4 + k[0]; out[5] = x5 + k[1]; out[6] = x6 + k[2]; out[7] = x7 + k[3];
  out[8] = x8 + k[4]; out[9] = x9 + k[5]; out[10] = x10 + k[6]; out[11] = x11 + k[7];
  out[12] = x12 + ctr; out[13] = x13 + 0x09000000; out[14] = x14 + 0x4a000000; out[15] = x15;
}
int main(void) {
  const uint32_t k[8] = {0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c};
  uint32_t out[16], h = 0;
  for (uint64_t n = 0; n < 2097152; n++) {
    block(out, k, (uint32_t)n);
    for (int i = 0; i < 16; i++) h = ROTL(h, 5) ^ out[i];
  }
  block(out, k, 1);
  printf("%u\n%u\n%u\n", out[0], out[15], h);
  return 0;
}
