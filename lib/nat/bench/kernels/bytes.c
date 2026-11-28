// Kernel 2 (C twin of bytes.clvr)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static void fillBytes(uint8_t *b, uint64_t n, uint32_t seed) {
  uint32_t x = seed;
  for (uint64_t i = 0; i < n; i++) { x = x * 1103515245u + 12345u; b[i] = (uint8_t)(x >> 16); }
}
__attribute__((noinline)) static void xorKey(uint8_t *restrict out, const uint8_t *restrict a, uint64_t n, uint8_t k) {
  for (uint64_t i = 0; i < n; i++) out[i] = a[i] ^ k;
}
__attribute__((noinline)) static void histogram(uint64_t *h, const uint8_t *a, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) h[a[i]]++;
}
__attribute__((noinline)) static uint64_t countByte(const uint8_t *a, uint64_t n, uint8_t c) {
  uint64_t k = 0; for (uint64_t i = 0; i < n; i++) if (a[i] == c) k++; return k;
}
int main(void) {
  const uint64_t n = 16777216;
  uint8_t *a = calloc(n, 1), *o = calloc(n, 1);
  fillBytes(a, n, 7);
  uint64_t acc = 0;
  for (uint64_t r = 0; r < 40; r++) { xorKey(o, a, n, (uint8_t)(r * 37)); acc += o[(r * 7919) % n]; }
  uint64_t h[256] = {0};
  for (int r = 0; r < 4; r++) histogram(h, a, n);
  uint64_t hs = 0; for (int k = 0; k < 256; k++) hs = hs * 31 + h[k];
  uint64_t cnt = 0; for (uint64_t r = 0; r < 8; r++) cnt += countByte(a, n, (uint8_t)(r + 42));
  printf("%llu\n%llu\n%llu\n", (unsigned long long)acc, (unsigned long long)hs, (unsigned long long)cnt);
  return 0;
}
