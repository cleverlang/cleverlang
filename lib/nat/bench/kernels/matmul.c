// Kernel 7 (C twin of matmul.clvr)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
__attribute__((noinline)) static void matmul(float *restrict c, const float *restrict a, const float *restrict b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    uint64_t ci = i * n;
    for (uint64_t k = 0; k < n; k++) {
      float aik = a[ci + k]; uint64_t bk = k * n;
      for (uint64_t j = 0; j < n; j++) c[ci + j] = c[ci + j] + aik * b[bk + j];
    }
  }
}
int main(void) {
  const uint64_t n = 256;
  float *a = calloc(n * n, 4), *b = calloc(n * n, 4), *c = calloc(n * n, 4);
  uint32_t x = 5;
  for (uint64_t i = 0; i < n * n; i++) {
    x = x * 1664525u + 1013904223u; a[i] = (float)(x >> 20) * 0.001f;
    x = x * 1664525u + 1013904223u; b[i] = (float)(x >> 20) * 0.001f;
  }
  for (int r = 0; r < 12; r++) matmul(c, a, b, n);
  uint32_t h = 0;
  for (uint64_t i = 0; i < n * n; i++) { uint32_t u; memcpy(&u, &c[i], 4); h = ((h << 3) | (h >> 29)) ^ u; }
  printf("%u\n", h);
  return 0;
}
