// Kernel 1 (C twin of vec.clvr): the same algorithms, same data, same output.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void fillU32(uint32_t *b, uint64_t n, uint32_t seed) {
  uint32_t x = seed;
  for (uint64_t i = 0; i < n; i++) { x = x * 1664525u + 1013904223u; b[i] = x >> 4; }
}
static void fillF32(float *b, uint64_t n, uint32_t seed) {
  uint32_t x = seed;
  for (uint64_t i = 0; i < n; i++) { x = x * 1664525u + 1013904223u; b[i] = (float)(x >> 9) * 0.0000001f; }
}
__attribute__((noinline)) static uint32_t sumU32(const uint32_t *a, uint64_t n) {
  uint32_t s = 0; for (uint64_t i = 0; i < n; i++) s += a[i]; return s;
}
__attribute__((noinline)) static uint32_t dotU32(const uint32_t *a, const uint32_t *b, uint64_t n) {
  uint32_t s = 0; for (uint64_t i = 0; i < n; i++) s += a[i] * b[i]; return s;
}
__attribute__((noinline)) static void saxpy(float *restrict y, const float *restrict x, uint64_t n, float a) {
  for (uint64_t i = 0; i < n; i++) y[i] = a * x[i] + y[i];
}
static uint32_t foldF32(const float *y, uint64_t n) {
  uint32_t h = 0; for (uint64_t i = 0; i < n; i++) { uint32_t u; memcpy(&u, &y[i], 4); h ^= u * 2654435761u; } return h;
}
int main(void) {
  const uint64_t n = 1048576;
  uint32_t *a = calloc(n, 4), *b = calloc(n, 4);
  fillU32(a, n, 1); fillU32(b, n, 2);
  uint32_t s = 0, d = 0;
  for (int r = 0; r < 300; r++) { a[r] += 1; s += sumU32(a, n); d += dotU32(a, b, n); }
  float *x = calloc(n, 4), *y = calloc(n, 4);
  fillF32(x, n, 3); fillF32(y, n, 4);
  for (int r = 0; r < 300; r++) saxpy(y, x, n, 0.999f);
  printf("%llu\n%llu\n%llu\n", (unsigned long long)s, (unsigned long long)d, (unsigned long long)foldF32(y, n));
  return 0;
}
