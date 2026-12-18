// Kernel 6 (C twin of control.clvr)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static inline uint32_t lcg(uint32_t x) { return x * 1664525u + 1013904223u; }
__attribute__((noinline)) static uint64_t bsearch_(const uint32_t *a, uint64_t n, uint32_t key) {
  uint64_t lo = 0, hi = n;
  while (lo < hi) { uint64_t mid = lo + (hi - lo) / 2; if (a[mid] < key) lo = mid + 1; else hi = mid; }
  return lo;
}
static void qsort_(uint32_t *a, uint64_t lo, uint64_t hi) {
  if (hi - lo < 2) return;
  uint32_t p = a[hi - 1];
  uint64_t i = lo;
  for (uint64_t j = lo; j < hi - 1; j++) { uint32_t v = a[j]; if (v < p) { a[j] = a[i]; a[i] = v; i++; } }
  a[hi - 1] = a[i]; a[i] = p;
  qsort_(a, lo, i); qsort_(a, i + 1, hi);
}
__attribute__((noinline)) static uint64_t fib(uint64_t n) {
  uint64_t a = 0, b = 1; for (uint64_t i = 0; i < n; i++) { uint64_t t = a + b; a = b; b = t; } return a;
}
__attribute__((noinline)) static uint64_t sieve(uint64_t n) {
  uint8_t *s = calloc(n, 1); uint64_t count = 0;
  for (uint64_t i = 2; i < n; i++) if (s[i] == 0) { count++; for (uint64_t j = i * i; j < n; j += i) s[j] = 1; }
  return count;
}
int main(void) {
  const uint64_t n = 1048576;
  uint32_t *sorted = calloc(n, 4), v = 0;
  for (uint64_t i = 0; i < n; i++) { v = v + 3 + (lcg((uint32_t)i) >> 30); sorted[i] = v; }
  uint32_t x = 1; uint64_t found = 0;
  for (uint64_t k = 0; k < 4194304; k++) { x = lcg(x); uint32_t key = x % (v + 1); uint64_t p = bsearch_(sorted, n, key); if (p < n && sorted[p] == key) found++; }
  uint32_t *arr = calloc(n, 4), y = 7;
  for (uint64_t i = 0; i < n; i++) { y = lcg(y); arr[i] = y; }
  qsort_(arr, 0, n);
  uint64_t hs = 0; for (uint64_t i = 0; i < n; i++) hs = hs * 31 + arr[i];
  printf("%llu\n%llu\n%llu\n%llu\n", (unsigned long long)found, (unsigned long long)hs, (unsigned long long)fib(300000000), (unsigned long long)sieve(20000000));
  return 0;
}
