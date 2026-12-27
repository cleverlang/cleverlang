// Host allocation, packing, independent scalar oracle and timing; all measured GEMM
// arithmetic is in gemm.clvr. On macOS proc_pid_rusage supplies retired instructions.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <pthread/qos.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

void smmlaGemm(uint64_t, uint32_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
void sdotGemm(uint64_t, uint32_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
void smmlaCompute(uint64_t, uint32_t*, const uint8_t*, const uint8_t*);
void sdotCompute(uint64_t, uint32_t*, const uint8_t*, const uint8_t*);

static double seconds(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}
static uint64_t instructions(void) {
#ifdef __APPLE__
  struct rusage_info_v4 r;
  if (!proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t*)&r)) return r.ri_instructions;
#endif
  return 0;
}
static uint32_t random32(uint32_t *s) {
  *s ^= *s << 13; *s ^= *s >> 17; *s ^= *s << 5; return *s;
}
int main(int argc, char **argv) {
#ifdef __APPLE__
  // Request a performance core on Apple Silicon; this is a scheduling hint, not affinity.
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 256;
  int reps = argc > 2 ? atoi(argv[2]) : 7;
  if ((n != 256 && n != 1024) || reps < 1) return 2;
  size_t nn = n*n;
  int8_t *a = malloc(nn), *b = malloc(nn);
  uint8_t *pa = malloc(nn), *pb = malloc(nn);
  uint32_t *out = calloc(nn, 4), *want = calloc(nn, 4);
  if (!a || !b || !pa || !pb || !out || !want) return 2;
  uint32_t seed = 0x18aa;
  for (size_t i = 0; i < nn; i++) { a[i] = (int8_t)random32(&seed); b[i] = (int8_t)random32(&seed); }
  for (size_t p = 0; p < n/2; p++) for (size_t k = 0; k < n/8; k++)
    for (size_t r = 0; r < 2; r++) for (size_t j = 0; j < 8; j++) {
      pa[(p*(n/8)+k)*16+r*8+j] = (uint8_t)a[(2*p+r)*n+8*k+j];
      pb[(p*(n/8)+k)*16+r*8+j] = (uint8_t)b[(8*k+j)*n+2*p+r];
    }
  // Compute every output independently, including negative products; uint32 sums wrap.
  for (size_t i = 0; i < n; i++) for (size_t k = 0; k < n; k++)
    for (size_t j = 0; j < n; j++) want[i*n+j] += (uint32_t)((int32_t)a[i*n+k] * b[k*n+j]);
  typedef void (*kernel)(uint64_t, uint32_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
  kernel kernels[] = {smmlaGemm, sdotGemm};
  const char *names[] = {"smmla", "sdot"};
  double best[] = {1e30, 1e30}; uint64_t count[] = {UINT64_MAX, UINT64_MAX};
  for (int round = -1; round < reps; round++) for (int q = 0; q < 2; q++) {
    int op = (q + (round < 0 ? 0 : round)) % 2;
    uint64_t before = instructions(); double start = seconds();
    kernels[op](n, out, nn, pa, nn, pb, nn);
    double elapsed = seconds() - start; uint64_t after = instructions();
    if (memcmp(out, want, nn*4)) { fprintf(stderr, "%s: incorrect GEMM\n", names[op]); return 1; }
    if (round >= 0) {
      if (elapsed < best[op]) best[op] = elapsed;
      if (after >= before && after-before < count[op]) count[op] = after-before;
    }
  }
  for (int op = 0; op < 2; op++)
    printf("%s N=%zu ms=%.6f GOPS=%.3f retired=%llu\n", names[op], n, best[op]*1e3,
           2.0*n*n*n/best[op]/1e9, (unsigned long long)count[op]);
  printf("N=%zu speedup=%.3fx; all %zu outputs = scalar oracle; warmup + %d alternating trials\n", n, best[1]/best[0], nn, reps);
  if (n == 256) {
    const uint64_t rounds = 2000000;
    uint32_t computed[32], expected[32];
    for (size_t r = 0; r < 2; r++) for (size_t c = 0; c < 2; c++) {
      uint32_t v = 0;
      for (size_t k = 0; k < 8; k++) v += (uint32_t)((int32_t)(int8_t)pa[8*r+k] * (int8_t)pb[8*c+k]);
      for (size_t i = 0; i < 8; i++) expected[4*i+2*r+c] = (uint32_t)(i + rounds*v);
    }
    void (*compute[])(uint64_t, uint32_t*, const uint8_t*, const uint8_t*) = {smmlaCompute, sdotCompute};
    double times[] = {1e30, 1e30}; uint64_t counts[] = {UINT64_MAX, UINT64_MAX};
    for (int round = -1; round < reps; round++) for (int q = 0; q < 2; q++) {
      int op = (q + (round < 0 ? 0 : round)) % 2;
      uint64_t before = instructions(); double start = seconds();
      compute[op](rounds, computed, pa, pb);
      double elapsed = seconds()-start; uint64_t after = instructions();
      if (memcmp(computed, expected, sizeof expected)) { fprintf(stderr, "compute oracle mismatch\n"); return 1; }
      if (round >= 0) {
        if (elapsed < times[op]) times[op] = elapsed;
        if (after >= before && after-before < counts[op]) counts[op] = after-before;
      }
    }
    for (int op = 0; op < 2; op++) printf("%s compute ms=%.6f GOPS=%.3f retired=%llu\n", names[op],
        times[op]*1e3, 512.0*rounds/times[op]/1e9, (unsigned long long)counts[op]);
    printf("compute speedup=%.3fx; eight independent accumulators = scalar oracle\n", times[1]/times[0]);
  }
  free(a); free(b); free(pa); free(pb); free(out); free(want); return 0;
}
