// Host allocation, packing, independent scalar oracle and timing; all measured GEMM
// arithmetic uses safe Clever (smeGemmI8 supplies the streaming hardware region). On macOS proc_pid_rusage supplies retired instructions.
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

void smmlaGemm(uint64_t, uint8_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
void sdotGemm(uint64_t, uint8_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
void smeGemm(uint64_t, uint8_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);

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
  uint8_t *pa = malloc(nn), *pb = malloc(nn), *sa = malloc(nn), *sb = malloc(nn);
  uint32_t *out = calloc(nn, 4), *want = calloc(nn, 4);
  if (!a || !b || !pa || !pb || !sa || !sb || !out || !want) return 2;
  uint32_t seed = 0x18aa;
  for (size_t i = 0; i < nn; i++) { a[i] = (int8_t)random32(&seed); b[i] = (int8_t)random32(&seed); }
  for (size_t p = 0; p < n/2; p++) for (size_t k = 0; k < n/8; k++)
    for (size_t r = 0; r < 2; r++) for (size_t j = 0; j < 8; j++) {
      pa[(p*(n/8)+k)*16+r*8+j] = (uint8_t)a[(2*p+r)*n+8*k+j];
      pb[(p*(n/8)+k)*16+r*8+j] = (uint8_t)b[(8*k+j)*n+2*p+r];
    }
  for (size_t p = 0; p < n/16; p++) for (size_t q = 0; q < n/4; q++)
    for (size_t r = 0; r < 16; r++) for (size_t t = 0; t < 4; t++) {
      sa[(p*(n/4)+q)*64+r*4+t] = (uint8_t)a[(16*p+r)*n+4*q+t];
      sb[(p*(n/4)+q)*64+r*4+t] = (uint8_t)b[(4*q+t)*n+16*p+r];
    }
  // Compute every output independently, including negative products; uint32 sums wrap.
  for (size_t i = 0; i < n; i++) for (size_t k = 0; k < n; k++)
    for (size_t j = 0; j < n; j++) want[i*n+j] += (uint32_t)((int32_t)a[i*n+k] * b[k*n+j]);
  typedef void (*kernel)(uint64_t, uint8_t*, uint64_t, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
  kernel kernels[] = {smmlaGemm, sdotGemm, smeGemm};
  const char *names[] = {"smmla", "sdot", "sme"};
  double best[] = {1e30, 1e30, 1e30}; uint64_t count[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
  for (int round = -1; round < reps; round++) for (int q = 0; q < 3; q++) {
    int op = (q + (round < 0 ? 0 : round)) % 3;
    memset(out, 0xa5, nn*4); // Detect a skipped/rejected kernel independently each trial.
    uint64_t before = instructions(); double start = seconds();
    kernels[op](n, (uint8_t *)out, nn, op == 2 ? sa : pa, nn, op == 2 ? sb : pb, nn);
    double elapsed = seconds() - start; uint64_t after = instructions();
    if (memcmp(out, want, nn*4)) { fprintf(stderr, "%s: incorrect GEMM\n", names[op]); return 1; }
    if (round >= 0) {
      if (elapsed < best[op]) best[op] = elapsed;
      if (after >= before && after-before < count[op]) count[op] = after-before;
    }
  }
  for (int op = 0; op < 3; op++)
    printf("%s N=%zu ms=%.6f GOPS=%.3f retired=%llu\n", names[op], n, best[op]*1e3,
           2.0*n*n*n/best[op]/1e9, (unsigned long long)count[op]);
  printf("N=%zu SME/SMMLA=%.3fx SME/SDOT=%.3fx; all %zu outputs = scalar oracle; warmup + %d rotating trials\n", n, best[0]/best[2], best[1]/best[2], nn, reps);
  free(a); free(b); free(pa); free(pb); free(sa); free(sb); free(out); free(want); return 0;
}
