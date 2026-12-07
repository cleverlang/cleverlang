#include <inttypes.h>
#include <libproc.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <unistd.h>

uint64_t benchMul(uint64_t n, const uint8_t *a, const uint8_t *b);
uint64_t benchSqr(uint64_t n, const uint8_t *a, const uint8_t *b);

static uint64_t cycles(void) {
  struct rusage_info_v4 usage;
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&usage) || !usage.ri_cycles) {
    fputs("CPU cycle counter unavailable\n", stderr);
    exit(1);
  }
  return usage.ri_cycles;
}

int main(void) {
  static const uint64_t a[4] = {0x1840880d75fca11e, 0xf8aa891ad9958102,
                                0x94d4423db08b3801, 0xcf10b667af170ffe};
  static const uint64_t b[4] = {0xa1538fe517cbb208, 0x57cd02a8f2772e6a,
                                0xdeab8889991fcb47, 0x14148e23c83823cf};
  const uint64_t iterations = 1u << 20;
  const int repeats = 7;
  const struct { const char *name; uint64_t (*run)(uint64_t, const uint8_t *, const uint8_t *); } ops[] = {
    {"mul256", benchMul}, {"sqr256", benchSqr}
  };
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
  for (size_t op = 0; op < sizeof ops / sizeof ops[0]; ++op) {
    ops[op].run(iterations >> 3, (const uint8_t *)a, (const uint8_t *)b);
    uint64_t elapsed[7], digest = 0;
    for (int i = 0; i < repeats; ++i) {
      uint64_t start = cycles();
      digest = ops[op].run(iterations, (const uint8_t *)a, (const uint8_t *)b);
      elapsed[i] = cycles() - start;
    }
    for (int i = 1; i < repeats; ++i) {
      uint64_t v = elapsed[i];
      int j = i;
      while (j > 0 && elapsed[j - 1] > v) { elapsed[j] = elapsed[j - 1]; --j; }
      elapsed[j] = v;
    }
    printf("%s %.2f %.2f %016" PRIx64 "\n", ops[op].name,
           (double)elapsed[repeats / 2] / iterations, (double)elapsed[0] / iterations, digest);
  }
  return 0;
}
