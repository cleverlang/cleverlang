/* One measurement per process, for bench/crypto/pasta/bench.py (which alternates the
   processes) and for instruction counts under bench/crypto/pasta/icount.c.

     one gen DATA n                      write n points ([s]G, Zakura) and n scalars to DATA
     one field IMPL F OP N               IMPL clever|zakura, F fp|fq, OP mul|sq|tput:
                                         N operations, prints `- <ns per operation>`
     one msm IMPL DATA n c reps [tp wp]  IMPL clever|fixed|par|fixedpar|zakura|prepared: one
                                         warm-up MSM, then reps timed; prints `<result
                                         checksum> <ns per MSM>`. fixed: vesta_prepare
                                         (window c) outside the timing, then vesta_msm_fixed.
                                         par: vesta_msm_par with tp term parts and wp window
                                         ranges; fixedpar: vesta_msm_fixed_par with tp parts
                                         (threads: CLEVER_THREADS, Zakura RAYON_NUM_THREADS)
     one icount IMPL DATA n c            one MSM between two SIGUSR1 (ICOUNT_MARK=1 icount ...)

   The Clever Vesta and Pasta exports and Zakura's static library
   (bench/crypto/pasta/rust) are linked into each binary, with runtime/clever_rt.c
   (build with -DCLEVER_RT_FORCE_PTHREAD on macOS so that CLEVER_THREADS is the thread
   count); c is ignored by Zakura, which chooses its own window. bench.py sets
   RAYON_NUM_THREADS and CLEVER_THREADS to its --threads (1 by default). */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void fp_mul_chain(uint64_t*, const uint64_t*, uint32_t); void fp_sq_chain(uint64_t*, uint32_t);
void fp_mul_tput(uint64_t*, const uint64_t*, uint32_t);
void fq_mul_chain(uint64_t*, const uint64_t*, uint32_t); void fq_sq_chain(uint64_t*, uint32_t);
void fq_mul_tput(uint64_t*, const uint64_t*, uint32_t);
void rs_fp_mul_chain(uint64_t*, const uint64_t*, uint32_t); void rs_fp_sq_chain(uint64_t*, uint32_t);
void rs_fp_mul_tput(uint64_t*, const uint64_t*, uint32_t);
void rs_fq_mul_chain(uint64_t*, const uint64_t*, uint32_t); void rs_fq_sq_chain(uint64_t*, uint32_t);
void rs_fq_mul_tput(uint64_t*, const uint64_t*, uint32_t);
uint64_t vesta_msm_scratch_len(uint64_t, uint64_t);
_Bool vesta_msm(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*,
                uint64_t, uint64_t, uint64_t);
void vesta_to_mont(uint64_t*, uint64_t, uint64_t);
uint64_t vesta_fixed_table_len(uint64_t, uint64_t); uint64_t vesta_fixed_scratch_len(uint64_t, uint64_t);
void vesta_prepare(uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*, uint64_t, uint64_t, uint64_t);
_Bool vesta_msm_fixed(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*, uint64_t,
                      uint64_t, uint64_t);
uint64_t vesta_msm_par_scratch_len(uint64_t, uint64_t, uint64_t, uint64_t);
_Bool vesta_msm_par(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*, uint64_t,
                    uint64_t*, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t vesta_msm_fixed_par_scratch_len(uint64_t, uint64_t, uint64_t);
_Bool vesta_msm_fixed_par(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*,
                          uint64_t, uint64_t, uint64_t, uint64_t);
void rs_vesta_points(uint64_t*, size_t, uint64_t);
double rs_vesta_msm_bench(uint64_t*, const uint64_t*, const uint64_t*, size_t, uint32_t);
double rs_vesta_prepared_bench(uint64_t*, const uint64_t*, const uint64_t*, size_t, uint32_t);
uint32_t rs_vesta_msm_marked(uint64_t*, const uint64_t*, const uint64_t*, size_t, uint32_t,
                             void (*)(void));

static double now(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec;
}
static void mark(void) { raise(SIGUSR1); }
static void usage(void) { fprintf(stderr, "usage: see the comment at the top of one.c\n"); exit(2); }

/* a canonical field element below 2^254 (both moduli exceed it) from a seed */
static void elem(uint64_t* a, uint64_t s) {
  for (int i = 0; i < 4; i++) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; a[i] = s; }
  a[3] &= 0x3fffffffffffffffull;
}

static int field(int argc, char** argv) {
  if (argc < 6) usage();
  int rs = !strcmp(argv[2], "zakura"), q = !strcmp(argv[3], "fq");
  const char* op = argv[4];
  uint32_t n = (uint32_t)strtoul(argv[5], 0, 10);
  uint64_t x[16], y[4];
  for (int j = 0; j < 4; j++) elem(x + 4 * j, 1234567 + j);
  elem(y, 7654321);
  void (*chain)(uint64_t*, const uint64_t*, uint32_t) =
      rs ? (q ? rs_fq_mul_chain : rs_fp_mul_chain) : (q ? fq_mul_chain : fp_mul_chain);
  void (*sq)(uint64_t*, uint32_t) =
      rs ? (q ? rs_fq_sq_chain : rs_fp_sq_chain) : (q ? fq_sq_chain : fp_sq_chain);
  void (*tput)(uint64_t*, const uint64_t*, uint32_t) =
      rs ? (q ? rs_fq_mul_tput : rs_fp_mul_tput) : (q ? fq_mul_tput : fp_mul_tput);
  double t;
  if (!strcmp(op, "mul")) { chain(x, y, n / 8); t = now(); chain(x, y, n); }
  else if (!strcmp(op, "sq")) { sq(x, n / 8); t = now(); sq(x, n); }
  else if (!strcmp(op, "tput")) { tput(x, y, n / 32); t = now(); tput(x, y, n / 4); }
  else usage();
  t = now() - t;
  printf("- %.4f\n", t / n);
  return 0;
}

static uint64_t* load(const char* path, uint64_t n) {
  uint64_t* d = malloc(96 * n);
  FILE* f = fopen(path, "rb");
  if (!f || fread(d, 8, 12 * n, f) != 12 * n) { fprintf(stderr, "cannot read %s\n", path); exit(2); }
  fclose(f);
  return d;
}

static uint64_t checksum(const uint64_t* o, int id) {
  uint64_t h = id ? 1 : 0;
  for (int i = 0; i < 8; i++) h = (h ^ o[i]) * 0x100000001b3ull;
  return h;
}

int main(int argc, char** argv) {
  if (argc < 2) usage();
  if (!strcmp(argv[1], "field")) return field(argc, argv);
  if (!strcmp(argv[1], "gen")) {
    if (argc < 4) usage();
    uint64_t n = strtoull(argv[3], 0, 10);
    uint64_t* d = malloc(96 * n);
    rs_vesta_points(d, n, 42 + n);
    uint64_t x = 88172645463325252ull ^ n;           /* the scalars of msm.c */
    for (uint64_t i = 0; i < 4 * n; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; d[8 * n + i] = x; }
    for (uint64_t i = 0; i < n; i++) d[8 * n + 4 * i + 3] &= 0x3fffffffffffffffull;
    FILE* f = fopen(argv[2], "wb");
    if (!f || fwrite(d, 8, 12 * n, f) != 12 * n) { fprintf(stderr, "cannot write %s\n", argv[2]); return 2; }
    fclose(f);
    return 0;
  }
  int icount = !strcmp(argv[1], "icount");
  if (!icount && strcmp(argv[1], "msm")) usage();
  if (argc < (icount ? 6 : 7)) usage();
  const char* impl = argv[2];
  uint64_t n = strtoull(argv[4], 0, 10), c = strtoull(argv[5], 0, 10);
  uint32_t reps = icount ? 1 : (uint32_t)strtoul(argv[6], 0, 10);
  uint64_t* d = load(argv[3], n);
  uint64_t *p = d, *s = d + 8 * n, out[8] = {0};
  int id;
  double t = 0;
  if (!strcmp(impl, "clever")) {
    uint64_t* pm = malloc(64 * n);
    memcpy(pm, p, 64 * n);
    vesta_to_mont(pm, 8 * n, n);
    uint64_t L = vesta_msm_scratch_len(n, c);
    uint64_t* sc = calloc(L, 8);
    if (icount) {
      mark();
      id = vesta_msm(out, pm, 8 * n, s, 4 * n, sc, L, n, c);
      mark();
    } else {
      id = vesta_msm(out, pm, 8 * n, s, 4 * n, sc, L, n, c);
      t = now();
      for (uint32_t r = 0; r < reps; r++) vesta_msm(out, pm, 8 * n, s, 4 * n, sc, L, n, c);
      t = (now() - t) / reps;
    }
  } else if (!strcmp(impl, "fixed")) {
    uint64_t* pm = malloc(64 * n);
    memcpy(pm, p, 64 * n);
    vesta_to_mont(pm, 8 * n, n);
    uint64_t T = vesta_fixed_table_len(n, c), L = vesta_fixed_scratch_len(n, c);
    uint64_t *tb = calloc(T, 8), *sc = calloc(L, 8);
    vesta_prepare(tb, T, pm, 8 * n, sc, L, n, c);
    if (icount) {
      mark();
      id = vesta_msm_fixed(out, tb, T, s, 4 * n, sc, L, n, c);
      mark();
    } else {
      id = vesta_msm_fixed(out, tb, T, s, 4 * n, sc, L, n, c);
      t = now();
      for (uint32_t r = 0; r < reps; r++) vesta_msm_fixed(out, tb, T, s, 4 * n, sc, L, n, c);
      t = (now() - t) / reps;
    }
  } else if (!strcmp(impl, "par")) {
    uint64_t tp = argc > 7 ? strtoull(argv[7], 0, 10) : 1, wp = argc > 8 ? strtoull(argv[8], 0, 10) : 1;
    uint64_t* pm = malloc(64 * n);
    memcpy(pm, p, 64 * n);
    vesta_to_mont(pm, 8 * n, n);
    uint64_t L = vesta_msm_par_scratch_len(n, c, tp, wp);
    uint64_t *sc = calloc(L, 8), *pre = calloc(22 * n, 8);
    id = vesta_msm_par(out, pm, 8 * n, s, 4 * n, pre, 22 * n, sc, L, n, c, tp, wp);
    t = now();
    for (uint32_t r = 0; r < reps; r++)
      vesta_msm_par(out, pm, 8 * n, s, 4 * n, pre, 22 * n, sc, L, n, c, tp, wp);
    t = (now() - t) / reps;
  } else if (!strcmp(impl, "fixedpar")) {
    uint64_t tp = argc > 7 ? strtoull(argv[7], 0, 10) : 1;
    uint64_t* pm = malloc(64 * n);
    memcpy(pm, p, 64 * n);
    vesta_to_mont(pm, 8 * n, n);
    uint64_t T = vesta_fixed_table_len(n, c), L0 = vesta_fixed_scratch_len(n, c);
    uint64_t L = vesta_msm_fixed_par_scratch_len(n, c, tp);
    uint64_t *tb = calloc(T, 8), *sc = calloc(L > L0 ? L : L0, 8);
    vesta_prepare(tb, T, pm, 8 * n, sc, L0, n, c);
    id = vesta_msm_fixed_par(out, tb, T, s, 4 * n, sc, L, n, c, tp);
    t = now();
    for (uint32_t r = 0; r < reps; r++) vesta_msm_fixed_par(out, tb, T, s, 4 * n, sc, L, n, c, tp);
    t = (now() - t) / reps;
  } else if (!strcmp(impl, "zakura") || !strcmp(impl, "prepared")) {
    int prep = !strcmp(impl, "prepared");
    if (icount) {
      id = (int)rs_vesta_msm_marked(out, p, s, n, prep, mark);
    } else {
      /* one warm-up call, then the timed one; both write the result (the identity leaves
         out untouched, which the checksum's id bit distinguishes only for Clever) */
      if (prep) { rs_vesta_prepared_bench(out, p, s, n, 1); t = rs_vesta_prepared_bench(out, p, s, n, reps); }
      else { rs_vesta_msm_bench(out, p, s, n, 1); t = rs_vesta_msm_bench(out, p, s, n, reps); }
      id = 0;
      for (int i = 0; i < 8; i++) id |= out[i] != 0;
      id = !id;
    }
  } else usage();
  printf("%016llx %.1f\n", (unsigned long long)checksum(out, id), t);
  return 0;
}
