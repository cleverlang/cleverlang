/* Secret erasure (SPEC-v1 §9.7), run by tests/sec/run.sh: call `seal` of tests/sec/zeroize.clvr,
 * then read the stack below the caller (where the call's frames were) and count the 8-byte
 * words that are words of the expanded key `seal` kept in its frame. The build of
 * `clever c` (default) must leave none; the `--no-zeroize-secrets` build is the control,
 * which shows that the frame did hold them (otherwise the test proves nothing).
 *
 *   zeroize_driver clean      exit 0 iff no word is found
 *   zeroize_driver residue    exit 0 iff some word is found
 *
 * -DSEAL=sealDeep -DSCAN_BYTES=262144: tests/sec/zeroize_deep.clvr, whose key lies about
 * 96 KiB below the caller, deeper than a static 64 KiB erasure reaches.
 *
 * Reading the stale stack is outside ISO C; it is what an attacker who can read this
 * memory later (a core dump, a later bug) sees. Built at -O1 with the generated C at -O3. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifndef SEAL
#define SEAL seal
#endif
void SEAL(uint8_t *out, const uint8_t *key);

#ifndef SCAN_BYTES
#define SCAN_BYTES 65536
#endif
#define NPAT 64

static uint64_t pats[NPAT];

static __attribute__((noinline)) int scan(void) {
  volatile uint64_t *p = (volatile uint64_t *)__builtin_alloca(SCAN_BYTES);
  int hits = 0;
  for (size_t w = 0; w < SCAN_BYTES / 8; w++) {
    uint64_t v = p[w];
    for (int k = 0; k < NPAT; k++) hits += v == pats[k];
  }
  return hits;
}

static __attribute__((noinline)) void call(uint8_t *out, const uint8_t *key) { SEAL(out, key); }

int main(int argc, char **argv) {
  const uint64_t key[4] = {0x0123456789abcdefULL, 0xfedcba9876543210ULL, 0x0f1e2d3c4b5a6978ULL,
                           0x8796a5b4c3d2e1f0ULL};
  for (uint64_t i = 0; i < NPAT; i++) pats[i] = key[i & 3] ^ (i * 0x9E3779B97F4A7C15ULL);
  uint8_t out[32], kb[32];
  memcpy(kb, key, 32);
  call(out, kb);
  int hits = scan();
  int want_clean = argc > 1 && strcmp(argv[1], "clean") == 0;
  printf("%s: %d words of the expanded key left in the %d bytes below the caller\n",
         want_clean ? "default build" : "--no-zeroize-secrets build", hits, SCAN_BYTES);
  return want_clean ? hits != 0 : hits == 0;
}
