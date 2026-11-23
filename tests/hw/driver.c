/* Driver for tests/hw/intrinsics.clv (tests/hw/run.sh): `driver NAME IN OUT` reads the
   records of file IN, applies the byte-buffer export hw_NAME to all of them and writes the
   results to file OUT. Exit 2 on a usage or I/O error. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void hw_sha256Rounds4(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_sha256Sched4(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_sha512Rounds2(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_sha512Sched2(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_clmulLo(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_clmulHi(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_crc32u8(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_crc32u32(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_crc32u64(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);
void hw_udotU8(uint8_t *out, uint64_t out_len, const uint8_t *inp, uint64_t inp_len);

static const struct {
  const char *name;
  void (*fn)(uint8_t *, uint64_t, const uint8_t *, uint64_t);
  size_t in, out; /* bytes per record */
} TABLE[] = {
  {"sha256Rounds4", hw_sha256Rounds4, 48, 32},
  {"sha256Sched4", hw_sha256Sched4, 64, 16},
  {"sha512Rounds2", hw_sha512Rounds2, 80, 64},
  {"sha512Sched2", hw_sha512Sched2, 80, 16},
  {"clmulLo", hw_clmulLo, 32, 16},
  {"clmulHi", hw_clmulHi, 32, 16},
  {"crc32u8", hw_crc32u8, 5, 4},
  {"crc32u32", hw_crc32u32, 8, 4},
  {"crc32u64", hw_crc32u64, 12, 4},
  {"udotU8", hw_udotU8, 48, 16},
};

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: driver NAME IN OUT\n"); return 2; }
  for (size_t k = 0; k < sizeof TABLE / sizeof TABLE[0]; k++) {
    if (strcmp(argv[1], TABLE[k].name)) continue;
    FILE *f = fopen(argv[2], "rb");
    if (!f) { perror(argv[2]); return 2; }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *inp = malloc((size_t)n + 1);
    if (fread(inp, 1, (size_t)n, f) != (size_t)n) { perror(argv[2]); return 2; }
    fclose(f);
    size_t recs = (size_t)n / TABLE[k].in, olen = recs * TABLE[k].out;
    uint8_t *out = calloc(olen + 1, 1);
    TABLE[k].fn(out, olen, inp, (uint64_t)n);
    f = fopen(argv[3], "wb");
    if (!f || fwrite(out, 1, olen, f) != olen) { perror(argv[3]); return 2; }
    fclose(f);
    free(inp);
    free(out);
    return 0;
  }
  fprintf(stderr, "unknown intrinsic %s\n", argv[1]);
  return 2;
}
