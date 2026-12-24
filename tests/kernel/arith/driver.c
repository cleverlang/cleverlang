// Sweeps the strict fixtures of strict_arith.clvr over edge-case inputs. Built from C compiled
// with `--check-elisions -DCLEVER_CHECK_ASSUMES` under ASan + UBSan: every guard Flow removed
// is checked at run time, every buffer is allocated at its exact length, and each result is
// compared with a reference written here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint32_t tensorAt(const uint8_t *buf, uint64_t len, uint64_t rows, uint64_t cols, uint64_t r, uint64_t c);
uint64_t ringNext(const uint8_t *ring, uint64_t len, uint64_t head, uint64_t cap);
uint32_t pageSlot(const uint8_t *pages, uint64_t len, uint64_t off, uint64_t page);
uint64_t blocks32(uint64_t n);
uint8_t nibble(const uint8_t *tbl, uint64_t len, uint64_t b);

static int fails = 0;
static unsigned long calls = 0;
#define EXPECT(got, want, ...) do { calls++; if ((uint64_t)(got) != (uint64_t)(want)) { \
  fails++; fprintf(stderr, __VA_ARGS__); fprintf(stderr, ": got %llu want %llu\n", \
  (unsigned long long)(got), (unsigned long long)(want)); } } while (0)

static const uint64_t edges[] = {0, 1, 2, 3, 7, 31, 32, 33, 255, 4095, 65535, 65536, 65537,
  4294967295ull, 4294967296ull, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFF00000000ull,
  0xFFFFFFFF00000001ull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull};
#define NE (sizeof edges / sizeof edges[0])

int main(void) {
  // 2D tensor: every small shape, every in- and out-of-range coordinate, and huge shapes
  for (uint64_t rows = 0; rows <= 9; rows++)
    for (uint64_t cols = 0; cols <= 9; cols++)
      for (uint64_t extra = 0; extra <= 1; extra++) {
        uint64_t len = rows * cols + extra;
        uint32_t *buf = malloc(len ? len * 4 : 1);
        for (uint64_t k = 0; k < len; k++) buf[k] = (uint32_t)(k * 2654435761u);
        for (uint64_t r = 0; r <= rows + 2; r++)
          for (uint64_t c = 0; c <= cols + 2; c++) {
            uint32_t want = (r < rows && c < cols) ? buf[r * cols + c] : 0;
            EXPECT(tensorAt((const uint8_t *)buf, len, rows, cols, r, c), want,
                   "tensorAt(%llu,%llu,%llu,%llu)", (unsigned long long)rows,
                   (unsigned long long)cols, (unsigned long long)r, (unsigned long long)c);
          }
        for (size_t i = 0; i < NE; i++)
          for (size_t j = 0; j < NE; j++)
            EXPECT(tensorAt((const uint8_t *)buf, len, edges[i], edges[j], edges[j], edges[i]),
                   (edges[i] <= 65536 && edges[j] <= 65536 && edges[i] * edges[j] <= len &&
                    edges[j] < edges[i] && edges[i] < edges[j]) ? 1 : 0, "tensorAt edge");
        free(buf);
      }
  // ring buffer: every capacity up to the length, every head including the wrap at 2^64 - 1
  for (uint64_t len = 0; len <= 12; len++) {
    uint64_t *ring = malloc(len ? len * 8 : 1);
    for (uint64_t k = 0; k < len; k++) ring[k] = k * 1000003u + 7;
    for (uint64_t cap = 0; cap <= len + 2; cap++)
      for (size_t i = 0; i < NE; i++) {
        uint64_t head = edges[i];
        uint64_t want = (cap == 0 || cap > len) ? 0 : ring[(head + 1) % cap];
        EXPECT(ringNext((const uint8_t *)ring, len, head, cap), want, "ringNext(len %llu, cap %llu)",
               (unsigned long long)len, (unsigned long long)cap);
      }
    free(ring);
  }
  // page split: every offset around each page boundary
  for (uint64_t len = 0; len <= 6; len++) {
    uint32_t *pages = malloc(len ? len * 4 : 1);
    for (uint64_t k = 0; k < len; k++) pages[k] = (uint32_t)(k + 100);
    const uint64_t sizes[] = {0, 1, 2, 3, 512, 4096, 65536, 65537, 0xFFFFFFFFFFFFFFFFull};
    for (size_t s = 0; s < sizeof sizes / sizeof sizes[0]; s++) {
      uint64_t page = sizes[s];
      for (uint64_t k = 0; k <= len + 1; k++)
        for (int d = -1; d <= 1; d++) {
          uint64_t off = k * page + (uint64_t)(int64_t)d;
          int ok = page != 0 && page <= 65536 && off < len * page;
          EXPECT(pageSlot((const uint8_t *)pages, len, off, page), ok ? pages[off / page] : 0,
                 "pageSlot(len %llu, off %llu, page %llu)", (unsigned long long)len,
                 (unsigned long long)off, (unsigned long long)page);
        }
      for (size_t i = 0; i < NE; i++) {
        uint64_t off = edges[i];
        int ok = page != 0 && page <= 65536 && off < len * page;
        EXPECT(pageSlot((const uint8_t *)pages, len, off, page), ok ? pages[off / page] : 0,
               "pageSlot edge");
      }
    }
    free(pages);
  }
  // alignment: every edge value
  for (size_t i = 0; i < NE; i++) {
    uint64_t n = edges[i];
    EXPECT(blocks32(n), n > 0xFFFFFFFF00000000ull ? 0 : (n + 31) / 32, "blocks32(%llu)",
           (unsigned long long)n);
  }
  // mask index: a table of exactly 16 entries and every byte value of b
  uint8_t *tbl = malloc(16);
  for (int k = 0; k < 16; k++) tbl[k] = (uint8_t)(k * 17);
  for (uint64_t b = 0; b < 512; b++) EXPECT(nibble(tbl, 16, b), tbl[b & 15], "nibble(%llu)", (unsigned long long)b);
  for (size_t i = 0; i < NE; i++) EXPECT(nibble(tbl, 16, edges[i]), tbl[edges[i] & 15], "nibble edge");
  EXPECT(nibble(tbl, 15, 3), 0, "nibble short table");
  free(tbl);
  printf("%lu calls, %d mismatches\n", calls, fails);
  return fails != 0;
}
