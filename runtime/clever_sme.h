/* SME implementation of the safe 16x16 signed-byte tile in Prelude/hw.clvr.
 * All indexing is bounded by complete panels and the fixed output extent.
 * ACLE owns streaming transitions and ZA preservation. No allocation or calls
 * from the streaming compute loop. Requires SME (SMOPA), not SME2-only opcodes.
 */
#if defined(__ARM_FEATURE_SME) && !defined(CLEVER_NO_HW)
#include <arm_sme.h>
__arm_new("za") __arm_locally_streaming
static void clv_sme_gemm_i8(uint8_t *out, const uint8_t *lhs, uint64_t lhs_len,
                            const uint8_t *rhs, uint64_t rhs_len) {
  uint64_t panels = lhs_len / 64 == rhs_len / 64 ? lhs_len / 64 : 0;
  /* Fixed API tile, scalable implementation: works even when SVL != 512 bits. */
  uint64_t width = svcntsw();
  for (uint64_t rb = 0; rb < 16; rb += width) {
    uint64_t rows = 16 - rb < width ? 16 - rb : width;
    svbool_t pr = svwhilelt_b8((uint64_t)0, rows * 4);
    for (uint64_t cb = 0; cb < 16; cb += width) {
      uint64_t cols = 16 - cb < width ? 16 - cb : width;
      svbool_t pc = svwhilelt_b8((uint64_t)0, cols * 4);
      svbool_t pw = svwhilelt_b32((uint64_t)0, cols);
      svzero_za();
      for (uint64_t q = 0; q < panels; q++) {
        svint8_t a = svld1_s8(pr, (const int8_t *)(lhs + q * 64 + rb * 4));
        svint8_t b = svld1_s8(pc, (const int8_t *)(rhs + q * 64 + cb * 4));
        svmopa_za32_s8_m(0, pr, pc, a, b);
      }
      for (uint32_t r = 0; r < rows; r++)
        svst1_hor_za32(0, r, pw, out + ((rb + r) * 16 + cb) * 4);
    }
  }
}
#endif
