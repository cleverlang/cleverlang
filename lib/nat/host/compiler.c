// Keep the generated compiler and its heap in a single translation unit.
#include "compiler.c.inc"
#include <time.h>

uint64_t clever_io_clock_now(uint8_t *clock_cap) {
    (void)clock_cap;
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

// Clever Buf<U8> ABI. The shared empty handle has an immortal refcount.
static uint64_t empty[4] = {UINT64_C(1) << 62};
void nat_buffers(uint8_t **bufs, int dispose) {
    for (int i = 0; i < 3; ++i) {
        if (dispose && clv_ld64(bufs[i]) < empty[0]) clv_hfree(bufs[i]);
        bufs[i] = (uint8_t *)empty;
    }
}
