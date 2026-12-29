// Leave a one-shot command without releasing its heap: the operating system takes it back.
#include <lean/lean.h>
extern int fflush(void *);
extern _Noreturn void _exit(int);

// `keep` is what the caller still holds, passed so that it is not released first.
lean_object *clever_fast_exit(uint32_t code, b_lean_obj_arg keep) {
    fflush(0);
    _exit((int)code);
}

// A checksum of a cache entry's bytes, 8 at a time: it finds a damaged file, not a forged one.
uint64_t clever_sum64(b_lean_obj_arg bytes) {
    const uint8_t *p = lean_sarray_cptr(bytes);
    size_t n = lean_sarray_size(bytes), i = 0;
    uint64_t h = 0x9E3779B97F4A7C15ull ^ n, w;
    for (; i + 8 <= n; i += 8) {
        __builtin_memcpy(&w, p + i, 8);
        h = (h ^ w) * 0xff51afd7ed558ccdull;
        h ^= h >> 29;
    }
    for (; i < n; i++) h = (h ^ p[i]) * 0xc4ceb9fe1a85ec53ull;
    return h ^ (h >> 32);
}

// zlib for the SAT certificates of the proof cache (Clever/Proof/Cache.lean). It is loaded with
// dlopen, as libLLVM is (clever_llvm_ffi.c): the linker Lean ships sees its own sysroot only,
// which has no libz. Without zlib certificates are stored as they are.
extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
#define NOW 2  // RTLD_NOW, on Linux and macOS

typedef unsigned long (*bound_fn)(unsigned long);
typedef int (*deflate_fn)(uint8_t *, unsigned long *, const uint8_t *, unsigned long, int);
typedef int (*inflate_fn)(uint8_t *, unsigned long *, const uint8_t *, unsigned long);
static bound_fn z_bound;
static deflate_fn z_deflate;
static inflate_fn z_inflate;
static int z_state;  // 0: not tried, 1: there, 2: not there

// Threads that race here store the same values.
static int zlib(void) {
    int s = __atomic_load_n(&z_state, __ATOMIC_ACQUIRE);
    if (s) return s == 1;
    static const char *names[] = { "/usr/lib/libz.1.dylib", "libz.so.1", "libz.so", "libz.dylib" };
    void *lib = 0;
    for (int i = 0; i < 4 && !lib; i++) lib = dlopen(names[i], NOW);
    bound_fn b = lib ? (bound_fn)dlsym(lib, "compressBound") : 0;
    deflate_fn d = lib ? (deflate_fn)dlsym(lib, "compress2") : 0;
    inflate_fn u = lib ? (inflate_fn)dlsym(lib, "uncompress") : 0;
    s = b && d && u ? 1 : 2;
    if (s == 1) {
        __atomic_store_n(&z_bound, b, __ATOMIC_RELAXED);
        __atomic_store_n(&z_deflate, d, __ATOMIC_RELAXED);
        __atomic_store_n(&z_inflate, u, __ATOMIC_RELAXED);
    }
    __atomic_store_n(&z_state, s, __ATOMIC_RELEASE);
    return s == 1;
}

// A frame: "CLZ1", the length of the data (8 bytes, little-endian), a zlib stream (which ends in
// a checksum of the data).
#define FRAME 12

// `bytes` in a frame, or `bytes` when that is not shorter.
lean_object *clever_zlib_compress(b_lean_obj_arg bytes) {
    size_t n = lean_sarray_size(bytes);
    if (n > FRAME && zlib()) {
        unsigned long m = z_bound(n);
        uint8_t *buf = __builtin_malloc(m);
        if (buf && z_deflate(buf, &m, lean_sarray_cptr(bytes), n, 3) == 0 && m + FRAME < n) {
            lean_object *out = lean_alloc_sarray(1, m + FRAME, m + FRAME);
            uint8_t *p = lean_sarray_cptr(out);
            __builtin_memcpy(p, "CLZ1", 4);
            for (int i = 0; i < 8; i++) p[4 + i] = (uint8_t)((uint64_t)n >> (8 * i));
            __builtin_memcpy(p + FRAME, buf, m);
            __builtin_free(buf);
            return out;
        }
        __builtin_free(buf);
    }
    lean_inc(bytes);
    return bytes;
}

// The data of a frame, `none` when it is damaged; bytes that are no frame are themselves.
lean_object *clever_zlib_decompress(b_lean_obj_arg bytes) {
    const uint8_t *p = lean_sarray_cptr(bytes);
    size_t n = lean_sarray_size(bytes);
    lean_object *data;
    if (n < 4 || __builtin_memcmp(p, "CLZ1", 4)) {
        lean_inc(bytes);
        data = bytes;
    } else {
        if (n <= FRAME || !zlib()) return lean_box(0);
        uint64_t size = 0;
        for (int i = 0; i < 8; i++) size |= (uint64_t)p[4 + i] << (8 * i);
        // deflate shrinks at most 1032 times: a longer length is a wrong one, not one to allocate
        if (size == 0 || size / 1032 > n) return lean_box(0);
        uint8_t *buf = __builtin_malloc(size);
        if (!buf) return lean_box(0);
        unsigned long m = size;
        if (z_inflate(buf, &m, p + FRAME, n - FRAME) != 0 || m != size) {
            __builtin_free(buf);
            return lean_box(0);
        }
        data = lean_alloc_sarray(1, size, size);
        __builtin_memcpy(lean_sarray_cptr(data), buf, size);
        __builtin_free(buf);
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, data);
    return some;
}
