// Single-threaded host for one compiled NatIR image. All OS privileges live here.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <setjmp.h>
#include <sys/mman.h>
#include <pthread.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#endif
#include "runtime.inc"

extern char **environ;
extern uint64_t clever_io_clock_now(uint8_t *);
extern uint64_t natCompile(uint8_t *, const uint8_t *, uint64_t, const uint8_t *, uint64_t,
                           const uint8_t *, uint8_t *, uint8_t *, uint8_t *);
extern void nat_buffers(uint8_t **, int);

// Track anonymous heap mappings, including direct allocations left live on a trap.
struct region { void *base; size_t length; struct region *next; };
static _Thread_local struct region *heap;
static _Thread_local jmp_buf boundary;
static _Thread_local uint64_t status;

static void leave(uint64_t code) {
    status = code;
    longjmp(boundary, 1);
}
static uintptr_t map_heap(size_t n) {
    struct region *r = malloc(sizeof *r);
    if (!r) return UINTPTR_MAX;
    void *p = mmap(NULL, n, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0);
    if (p == MAP_FAILED) { free(r); return UINTPTR_MAX; }
    *r = (struct region){p, n, heap};
    heap = r;
    return (uintptr_t)p;
}
static uint64_t unmap_heap(void *p, size_t n) {
    for (struct region **link = &heap; *link; link = &(*link)->next) {
        struct region *r = *link;
        if (r->base == p && r->length == n) {
            *link = r->next;
            free(r);
            return munmap(p, n);
        }
    }
    return UINT64_MAX;
}
static uint64_t invoke(void *entry, size_t argc, char **argv) {
    if (!setjmp(boundary))
        status = ((uint64_t (*)(size_t, char **))entry)(argc, argv);
    while (heap) unmap_heap(heap->base, heap->length);
    return status;
}

static uint64_t length(const uint8_t *buf) {
    uint64_t n;
    memcpy(&n, buf + 8, 8);
    return n;
}

static uint32_t iteration(const char *ir, size_t argc, char **argv, int report, uint32_t rows) {
    // Demand-paged reservations. Check ADRP reach for the whole pair before
    // relocation. Mutable data never shares a writable page with instructions.
    const size_t limit = 64u << 20;
    int prot = PROT_READ | PROT_WRITE, flags = MAP_PRIVATE | MAP_ANON;
#ifdef __APPLE__
    const uint64_t target = 0;
    flags |= MAP_JIT;
    prot |= PROT_EXEC;
    if (!pthread_jit_write_protect_supported_np()) {
        fprintf(stderr, "JIT thread protection unavailable\n");
        return 2;
    }
#else
    const uint64_t target = 2;
#endif
    uint64_t start = clever_io_clock_now(NULL);
    uint8_t *text = mmap(NULL, limit, prot, flags, -1, 0);
    if (text == MAP_FAILED) { perror("jit mmap"); return 2; }
    uint8_t *data = mmap(NULL, limit, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0);
    uint32_t rc = 2;
    uint8_t *buf[3];
    nat_buffers(buf, 0);
    if (data == MAP_FAILED) { perror("jit data"); goto done; }
    uintptr_t x = (uintptr_t)text, y = (uintptr_t)data;
    if ((x > y ? x-y : y-x) > (UINT64_C(1)<<32) - limit) {
        fprintf(stderr, "JIT data beyond ADRP reach\n");
        goto done;
    }
    uint64_t config[] = {target, x, y, limit, (uintptr_t)leave,
                         (uintptr_t)map_heap, (uintptr_t)unmap_heap};
    uint64_t clock_cap = 0;
    uint64_t entry = natCompile((uint8_t *)&clock_cap, (const uint8_t *)ir, strlen(ir),
        runtime, runtime_len, (const uint8_t *)config, (uint8_t *)&buf[0],
        (uint8_t *)&buf[1], (uint8_t *)&buf[2]);
    uint64_t compiled = clever_io_clock_now(NULL);
    size_t n = length(buf[0]);
    if (n > limit || entry >= n || (entry & 3) || length(buf[1]) > limit) {
        fwrite(buf[2]+32, 1, length(buf[2]), stderr);
        fprintf(stderr, "JIT compilation failed\n");
        goto done;
    }
    memcpy(data, buf[1]+32, length(buf[1]));
    // The relocator already patched the staging bytes at their final VAs.
#ifdef __APPLE__
    pthread_jit_write_protect_np(0);
    memcpy(text, buf[0]+32, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(text, n);
#else
    memcpy(text, buf[0]+32, n);
    if (mprotect(text, limit, PROT_READ|PROT_EXEC)) { perror("jit mprotect"); goto done; }
    __builtin___clear_cache((char *)text, (char *)text+n);
#endif
    uint64_t ready = clever_io_clock_now(NULL);
    if (!rows) {
        rc = invoke(text+entry, argc, argv) & 255;
    } else {
        // The indexed call harness is process-independent. Restore BSS and
        // initialized globals between calls, even after a non-local exit.
        char index[16];
        if (argc != 2) goto done;
        for (uint32_t i = 0; i < rows; ++i) {
            if (i) {
                if (mmap(data, limit, PROT_READ|PROT_WRITE,
                         MAP_FIXED|MAP_PRIVATE|MAP_ANON, -1, 0) == MAP_FAILED) {
                    perror("jit reset"); goto done;
                }
                memcpy(data, buf[1]+32, length(buf[1]));
            }
            snprintf(index, sizeof index, "%u", i);
            argv[1] = index;
            unsigned result = invoke(text+entry, argc, argv) & 255;
            if (printf("%c%u%c", 0, result, 0) < 0 || fflush(stdout)) goto done;
        }
        rc = 0;
    }
    uint64_t end = clever_io_clock_now(NULL);
    if (report) fprintf(stderr, "jit_ns compile_reloc=%llu install=%llu execute=%llu total=%llu\n",
        (unsigned long long)(compiled-start), (unsigned long long)(ready-compiled),
        (unsigned long long)(end-ready), (unsigned long long)(end-start));
done:
    nat_buffers(buf, 1);
    if (data != MAP_FAILED) munmap(data, limit);
    munmap(text, limit);
    return rc;
}

uint32_t nat_run(const char *ir, size_t argc, char **args, uint32_t repeat, uint32_t rows) {
    size_t ne = 0;
    while (environ[ne]) ++ne;
    char **argv = calloc(argc + ne + 2, sizeof *argv);
    if (!argv) return 2;
    memcpy(argv, args, argc * sizeof *args);
    memcpy(argv+argc+1, environ, ne * sizeof *args);
    uint32_t rc = 0;
    for (uint32_t i = 0; i < (repeat ? repeat : 1); ++i) {
        rc = iteration(ir, argc, argv, repeat != 0, rows);
        if (rc) break;
    }
    free(argv);
    return rc;
}
