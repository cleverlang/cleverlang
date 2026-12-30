/* cleverc on wasm32: the capability host (the native runtime/clever_io.c) over an in-memory
 * file system that the JavaScript host fills before the run and reads after it.
 *   imports  env.host_write(fd, ptr, len)   standard output (1) / error (2)
 *            env.host_exit(code)            exit (a trap)
 *   exports  w_alloc(n), w_arg(ptr, len), w_fs_put(path, plen, data, dlen),
 *            w_fs_get(path, plen) -> data pointer (0: none), w_fs_len(path, plen), w_main()
 * The core calls only the members below (Fs: size, open, read, write, close, entry). */
#include <stdint.h>
#include <stddef.h>
#include "clv_int128.c"

__attribute__((import_module("env"), import_name("host_write"))) void clv_host_write(int fd, const uint8_t *p, uint32_t n);
__attribute__((import_module("env"), import_name("host_exit"))) __attribute__((noreturn)) void clv_host_exit(int code);

/* ---- the little libc the generated C uses ---- */
void *memcpy(void *d, const void *s, size_t n) { __builtin_memcpy(d, s, n); return d; }
void *memmove(void *d, const void *s, size_t n) { __builtin_memmove(d, s, n); return d; }
void *memset(void *d, int c, size_t n) { __builtin_memset(d, c, n); return d; }
int memcmp(const void *a, const void *b, size_t n) {
  const volatile uint8_t *x = a, *y = b;
  for (size_t i = 0; i < n; i++) if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
  return 0;
}
size_t strlen(const char *s) { const volatile char *p = s; size_t n = 0; while (p[n]) n++; return n; }
int strcmp(const char *a, const char *b) {
  const volatile unsigned char *x = (const unsigned char *)a, *y = (const unsigned char *)b;
  while (*x && *x == *y) { x++; y++; }
  return (int)*x - (int)*y;
}
int strncmp(const char *a, const char *b, size_t n) {
  const volatile unsigned char *x = (const unsigned char *)a, *y = (const unsigned char *)b;
  for (size_t i = 0; i < n; i++) { if (x[i] != y[i] || !x[i]) return (int)x[i] - (int)y[i]; }
  return 0;
}
char *getenv(const char *name) { (void)name; return 0; }
void exit(int code) { clv_host_exit(code); }
void abort(void) { clv_host_exit(134); }
struct clv_wasm_file { int fd; };
static struct clv_wasm_file clv_w_out = { 1 }, clv_w_err = { 2 };
FILE *stdout = &clv_w_out, *stderr = &clv_w_err;
int fflush(FILE *f) { (void)f; return 0; }
size_t fwrite(const void *p, size_t sz, size_t n, FILE *f) { clv_host_write(f->fd, p, (uint32_t)(sz * n)); return n; }
int fputc(int c, FILE *f) { uint8_t b = (uint8_t)c; clv_host_write(f->fd, &b, 1); return c; }
/* %s, %d, %u, %llu, %%: what the runtime prints (traps, the heap report) */
static int clv_w_vfmt(int fd, const char *fmt, __builtin_va_list ap) {
  int n = 0;
  for (const char *p = fmt; *p; p++) {
    if (*p != '%') { clv_host_write(fd, (const uint8_t *)p, 1); n++; continue; }
    p++;
    while (*p == 'l' || *p == 'z') p++;
    if (*p == 's') { const char *s = __builtin_va_arg(ap, const char *); size_t k = strlen(s); clv_host_write(fd, (const uint8_t *)s, (uint32_t)k); n += (int)k; }
    else if (*p == 'd' || *p == 'u') {
      unsigned long long v = __builtin_va_arg(ap, unsigned long long);
      char buf[24]; int k = 0;
      do { buf[23 - k] = (char)('0' + v % 10); v /= 10; k++; } while (v);
      clv_host_write(fd, (const uint8_t *)buf + 24 - k, (uint32_t)k); n += k;
    } else if (*p == '%') { clv_host_write(fd, (const uint8_t *)"%", 1); n++; }
  }
  return n;
}
int printf(const char *fmt, ...) { __builtin_va_list ap; __builtin_va_start(ap, fmt); int n = clv_w_vfmt(1, fmt, ap); __builtin_va_end(ap); return n; }
int fprintf(FILE *f, const char *fmt, ...) { __builtin_va_list ap; __builtin_va_start(ap, fmt); int n = clv_w_vfmt(f->fd, fmt, ap); __builtin_va_end(ap); return n; }

/* ---- arguments ---- */
static int clv_io_argc;
static char **clv_io_argv;
uint64_t ioArgCount(void) { return (uint64_t)clv_io_argc; }
uint64_t ioArgLen(uint64_t i) { return i < (uint64_t)clv_io_argc ? strlen(clv_io_argv[i]) : 0; }
uint64_t ioArgByte(uint64_t i, uint64_t k) { return (uint8_t)clv_io_argv[i][k]; }
uint64_t ioEnvLen(uint8_t *p, uint64_t n) { (void)p; (void)n; return UINT64_MAX; }
uint64_t ioEnvByte(uint8_t *p, uint64_t n, uint64_t k) { (void)p; (void)n; (void)k; return 0; }

/* ---- the in-memory file system ---- */
#define CLV_W_FILES 4096
typedef struct { char *path; uint8_t *data; uint64_t len, cap; } clv_w_file;
static clv_w_file clv_w_fs[CLV_W_FILES];
static int clv_w_nfiles;
typedef struct { int file; int mode; uint64_t pos; } clv_w_handle;
static clv_w_handle clv_w_h[64];
static int clv_w_pathEq(const char *a, const uint8_t *p, uint64_t n) { return strlen(a) == n && memcmp(a, p, n) == 0; }
static int clv_w_find(const uint8_t *p, uint64_t n) {
  for (int i = 0; i < clv_w_nfiles; i++) if (clv_w_fs[i].path && clv_w_pathEq(clv_w_fs[i].path, p, n)) return i;
  return -1;
}
static int clv_w_create(const uint8_t *p, uint64_t n) {
  if (clv_w_nfiles >= CLV_W_FILES) return -1;
  clv_w_file *f = &clv_w_fs[clv_w_nfiles];
  f->path = (char *)clv_hrealloc(0, n + 1); memcpy(f->path, p, n); f->path[n] = 0;
  f->data = 0; f->len = 0; f->cap = 0;
  return clv_w_nfiles++;
}
static void clv_w_grow(clv_w_file *f, uint64_t need) {
  if (need <= f->cap) return;
  uint64_t c = f->cap ? f->cap * 2 : 256; while (c < need) c *= 2;
  f->data = clv_hrealloc(f->data, c); f->cap = c;
}
#define CLV_FAIL UINT64_MAX
uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) { (void)fs; int i = clv_w_find(p, n); return i < 0 ? CLV_FAIL : clv_w_fs[i].len; }
uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  (void)fs;
  int i = clv_w_find(p, n);
  if (mode == 0) { if (i < 0) return 0; }
  else { if (i < 0) i = clv_w_create(p, n); if (i < 0) return 0; if (mode == 1) clv_w_fs[i].len = 0; }
  for (int h = 0; h < 64; h++) if (clv_w_h[h].file == 0) {
    clv_w_h[h].file = i + 1; clv_w_h[h].mode = (int)mode; clv_w_h[h].pos = mode == 2 ? clv_w_fs[i].len : 0;
    return (uint64_t)h + 1;
  }
  return 0;
}
uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n) {
  (void)fs;
  if (h == 0 || h > 64 || !clv_w_h[h - 1].file) return CLV_FAIL;
  clv_w_handle *x = &clv_w_h[h - 1]; clv_w_file *f = &clv_w_fs[x->file - 1];
  uint64_t k = f->len > x->pos ? f->len - x->pos : 0; if (k > n) k = n;
  memcpy(buf, f->data + x->pos, k); x->pos += k; return k;
}
uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n) {
  (void)fs;
  if (h == 0 || h > 64 || !clv_w_h[h - 1].file) return CLV_FAIL;
  clv_w_handle *x = &clv_w_h[h - 1]; clv_w_file *f = &clv_w_fs[x->file - 1];
  clv_w_grow(f, x->pos + n); memcpy(f->data + x->pos, src, n); x->pos += n;
  if (x->pos > f->len) f->len = x->pos;
  return n;
}
uint64_t clever_fs_close(uint8_t *fs, uint64_t h) { (void)fs; if (h == 0 || h > 64) return CLV_FAIL; clv_w_h[h - 1].file = 0; return 0; }
uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  (void)fs;
  if (n == 0) return clv_w_nfiles > 0 ? 1 : 0;
  for (int i = 0; i < clv_w_nfiles; i++) {
    const char *q = clv_w_fs[i].path; uint64_t ql = strlen(q);
    if (ql > n + 1 && memcmp(q, p, n) == 0 && q[n] == '/') return 1;
  }
  return 0;
}
uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) { (void)fs; (void)p; (void)n; return 0; }
uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) { (void)fs; (void)p; (void)n; return CLV_FAIL; }
/* the k-th entry (in byte order) of directory p: files and subdirectories directly below it */
uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  (void)fs;
  const char *best = 0; uint64_t bestLen = 0; const char *prev = 0; uint64_t prevLen = 0;
  for (uint64_t r = 0; r <= k; r++) {
    best = 0;
    for (int i = 0; i < clv_w_nfiles; i++) {
      const char *q = clv_w_fs[i].path; uint64_t ql = strlen(q);
      const char *e; uint64_t el;
      if (n == 0) {
        if (ql == 0) continue;
        e = q; el = ql;
      } else {
        if (ql <= n + 1 || memcmp(q, p, n) != 0 || q[n] != '/') continue;
        e = q + n + 1; el = ql - n - 1;
      }
      for (uint64_t t = 0; t < el; t++) if (e[t] == '/') { el = t; break; }
      if (el == 0) continue;
      if (prev) { /* strictly after prev */
        uint64_t mn = el < prevLen ? el : prevLen; int c = memcmp(e, prev, mn);
        if (c < 0 || (c == 0 && el <= prevLen)) continue;
      }
      if (best) { uint64_t mn = el < bestLen ? el : bestLen; int c = memcmp(e, best, mn); if (c > 0 || (c == 0 && el >= bestLen)) continue; }
      best = e; bestLen = el;
    }
    if (!best) return CLV_FAIL;
    prev = best; prevLen = bestLen;
  }
  memcpy(name, best, bestLen < m ? bestLen : m);
  return bestLen;
}
void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_host_write((int)((uint64_t *)a0)[0], a1, (uint32_t)a2); }
void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clever_io_write(a0, a1, a2); clv_host_write((int)((uint64_t *)a0)[0], (const uint8_t *)"\n", 1); }
void clever_io_print_u64(uint8_t *a0, uint64_t a1) { (void)a0; printf("%llu\n", (unsigned long long)a1); }
uint64_t clever_io_read_byte(uint8_t *a0) { (void)a0; return 256; }
uint64_t clever_io_read(uint8_t *a0, uint8_t *buf, uint64_t n) { (void)a0; (void)buf; (void)n; return 0; }
uint64_t clever_io_clock_now(uint8_t *a0) { (void)a0; return 0; }
uint64_t clever_io_random(uint8_t *a0) { (void)a0; return 4; }

/* ---- the host's entry points ---- */
static char *clv_w_args[256];
static int clv_w_nargs = 1;
__attribute__((export_name("w_alloc"))) uint8_t *w_alloc(uint32_t n) { return clv_hrealloc(0, n); }
__attribute__((export_name("w_arg"))) void w_arg(uint8_t *p, uint32_t n) {
  char *a = (char *)clv_hrealloc(0, n + 1); memcpy(a, p, n); a[n] = 0;
  if (clv_w_nargs < 256) clv_w_args[clv_w_nargs++] = a;
}
__attribute__((export_name("w_fs_put"))) void w_fs_put(uint8_t *p, uint32_t pn, uint8_t *d, uint32_t dn) {
  int i = clv_w_find(p, pn); if (i < 0) i = clv_w_create(p, pn);
  if (i < 0) return;
  clv_w_fs[i].len = 0; clv_w_grow(&clv_w_fs[i], dn); memcpy(clv_w_fs[i].data, d, dn); clv_w_fs[i].len = dn;
}
__attribute__((export_name("w_fs_get"))) uint8_t *w_fs_get(uint8_t *p, uint32_t pn) { int i = clv_w_find(p, pn); return i < 0 ? 0 : clv_w_fs[i].data; }
__attribute__((export_name("w_fs_len"))) uint32_t w_fs_len(uint8_t *p, uint32_t pn) { int i = clv_w_find(p, pn); return i < 0 ? 0 : (uint32_t)clv_w_fs[i].len; }
int main(int argc, char **argv);
__attribute__((export_name("w_main"))) int w_main(void) { clv_w_args[0] = (char *)"cleverc"; return main(clv_w_nargs, clv_w_args); }
