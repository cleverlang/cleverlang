/* Only appended to an executable that exercises NativeAddon. */
#include <dlfcn.h>
#include <stdint.h>
#include <string.h>

static void clv_addon_advance(uint8_t *cap) {
  uint64_t n;
  memcpy(&n, cap + 8, 8);
  ++n;
  memcpy(cap + 8, &n, 8);
}

static int clv_addon_name(char *dst, const uint8_t *s, uint64_t len) {
  if (!len || len >= 4096 || memchr(s, 0, len)) return 0;
  memcpy(dst, s, len);
  dst[len] = 0;
  return 1;
}

static _Thread_local uint64_t clv_addon_init;
void clever_addon_register(uint8_t *module) {
  memcpy(&clv_addon_init, module + 16, 8);
}
uint64_t clever_addon_registration(uint8_t *cap) {
  clv_addon_advance(cap);
  uint64_t init = clv_addon_init;
  clv_addon_init = 0;
  return init;
}
uint64_t clever_addon_open(uint8_t *cap, uint8_t *s, uint64_t len) {
  clv_addon_advance(cap);
  clv_addon_init = 0;
  char path[4096];
  return clv_addon_name(path, s, len) ? (uintptr_t)dlopen(path, RTLD_NOW | RTLD_LOCAL) : 0;
}
uint64_t clever_addon_sym(uint8_t *cap, uint64_t h, uint8_t *s, uint64_t len) {
  clv_addon_advance(cap);
  char name[4096];
  return h && clv_addon_name(name, s, len) ? (uintptr_t)dlsym((void *)(uintptr_t)h, name) : 0;
}
uint64_t clever_addon_call(uint8_t *cap, uint64_t fn, uint64_t env, uint64_t arg) {
  clv_addon_advance(cap);
  typedef void *(*callback)(void *, void *);
  return fn ? (uintptr_t)((callback)(uintptr_t)fn)((void *)(uintptr_t)env, (void *)(uintptr_t)arg) : 0;
}
uint64_t clever_addon_close(uint8_t *cap, uint64_t h) {
  clv_addon_advance(cap);
  return h && !dlclose((void *)(uintptr_t)h) ? 0 : UINT64_MAX;
}
uint64_t clever_addon_address(uint8_t *cap) {
  clv_addon_advance(cap);
  return (uintptr_t)cap;
}
uint64_t clever_addon_pin(uint8_t *cap, uint8_t *p, uint64_t n) {
  clv_addon_advance(cap);
  return n ? (uintptr_t)p : 0;
}
uint64_t clever_addon_read(uint8_t *cap, uint64_t p, uint64_t width) {
  clv_addon_advance(cap);
  uint64_t v = 0;
  if (p && (width == 1 || width == 4 || width == 8)) memcpy(&v, (void *)(uintptr_t)p, width);
  return v;
}
void clever_addon_write(uint8_t *cap, uint64_t p, uint64_t width, uint64_t v) {
  clv_addon_advance(cap);
  if (p && (width == 1 || width == 4 || width == 8)) memcpy((void *)(uintptr_t)p, &v, width);
}
