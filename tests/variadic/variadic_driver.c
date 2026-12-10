/* tests/variadic/run.sh (issue #57): the host side of tests/variadic/variadic.clvr, built with
 * `clever c --caps=host`. `va_probe` is a C variadic function that reads each argument back
 * with va_arg by its promoted type; main calls the program's exports and prints, one per line,
 * what the C side received:
 *
 *   probe    the values va_probe read (signed ones negative: promoted by their Clever type)
 *   format   the text snprintf wrote and its result
 *   create   the permission bits of the file `open(path, O_CREAT | .., mode)` created
 *
 * On Apple arm64 the variadic arguments are on the stack, the fixed ones in registers: a call
 * through a non-variadic prototype passes them in registers and va_arg reads stack garbage
 * (run.sh builds that control too, with `-DCONTROL`, and expects a mismatch there). */
#include <fcntl.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

uint64_t probe(uint32_t tag, uint8_t a, uint16_t b, uint32_t x, uint32_t d, uint64_t e, uint64_t f,
               bool g, const uint8_t *s);
uint32_t format(uint8_t *buf, const uint8_t *fmt, uint32_t a, uint64_t b, uint64_t x, const uint8_t *s);
uint32_t create(const uint8_t *path, uint32_t flags, uint32_t mode);

static int got_a, got_b, got_x, got_g;
static unsigned got_d;
static long long got_e;
static unsigned long long got_f;
static const char *got_s;

uint64_t va_probe(uint32_t tag, ...) {
  va_list ap;
  va_start(ap, tag);
  got_a = va_arg(ap, int);                  /* I8   -> int */
  got_b = va_arg(ap, int);                  /* U16  -> int */
  got_x = va_arg(ap, int);                  /* I32  -> int */
  got_d = va_arg(ap, unsigned);             /* U32  -> unsigned */
  got_e = va_arg(ap, long long);            /* I64 */
  got_f = va_arg(ap, unsigned long long);   /* U64 */
  got_g = va_arg(ap, int);                  /* Bool -> int */
  got_s = va_arg(ap, const char *);         /* &Array<U8, 8> -> pointer */
  va_end(ap);
  return (uint64_t)tag * 1000u;
}

int main(int argc, char **argv) {
  static const uint8_t word[8] = "clever";
  uint64_t r = probe(7, (uint8_t)-5, 65535, (uint32_t)-123456, 4000000000u,
                     (uint64_t)INT64_C(-9000000000000000000), UINT64_MAX, true, word);
  printf("probe %" PRIu64 ": a=%d b=%d x=%d d=%u e=%lld f=%llu g=%d s=%s\n", r, got_a, got_b,
         got_x, got_d, got_e, got_f, got_g, got_s == (const char *)word ? "same pointer" : "other pointer");
#ifndef CONTROL
  uint8_t buf[64];
  memset(buf, 'x', sizeof buf);
  static const uint8_t fmt[32] = "%d|%lld|%llu|%s";
  uint32_t n = format(buf, fmt, (uint32_t)-42, (uint64_t)INT64_C(-1234567890123), 18446744073709551615u, word);
  printf("format %d: %s\n", (int32_t)n, (const char *)buf);
  if (argc > 1) {
    uint8_t path[64] = {0};
    snprintf((char *)path, sizeof path, "%s", argv[1]);
    unlink(argv[1]);
    umask(0);
    int fd = (int32_t)create(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0640);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) != 0) { printf("create: failed\n"); return 1; }
    printf("create: mode %o\n", (unsigned)(st.st_mode & 07777));
    close(fd);
  }
#endif
  return 0;
}
