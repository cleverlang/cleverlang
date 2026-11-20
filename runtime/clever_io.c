/* Clever standard capabilities, C host (SPEC-v3 §4.4, §4.9): the members of
 * Clever/Prelude/io.clv for a native executable (`clever c F.clv --exe -o F`, which appends
 * this file and an entry point to the program's C). Each function receives the address of
 * its capability's model value and keeps it up to date, as the interpreter's host functions
 * do (Clever/Flow/Interp.lean, `ioCall`): OutLog {stream, bytes, lines}, InPos {stream, pos},
 * ClockAt {next, stream}, RngAt {next}, each field a little-endian 64-bit word.
 *
 * Clock and randomness: with CLEVER_CLOCK=T set, the n-th reading is T + n; with
 * CLEVER_SEED=S set, the n-th random word is SplitMix64 of S + (n + 1) * 0x9E3779B97F4A7C15
 * (both as in the interpreter, `clever run --clock T --seed S`). Otherwise the clock is
 * CLOCK_MONOTONIC in nanoseconds and the words come from the operating system.
 *
 * A `&Bytes` argument of an extern is `(ptr, len)`, as for every v1 slice (SPEC-v3 §2.4).
 *
 * Files (`Fs`, model FsAt {dir, ro, ops}): confined to the run's root, CLEVER_ROOT or else the
 * current directory; a path is relative, its components neither empty, `.` nor `..` (as in the
 * interpreter). Directory handle 0 is the root, `under` adds one per directory.
 * Network (`Net`, model NetAt {stream, ops}): TCP over IPv4, listeners on the loopback
 * interface; handles are file descriptors + 1. With CLEVER_NET=FILE set, the network is the
 * oracle the interpreter runs (`clever run --net FILE`): one peer per line of FILE, in the
 * order connections are made, its sends written to standard error as `net H: <bytes>`.
 * Readiness (SPEC-v3 §4.13, amended 2026-11-13): `poller` is a kqueue (epoll on Linux), `watch`
 * makes a handle non-blocking and sets what the poller reports for it, `wait` fills 16-byte
 * events (handle, flags: 1 readable, 2 writable, 4 the peer closed, 8 an error). On a
 * non-blocking handle `recv`, `send` and `accept` answer CLV_AGAIN / 0 instead of blocking.
 * Under the oracle a listener is readable while peers are left, a watched connection is
 * readable (and writable, when asked) until it is closed, and `wait` answers CLV_FAIL when no
 * watched handle will ever be ready (the network has ended). SIGPIPE is ignored.
 * Arguments (`Io.args`): the process's, after the program name; `Io.args.env` reads the
 * process's environment.
 *
 * Added 2026-11-15 (SPEC-v3 §4.13, stream `std-sys`): `In.read` (standard input as a stream),
 * `Clock.wallNow` (CLOCK_REALTIME; with CLEVER_CLOCK=T the n-th reading of either clock is
 * T + n), files opened to read and write (mode 3), `readAt`/`writeAt` (pread/pwrite), `seek`,
 * `truncate`, `sync` (F_FULLFSYNC on macOS, fsync elsewhere), `syncDir`, `rename`, `mtime`;
 * `listenOn` (an explicit IPv4 or IPv6 address), IPv6 `connect`, `connectTimeout` and
 * `recvTimeout` (poll(2)), `shutdown` (of the write half), `setNoDelay`, `peerAddr`. Under
 * the network oracle peer k is at 127.0.0.1:(50000 + k), as in the interpreter. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#ifdef __linux__
#include <sys/epoll.h>
#else
#include <sys/event.h>
#endif
#include <arpa/inet.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/random.h>
#include <unistd.h>

static uint64_t clv_io_ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void clv_io_st(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void clv_io_out(uint8_t *log, const uint8_t *data, uint64_t n, int nl) {
  FILE *f = clv_io_ld(log) == 2 ? stderr : stdout;
  if (n) fwrite(data, 1, (size_t)n, f);
  if (nl) fputc('\n', f);
  clv_io_st(log + 8, clv_io_ld(log + 8) + n + (uint64_t)nl);
  clv_io_st(log + 16, clv_io_ld(log + 16) + (uint64_t)nl);
}

void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 0); }

void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 1); }

void clever_io_print_u64(uint8_t *a0, uint64_t a1) {
  char buf[24];
  int n = snprintf(buf, sizeof buf, "%llu", (unsigned long long)a1);
  clv_io_out(a0, (const uint8_t *)buf, (uint64_t)n, 1);
}

uint64_t clever_io_read(uint8_t *a0, uint8_t *buf, uint64_t n) {
  if (clv_io_ld(a0) != 0 || n == 0) return 0;
  uint64_t k = (uint64_t)fread(buf, 1, (size_t)n, stdin);
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + k);
  return k;
}

uint64_t clever_io_read_byte(uint8_t *a0) {
  if (clv_io_ld(a0) != 0) return 256;
  int c = getchar();
  if (c == EOF) return 256;
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + 1);
  return (uint64_t)(unsigned char)c;
}

static int clv_io_env(const char *name, uint64_t *v) {
  const char *s = getenv(name);
  if (!s || !*s) return 0;
  *v = strtoull(s, 0, 0);
  return 1;
}

/* CLEVER_CLOCK and CLEVER_SEED, read once (a server reads the clock once per loop) */
static int clv_io_clock_set = -1, clv_io_seed_set = -1;
static uint64_t clv_io_clock0, clv_io_seed0;

uint64_t clever_io_clock_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  if (clv_io_clock_set < 0) clv_io_clock_set = clv_io_env("CLEVER_CLOCK", &clv_io_clock0);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_wall_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  if (clv_io_clock_set < 0) clv_io_clock_set = clv_io_env("CLEVER_CLOCK", &clv_io_clock0);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  clock_gettime(CLOCK_REALTIME, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_random(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0), seed;
  clv_io_st(a0, n + 1);
  if (clv_io_seed_set < 0) clv_io_seed_set = clv_io_env("CLEVER_SEED", &clv_io_seed0);
  seed = clv_io_seed0;
  if (clv_io_seed_set) {
    uint64_t z = seed + (n + 1) * UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
  }
  uint64_t r;
  if (getentropy(&r, sizeof r) != 0) abort();
  return r;
}

/* ---- arguments ---------------------------------------------------------------------- */

static int clv_io_argc;
static char **clv_io_argv;

uint64_t ioArgCount(void) { return (uint64_t)clv_io_argc; }
uint64_t ioArgLen(uint64_t i) { return i < (uint64_t)clv_io_argc ? strlen(clv_io_argv[i]) : 0; }
uint64_t ioArgByte(uint64_t i, uint64_t k) {
  return i < (uint64_t)clv_io_argc && k < strlen(clv_io_argv[i]) ? (unsigned char)clv_io_argv[i][k] : 0;
}

/* the value of environment variable `name` (n bytes), or 0 when it is not set */
static const char *clv_io_getenv(const uint8_t *p, uint64_t n) {
  char name[256];
  if (n >= sizeof name || memchr(p, 0, (size_t)n)) return 0;
  memcpy(name, p, (size_t)n);
  name[n] = 0;
  return getenv(name);
}
uint64_t ioEnvLen(uint8_t *p, uint64_t n) {
  const char *v = clv_io_getenv(p, n);
  return v ? strlen(v) : UINT64_MAX;
}
uint64_t ioEnvByte(uint8_t *p, uint64_t n, uint64_t k) {
  const char *v = clv_io_getenv(p, n);
  return v && k < strlen(v) ? (unsigned char)v[k] : 0;
}

/* ---- files -------------------------------------------------------------------------- */

#define CLV_FAIL UINT64_MAX
#define CLV_AGAIN (UINT64_MAX - 1)
static char **clv_fs_dirs;      /* directory handle -> path below the root ("" the root) */
static size_t clv_fs_ndirs;
static unsigned char *clv_fs_modes;   /* file descriptor -> the mode it was opened with */
static size_t clv_fs_nmodes;

static void clv_fs_set_mode(int fd, uint64_t mode) {
  if ((size_t)fd >= clv_fs_nmodes) {
    size_t m = (size_t)fd + 64;
    clv_fs_modes = realloc(clv_fs_modes, m);
    memset(clv_fs_modes + clv_fs_nmodes, 0, m - clv_fs_nmodes);
    clv_fs_nmodes = m;
  }
  clv_fs_modes[fd] = (unsigned char)mode;   /* mode + 1; 0: not a file of Fs */
}

/* the mode of open file handle h (0..3), or -1 */
static int clv_fs_mode(uint64_t h) {
  if (h == 0 || h - 1 >= clv_fs_nmodes || !clv_fs_modes[h - 1]) return -1;
  return clv_fs_modes[h - 1] - 1;
}

static const char *clv_fs_root(void) {
  const char *r = getenv("CLEVER_ROOT");
  return r && *r ? r : ".";
}

static void clv_fs_init(void) {
  if (clv_fs_ndirs) return;
  clv_fs_dirs = malloc(sizeof(char *));
  clv_fs_dirs[0] = strdup("");
  clv_fs_ndirs = 1;
}

/* The host path of `rel` (n bytes) in directory handle `dir`, or 0 (a bad path). */
static char *clv_fs_path(uint64_t dir, const uint8_t *rel, uint64_t n) {
  clv_fs_init();
  if (dir >= clv_fs_ndirs || n == 0) return 0;
  uint64_t start = 0;
  for (uint64_t i = 0; i <= n; i++) {
    if (i == n || rel[i] == '/') {
      uint64_t len = i - start;
      if (len == 0) return 0;
      if (len == 1 && rel[start] == '.') return 0;
      if (len == 2 && rel[start] == '.' && rel[start + 1] == '.') return 0;
      start = i + 1;
    } else if (rel[i] == 0) return 0;
  }
  const char *root = clv_fs_root(), *base = clv_fs_dirs[dir];
  size_t m = strlen(root) + strlen(base) + n + 3;
  char *p = malloc(m);
  snprintf(p, m, "%s%s%s/%.*s", root, *base ? "/" : "", base, (int)n, (const char *)rel);
  return p;
}

static uint64_t clv_fs_op(uint8_t *fs) {   /* counts the operation; is the view read only? */
  clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
  return clv_io_ld(fs + 8);
}

uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  if (!path) return 0;
  int fd = -1;
  struct stat st;
  if (mode == 0) {
    if (stat(path, &st) == 0 && S_ISREG(st.st_mode)) fd = open(path, O_RDONLY);
  } else if (!ro && (mode == 1 || mode == 2 || mode == 3)) {
    if (!(stat(path, &st) == 0 && S_ISDIR(st.st_mode)))
      fd = open(path, (mode == 3 ? O_RDWR : O_WRONLY) | O_CREAT | (mode == 1 ? O_TRUNC : mode == 2 ? O_APPEND : 0), 0666);
  }
  free(path);
  if (fd >= 0) clv_fs_set_mode(fd, mode + 1);
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  if (h == 0) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = read((int)(h - 1), buf + got, (size_t)(n - got));
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  if (h == 0) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = write((int)(h - 1), src + put, (size_t)(n - put));
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_read_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 0 && m != 3) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = pread((int)(h - 1), buf + got, (size_t)(n - got), (off_t)(off + got));
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 1 && m != 3) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = pwrite((int)(h - 1), src + put, (size_t)(n - put), (off_t)(off + put));
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_seek(uint8_t *fs, uint64_t h, uint64_t off) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m < 0 || m == 2 || off > (uint64_t)INT64_MAX) return CLV_FAIL;
  return lseek((int)(h - 1), (off_t)off, SEEK_SET) < 0 ? CLV_FAIL : off;
}

uint64_t clever_fs_truncate(uint8_t *fs, uint64_t h, uint64_t len) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m <= 0 || len > (uint64_t)INT64_MAX) return CLV_FAIL;
  return ftruncate((int)(h - 1), (off_t)len) == 0 ? 0 : CLV_FAIL;
}

static int clv_fs_fsync(int fd) {
#ifdef F_FULLFSYNC
  if (fcntl(fd, F_FULLFSYNC) == 0) return 0;   /* macOS: through the drive's cache */
#endif
  return fsync(fd);
}

uint64_t clever_fs_sync(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  if (clv_fs_mode(h) < 0) return CLV_FAIL;
  return clv_fs_fsync((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* the host path of the view's own directory (`.`) or of `p` below it */
static char *clv_fs_path_or_self(uint64_t dir, const uint8_t *p, uint64_t n) {
  if (!(n == 1 && p[0] == '.')) return clv_fs_path(dir, p, n);
  clv_fs_init();
  if (dir >= clv_fs_ndirs) return 0;
  const char *root = clv_fs_root(), *base = clv_fs_dirs[dir];
  size_t len = strlen(root) + strlen(base) + 2;
  char *path = malloc(len);
  snprintf(path, len, "%s%s%s", root, *base ? "/" : "", base);
  return path;
}

uint64_t clever_fs_sync_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path_or_self(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (path && stat(path, &st) == 0 && S_ISDIR(st.st_mode)) {
    int fd = open(path, O_RDONLY);
    if (fd >= 0) {
      r = clv_fs_fsync(fd) == 0 ? 0 : CLV_FAIL;
      close(fd);
    }
  }
  free(path);
  return r;
}

uint64_t clever_fs_rename(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m) {
  uint64_t ro = clv_fs_op(fs);
  char *from = clv_fs_path(clv_io_ld(fs), p, n), *to = clv_fs_path(clv_io_ld(fs), q, m);
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (from && to && !ro && stat(from, &st) == 0 && S_ISREG(st.st_mode) &&
      !(stat(to, &st) == 0 && S_ISDIR(st.st_mode)))
    r = rename(from, to) == 0 ? 0 : CLV_FAIL;
  free(from);
  free(to);
  return r;
}

uint64_t clever_fs_mtime(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path_or_self(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = CLV_FAIL;
#ifdef __APPLE__
  if (path && stat(path, &st) == 0)
    r = (uint64_t)st.st_mtimespec.tv_sec * 1000000000u + (uint64_t)st.st_mtimespec.tv_nsec;
#else
  if (path && stat(path, &st) == 0)
    r = (uint64_t)st.st_mtim.tv_sec * 1000000000u + (uint64_t)st.st_mtim.tv_nsec;
#endif
  free(path);
  return r;
}

uint64_t clever_fs_close(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  if (clv_fs_mode(h) >= 0) clv_fs_set_mode((int)(h - 1), 0);
  return h && close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = path && stat(path, &st) == 0 && S_ISREG(st.st_mode) ? (uint64_t)st.st_size : CLV_FAIL;
  free(path);
  return r;
}

uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = path && stat(path, &st) == 0 && S_ISDIR(st.st_mode) ? 1 : 0;
  free(path);
  return r;
}

uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  uint64_t r = path && !ro && mkdir(path, 0777) == 0 ? 0 : CLV_FAIL;
  free(path);
  return r;
}

uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (path && !ro && stat(path, &st) == 0)
    r = (S_ISDIR(st.st_mode) ? rmdir(path) : unlink(path)) == 0 ? 0 : CLV_FAIL;
  free(path);
  return r;
}

static int clv_fs_cmp(const void *a, const void *b) {
  return strcmp(*(char *const *)a, *(char *const *)b);
}

uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  char *path;
  if (n == 1 && p[0] == '.') {   /* the view's own directory */
    clv_fs_init();
    if (dir >= clv_fs_ndirs) return CLV_FAIL;
    const char *root = clv_fs_root(), *base = clv_fs_dirs[dir];
    size_t len = strlen(root) + strlen(base) + 2;
    path = malloc(len);
    snprintf(path, len, "%s%s%s", root, *base ? "/" : "", base);
  } else path = clv_fs_path(dir, p, n);
  if (!path) return CLV_FAIL;
  DIR *d = opendir(path);
  free(path);
  if (!d) return CLV_FAIL;
  char **names = 0;
  size_t count = 0;
  struct dirent *e;
  while ((e = readdir(d))) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    names = realloc(names, (count + 1) * sizeof(char *));
    names[count++] = strdup(e->d_name);
  }
  closedir(d);
  qsort(names, count, sizeof(char *), clv_fs_cmp);
  uint64_t r = CLV_FAIL;
  if (k < count) {
    r = strlen(names[k]);
    memcpy(name, names[k], (size_t)(r < m ? r : m));
  }
  for (size_t i = 0; i < count; i++) free(names[i]);
  free(names);
  return r;
}

uint64_t clever_fs_open_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  char *path = clv_fs_path(dir, p, n);
  struct stat st;
  if (!path || stat(path, &st) != 0 || !S_ISDIR(st.st_mode)) { free(path); return CLV_FAIL; }
  free(path);
  const char *base = clv_fs_dirs[dir];
  size_t len = strlen(base) + n + 2;
  char *rel = malloc(len);
  snprintf(rel, len, "%s%s%.*s", base, *base ? "/" : "", (int)n, (const char *)p);
  clv_fs_dirs = realloc(clv_fs_dirs, (clv_fs_ndirs + 1) * sizeof(char *));
  clv_fs_dirs[clv_fs_ndirs] = rel;
  return clv_fs_ndirs++;
}

/* ---- network ------------------------------------------------------------------------ */

/* the oracle (CLEVER_NET): each peer's bytes; handles from 1 in creation order */
/* kind: 0 connection, 1 listener, 2 poller; watch/interest: the poller that reports it */
/* idx: the oracle's peer number of a connection; shut: its write half closed */
typedef struct { int listener; uint64_t port; uint8_t *data; size_t len, pos; int open; uint64_t watch, interest; size_t idx; int shut; } clv_net_h;
static int clv_net_mode = -1;   /* -1 unknown, 0 sockets, 1 oracle */
static uint8_t **clv_net_peers;
static size_t *clv_net_peer_len, clv_net_npeers, clv_net_next;
static clv_net_h *clv_net_hs;
static size_t clv_net_nhs;

static int clv_hexv(int c) {
  return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : 0;
}

static void clv_net_init(void) {
  if (clv_net_mode >= 0) return;
  signal(SIGPIPE, SIG_IGN);
  const char *f = getenv("CLEVER_NET");
  if (!f || !*f) { clv_net_mode = 0; return; }
  clv_net_mode = 1;
  FILE *in = fopen(f, "rb");
  if (!in) return;
  char line[65536];
  while (fgets(line, sizeof line, in)) {
    size_t L = strlen(line);
    if (L && line[L - 1] == '\n') line[--L] = 0;
    if (!L) continue;
    uint8_t *b = malloc(L + 1);
    size_t m = 0;
    for (size_t i = 0; i < L; i++) {
      if (line[i] == '\\' && i + 1 < L) {
        char c = line[i + 1];
        if (c == 'n') { b[m++] = 10; i++; }
        else if (c == 'x' && i + 3 < L) { b[m++] = (uint8_t)(clv_hexv(line[i + 2]) * 16 + clv_hexv(line[i + 3])); i += 3; }
        else { b[m++] = (uint8_t)c; i++; }
      } else b[m++] = (uint8_t)line[i];
    }
    clv_net_peers = realloc(clv_net_peers, (clv_net_npeers + 1) * sizeof(uint8_t *));
    clv_net_peer_len = realloc(clv_net_peer_len, (clv_net_npeers + 1) * sizeof(size_t));
    clv_net_peers[clv_net_npeers] = b;
    clv_net_peer_len[clv_net_npeers++] = m;
  }
  fclose(in);
}

static uint64_t clv_net_new(clv_net_h h) {
  clv_net_hs = realloc(clv_net_hs, (clv_net_nhs + 1) * sizeof(clv_net_h));
  clv_net_hs[clv_net_nhs++] = h;
  return clv_net_nhs;
}

static clv_net_h *clv_net_get(uint64_t h) {
  return h >= 1 && h <= clv_net_nhs && clv_net_hs[h - 1].open ? &clv_net_hs[h - 1] : 0;
}

static uint64_t clv_net_peer(void) {
  if (clv_net_next >= clv_net_npeers) return 0;
  clv_net_h h = {0, 0, clv_net_peers[clv_net_next], clv_net_peer_len[clv_net_next], 0, 1, 0, 0, clv_net_next, 0};
  clv_net_next++;
  return clv_net_new(h);
}

static void clv_net_op(uint8_t *net) { clv_io_st(net + 8, clv_io_ld(net + 8) + 1); clv_net_init(); }

static uint64_t clv_net_now_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return UINT64_MAX;
  return (uint64_t)ts.tv_sec * 1000 + (uint64_t)ts.tv_nsec / 1000000;
}

static int clv_net_wait_dial(int fd, uint64_t deadline) {
  struct pollfd pf = {fd, POLLOUT, 0};
  for (;;) {
    uint64_t now = clv_net_now_ms();
    if (now == UINT64_MAX) return -1;
    int remaining = now < deadline ? (int)(deadline - now) : 0;
    int r = poll(&pf, 1, remaining);
    if (r == 1) {
      int err = 0;
      socklen_t el = sizeof err;
      return getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el) == 0 && err == 0 ? 0 : -1;
    }
    if (r == 0 || errno != EINTR || remaining == 0) return -1;
  }
}

static int clv_net_dial_one(const struct addrinfo *addr, uint64_t deadline) {
  int fd = socket(addr->ai_family, addr->ai_socktype, addr->ai_protocol);
  if (fd < 0) return -1;
  int r = -1;
  if (deadline == UINT64_MAX) {
    r = connect(fd, addr->ai_addr, addr->ai_addrlen);
  } else {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0) {
      r = connect(fd, addr->ai_addr, addr->ai_addrlen);
      if (r != 0 && errno == EINPROGRESS) r = clv_net_wait_dial(fd, deadline);
      if (r == 0) r = fcntl(fd, F_SETFL, flags);
    }
  }
  if (r == 0) return fd;
  close(fd);
  return -1;
}

/* getaddrinfo(3) is synchronous. Its elapsed time is charged to a timed dial,
   but the calls below cannot interrupt the resolver itself. */
static uint64_t clv_net_dial(const uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  char name[256];
  if (n >= sizeof name || port > 65535) return 0;
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  char ps[16];
  snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
  struct addrinfo hints = {0}, *res;
  hints.ai_family = memchr(name, ':', (size_t)n) ? AF_INET6 : AF_INET;
  hints.ai_socktype = SOCK_STREAM;
  uint64_t deadline = UINT64_MAX;
  if (ms != UINT64_MAX) {
    uint64_t now = clv_net_now_ms();
    if (now == UINT64_MAX) return 0;
    deadline = now + (ms > 1000000000 ? 1000000000 : ms);
  }
  if (getaddrinfo(name, ps, &hints, &res) != 0) return 0;
  uint64_t left = 0;
  if (ms != UINT64_MAX) {
    for (const struct addrinfo *addr = res; addr; addr = addr->ai_next) left++;
  }
  int fd = -1;
  for (const struct addrinfo *addr = res; addr; addr = addr->ai_next) {
    uint64_t attempt_deadline = UINT64_MAX;
    if (ms != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX || (ms != 0 && now >= deadline)) break;
      uint64_t remaining = now < deadline ? deadline - now : 0;
      // Reserve a share of the remaining budget for each subsequent address.
      attempt_deadline = now + remaining / left + (remaining % left != 0);
      left--;
    }
    fd = clv_net_dial_one(addr, attempt_deadline);
    if (fd >= 0) break;
  }
  freeaddrinfo(res);
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_net_connect(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port) {
  clv_net_op(net);
  if (clv_net_mode == 1) return clv_net_peer();
  return clv_net_dial(host, n, port, UINT64_MAX);
}

uint64_t clever_net_connect_timeout(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  clv_net_op(net);
  if (clv_net_mode == 1) return clv_net_peer();
  return clv_net_dial(host, n, port, ms);
}

uint64_t clever_net_listen(uint8_t *net, uint64_t port) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0};
    return clv_net_new(h);
  }
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in a = {0};
  a.sin_family = AF_INET;
  a.sin_port = htons((uint16_t)port);
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (port > 65535 || bind(fd, (struct sockaddr *)&a, sizeof a) != 0 || listen(fd, 1024) != 0) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_listen_on(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0};
    return clv_net_new(h);
  }
  char text[64];
  if (n >= sizeof text || port > 65535) return 0;
  memcpy(text, addr, (size_t)n);
  text[n] = 0;
  struct sockaddr_storage ss = {0};
  socklen_t sl;
  struct sockaddr_in *a4 = (struct sockaddr_in *)&ss;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&ss;
  if (inet_pton(AF_INET, text, &a4->sin_addr) == 1) {
    a4->sin_family = AF_INET;
    a4->sin_port = htons((uint16_t)port);
    sl = sizeof *a4;
  } else if (inet_pton(AF_INET6, text, &a6->sin6_addr) == 1) {
    a6->sin6_family = AF_INET6;
    a6->sin6_port = htons((uint16_t)port);
    sl = sizeof *a6;
  } else return 0;
  int fd = socket(ss.ss_family, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (ss.ss_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0 || listen(fd, 1024) != 0) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_port(uint8_t *net, uint64_t l) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(l);
    return h && h->listener == 1 ? h->port : 0;
  }
  if (l == 0) return 0;
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(l - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  return a.ss_family == AF_INET6 ? ntohs(((struct sockaddr_in6 *)&a)->sin6_port)
                                 : ntohs(((struct sockaddr_in *)&a)->sin_port);
}

uint64_t clever_net_accept(uint8_t *net, uint64_t l) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(l);
    return h && h->listener == 1 ? clv_net_peer() : 0;
  }
  if (l == 0) return 0;
  int fd = accept((int)(l - 1), 0, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  return (uint64_t)fd + 1;
}

uint64_t clever_net_recv(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener) return CLV_FAIL;
    size_t k = h->len - h->pos < n ? h->len - h->pos : (size_t)n;
    memcpy(buf, h->data + h->pos, k);
    h->pos += k;
    return k;
  }
  if (c == 0) return CLV_FAIL;
  ssize_t r = recv((int)(c - 1), buf, (size_t)n, 0);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

uint64_t clever_net_send(uint8_t *net, uint64_t c, uint8_t *src, uint64_t n) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener || h->shut) return CLV_FAIL;
    fflush(stdout);
    fprintf(stderr, "net %llu: ", (unsigned long long)c);
    for (uint64_t i = 0; i < n; i++) {
      uint8_t b = src[i];
      if (b == 10) fputs("\\n", stderr);
      else if (b == 92) fputs("\\\\", stderr);
      else if (b >= 32 && b < 127) fputc(b, stderr);
      else fprintf(stderr, "\\x%02x", b);
    }
    fputc('\n', stderr);
    return n;
  }
  if (c == 0) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = send((int)(c - 1), src + put, (size_t)(n - put), 0);
    if (r < 0 && errno == EINTR) continue;
    if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return put ? put : CLV_AGAIN;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_net_recv_timeout(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n, uint64_t ms) {
  if (clv_net_mode != 1 && c != 0 && ms != UINT64_MAX) {
    struct pollfd pf = {(int)(c - 1), POLLIN, 0};
    int r;
    do r = poll(&pf, 1, ms > 1000000000 ? 1000000000 : (int)ms);
    while (r < 0 && errno == EINTR);
    if (r == 0) { clv_net_op(net); return CLV_AGAIN; }
  }
  return clever_net_recv(net, c, buf, n);
}

uint64_t clever_net_shutdown(uint8_t *net, uint64_t c) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener) return CLV_FAIL;
    h->shut = 1;
    return 0;
  }
  return c && shutdown((int)(c - 1), SHUT_WR) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_set_nodelay(uint8_t *net, uint64_t c, uint64_t on) {
  clv_net_op(net);
  if (on > 1) return CLV_FAIL;
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    return h && !h->listener ? 0 : CLV_FAIL;
  }
  int v = (int)on;
  return c && setsockopt((int)(c - 1), IPPROTO_TCP, TCP_NODELAY, &v, sizeof v) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_peer_addr(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  clv_net_op(net);
  char text[80];
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener) return CLV_FAIL;
    snprintf(text, sizeof text, "127.0.0.1:%llu", (unsigned long long)(50000 + h->idx));
  } else {
    struct sockaddr_storage a;
    socklen_t len = sizeof a;
    char host[INET6_ADDRSTRLEN];
    if (c == 0 || getpeername((int)(c - 1), (struct sockaddr *)&a, &len) != 0) return CLV_FAIL;
    if (a.ss_family == AF_INET6) {
      struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&a;
      inet_ntop(AF_INET6, &a6->sin6_addr, host, sizeof host);
      snprintf(text, sizeof text, "[%s]:%u", host, ntohs(a6->sin6_port));
    } else {
      struct sockaddr_in *a4 = (struct sockaddr_in *)&a;
      inet_ntop(AF_INET, &a4->sin_addr, host, sizeof host);
      snprintf(text, sizeof text, "%s:%u", host, ntohs(a4->sin_port));
    }
  }
  uint64_t L = strlen(text);
  memcpy(buf, text, (size_t)(L < n ? L : n));
  return L;
}

uint64_t clever_net_close(uint8_t *net, uint64_t h) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(h);
    if (!x) return CLV_FAIL;
    x->open = 0;
    return 0;
  }
  return h && close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* ---- readiness ---------------------------------------------------------------------- */

uint64_t clever_net_poller(uint8_t *net) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h h = {2, 0, 0, 0, 0, 1, 0, 0};
    return clv_net_new(h);
  }
#ifdef __linux__
  int fd = epoll_create1(0);
#else
  int fd = kqueue();
#endif
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(p), *y = clv_net_get(h);
    if (!x || x->listener != 2 || !y || y->listener == 2 || interest > 3) return CLV_FAIL;
    y->watch = interest ? p : 0;
    y->interest = interest;
    return 0;
  }
  if (p == 0 || h == 0 || interest > 3) return CLV_FAIL;
  int fd = (int)(h - 1);
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return CLV_FAIL;
#ifdef __linux__
  struct epoll_event ev = {0};
  ev.events = (interest & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (interest & 2 ? EPOLLOUT : 0);
  ev.data.u64 = h;
  if (epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) != 0 &&
      epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) != 0) return CLV_FAIL;
#else
  struct kevent ch[2];
  EV_SET(&ch[0], fd, EVFILT_READ, EV_ADD | (interest & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  EV_SET(&ch[1], fd, EVFILT_WRITE, EV_ADD | (interest & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  if (kevent((int)(p - 1), ch, 2, 0, 0, 0) != 0) return CLV_FAIL;
#endif
  return 0;
}

uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms) {
  clv_net_op(net);
  uint64_t max = n / 16;
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(p);
    if (!x || x->listener != 2) return CLV_FAIL;
    uint64_t k = 0;
    for (size_t i = 0; i < clv_net_nhs && k < max; i++) {
      clv_net_h *y = &clv_net_hs[i];
      if (!y->open || y->watch != p || !y->interest) continue;
      uint64_t fl = 0;
      if (y->listener == 1) fl = (y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0;
      else fl = (y->interest & 1) | (y->interest & 2);
      if (!fl) continue;
      clv_io_st(evs + 16 * k, (uint64_t)i + 1);
      clv_io_st(evs + 16 * k + 8, fl);
      k++;
    }
    return k ? k : CLV_FAIL;
  }
  if (p == 0) return CLV_FAIL;
  if (max > 1024) max = 1024;
#ifdef __linux__
  struct epoll_event ev[1024];
  int r;
  do r = epoll_wait((int)(p - 1), ev, (int)max, ms == UINT64_MAX ? -1 : (int)(ms > 1000000000 ? 1000000000 : ms));
  while (r < 0 && errno == EINTR);
  if (r < 0) return CLV_FAIL;
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].events & EPOLLIN ? 1 : 0) | (ev[i].events & EPOLLOUT ? 2 : 0) |
      (ev[i].events & (EPOLLHUP | EPOLLRDHUP) ? 4 : 0) | (ev[i].events & EPOLLERR ? 8 : 0);
    clv_io_st(evs + 16 * i, ev[i].data.u64);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#else
  struct kevent ev[1024];
  struct timespec ts, *tp = 0;
  if (ms != UINT64_MAX) { ts.tv_sec = (time_t)(ms / 1000); ts.tv_nsec = (long)(ms % 1000) * 1000000; tp = &ts; }
  int r;
  do r = kevent((int)(p - 1), 0, 0, ev, (int)max, tp);
  while (r < 0 && errno == EINTR);
  if (r < 0) return CLV_FAIL;
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].filter == EVFILT_READ ? 1 : 0) | (ev[i].filter == EVFILT_WRITE ? 2 : 0) |
      (ev[i].flags & EV_EOF ? 4 : 0) | (ev[i].flags & EV_ERROR ? 8 : 0);
    clv_io_st(evs + 16 * i, (uint64_t)(uintptr_t)ev[i].udata);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#endif
  return (uint64_t)r;
}

uint64_t clever_net_pair(uint8_t *net) {
  clv_net_op(net);
  if (clv_net_mode == 1) return 0;
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 0;
  /* room for a loop iteration's traffic between two threads: the default buffers (8 KiB
     on macOS) split a batch of pipelined commands into many writes and wake-ups */
  for (int i = 0; i < 2; i++) {
    int sz = 4 << 20;
    setsockopt(sv[i], SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    setsockopt(sv[i], SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
  }
  return ((uint64_t)sv[0] + 1) << 32 | ((uint64_t)sv[1] + 1);
}
