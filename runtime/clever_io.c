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
 * interpreter). Directory handle 0 is the root, `under` adds one per directory. All path
 * traversal uses step-by-step openat(..., O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC) from pinned
 * directory fds so symlinks inside CLEVER_ROOT can never escape the sandbox.
 * Network (`Net`, model NetAt {stream, ops}): TCP over IPv4/IPv6, listeners on loopback or an
 * explicit address; handles are tracked file descriptors + 1. With CLEVER_NET=FILE set, the
 * network is the oracle the interpreter runs (`clever run --net FILE`): one peer per line of
 * FILE, in the order connections are made, its sends written to standard error as
 * `net H: <bytes>`.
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
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
/* When clever_io.c is appended after generated C (which includes <stdint.h> under
 * -std=c11), glibc's <features.h> was already evaluated without _GNU_SOURCE. Re-evaluating
 * <features.h> here enables POSIX.1-2008/GNU declarations for the headers included below. */
#if defined(__GLIBC__) && defined(_FEATURES_H)
#undef _FEATURES_H
#include <features.h>
#endif
#endif
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/sendfile.h>
#else
#include <sys/event.h>
#endif

static uint64_t clv_io_ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void clv_io_st(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static char *clv_io_strdup(const char *s) {
  size_t len = strlen(s);
  char *copy = malloc(len + 1);
  if (copy) memcpy(copy, s, len + 1);
  return copy;
}

static void clv_io_out(uint8_t *log, const uint8_t *data, uint64_t n, int nl) {
  FILE *f = clv_io_ld(log) == 2 ? stderr : stdout;
  uint64_t written = 0;
  if (n) {
    if (n > (uint64_t)SIZE_MAX) return;
    written = (uint64_t)fwrite(data, 1, (size_t)n, f);
  }
  uint64_t nl_written = 0;
  if (nl && written == n) {
    if (fputc('\n', f) != EOF) nl_written = 1;
  }
  clv_io_st(log + 8, clv_io_ld(log + 8) + written + nl_written);
  clv_io_st(log + 16, clv_io_ld(log + 16) + nl_written);
}

void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 0); }

void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 1); }

void clever_io_print_u64(uint8_t *a0, uint64_t a1) {
  char buf[24];
  int n = snprintf(buf, sizeof buf, "%llu", (unsigned long long)a1);
  if (n < 0) return;
  clv_io_out(a0, (const uint8_t *)buf, (uint64_t)n, 1);
}

uint64_t clever_io_read(uint8_t *a0, uint8_t *buf, uint64_t n) {
  if (clv_io_ld(a0) != 0 || n == 0 || n > (uint64_t)SIZE_MAX) return 0;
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

/* CLEVER_CLOCK and CLEVER_SEED, read once under pthread_once for thread safety. */
static pthread_once_t clv_io_clock_once = PTHREAD_ONCE_INIT;
static pthread_once_t clv_io_seed_once = PTHREAD_ONCE_INIT;
static int clv_io_clock_set, clv_io_seed_set;
static uint64_t clv_io_clock0, clv_io_seed0;

static void clv_io_init_clock(void) {
  clv_io_clock_set = clv_io_env("CLEVER_CLOCK", &clv_io_clock0);
}
static void clv_io_init_seed(void) {
  clv_io_seed_set = clv_io_env("CLEVER_SEED", &clv_io_seed0);
}

uint64_t clever_io_clock_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_clock_once, clv_io_init_clock);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_wall_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_clock_once, clv_io_init_clock);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return 0;
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_random(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_seed_once, clv_io_init_seed);
  if (clv_io_seed_set) {
    uint64_t z = clv_io_seed0 + (n + 1) * UINT64_C(0x9E3779B97F4A7C15);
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
  if (n >= sizeof name || (n && !p) || (n && memchr(p, 0, (size_t)n))) return 0;
  if (n) memcpy(name, p, (size_t)n);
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

static pthread_mutex_t clv_fs_mu = PTHREAD_MUTEX_INITIALIZER;
static int *clv_fs_dirfds;             /* directory handle -> pinned dirfd (0 is root) */
static size_t clv_fs_ndirs;
static char *clv_fs_root_cached;
static unsigned char *clv_fs_modes;    /* file descriptor -> mode + 1; 0: not a file of Fs */
static size_t clv_fs_nmodes;

/* Directory listing cache to avoid O(N^2 log N) re-scans when iterating entries k = 0..N-1. */
typedef struct {
  int valid;
  uint64_t dir;
  char *path;
  size_t path_len;
  dev_t dev;
  ino_t ino;
  int64_t mtime_sec, mtime_nsec;
  int64_t ctime_sec, ctime_nsec;
  char **names;
  size_t count;
} clv_fs_dir_cache_t;
static clv_fs_dir_cache_t clv_fs_dcache;

static void clv_fs_dcache_clear_locked(void) {
  if (!clv_fs_dcache.valid) return;
  free(clv_fs_dcache.path);
  for (size_t i = 0; i < clv_fs_dcache.count; i++) free(clv_fs_dcache.names[i]);
  free(clv_fs_dcache.names);
  memset(&clv_fs_dcache, 0, sizeof clv_fs_dcache);
}

static void clv_fs_dcache_invalidate(void) {
  pthread_mutex_lock(&clv_fs_mu);
  clv_fs_dcache_clear_locked();
  pthread_mutex_unlock(&clv_fs_mu);
}

static int clv_fs_set_mode_locked(int fd, uint64_t mode) {
  if (fd < 0) return 0;
  size_t idx = (size_t)fd;
  if (idx >= clv_fs_nmodes) {
    if (idx > SIZE_MAX - 64) return 0;
    size_t m = idx + 64;
    unsigned char *nm = realloc(clv_fs_modes, m);
    if (!nm) return 0;
    memset(nm + clv_fs_nmodes, 0, m - clv_fs_nmodes);
    clv_fs_modes = nm;
    clv_fs_nmodes = m;
  }
  clv_fs_modes[idx] = (unsigned char)mode; /* mode + 1; 0: not a file of Fs */
  return 1;
}

/* the mode of open file handle h (0..3), or -1 if invalid/untracked/out-of-range */
static int clv_fs_mode(uint64_t h) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return -1;
  pthread_mutex_lock(&clv_fs_mu);
  size_t idx = (size_t)(h - 1);
  int m = (idx < clv_fs_nmodes && clv_fs_modes[idx]) ? (int)clv_fs_modes[idx] - 1 : -1;
  pthread_mutex_unlock(&clv_fs_mu);
  return m;
}

static const char *clv_fs_root(void) {
  const char *r = getenv("CLEVER_ROOT");
  return r && *r ? r : ".";
}

/* Return an owned dup'd dirfd for directory handle `dir`, or -1. */
static int clv_fs_dup_dirfd(uint64_t dir) {
  pthread_mutex_lock(&clv_fs_mu);
  const char *r = clv_fs_root();
  if (clv_fs_ndirs == 0 || !clv_fs_root_cached || strcmp(clv_fs_root_cached, r) != 0) {
    int rfd = open(r, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (rfd < 0) {
      pthread_mutex_unlock(&clv_fs_mu);
      return -1;
    }
    char *rcopy = clv_io_strdup(r);
    if (!rcopy) {
      close(rfd);
      pthread_mutex_unlock(&clv_fs_mu);
      return -1;
    }
    int *nfds = clv_fs_dirfds ? clv_fs_dirfds : malloc(sizeof(int));
    if (!nfds) {
      free(rcopy);
      close(rfd);
      pthread_mutex_unlock(&clv_fs_mu);
      return -1;
    }
    for (size_t i = 0; i < clv_fs_ndirs; i++) {
      if (clv_fs_dirfds[i] >= 0) close(clv_fs_dirfds[i]);
    }
    free(clv_fs_root_cached);
    clv_fs_dcache_clear_locked();
    clv_fs_dirfds = nfds;
    clv_fs_dirfds[0] = rfd;
    clv_fs_ndirs = 1;
    clv_fs_root_cached = rcopy;
  }
  int out = -1;
  if (dir < clv_fs_ndirs && clv_fs_dirfds[dir] >= 0)
    out = fcntl(clv_fs_dirfds[dir], F_DUPFD_CLOEXEC, 0);
  pthread_mutex_unlock(&clv_fs_mu);
  return out;
}

/* Validate relative path `rel` (n bytes): non-empty, no NUL, no leading/trailing/double '/',
 * no '.' or '..' components. */
static int clv_fs_valid_rel(const uint8_t *rel, uint64_t n) {
  if (n == 0 || !rel || n > (uint64_t)SIZE_MAX) return 0;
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
  return 1;
}

/* Copy slice [p, p+len) into stack buffer if it fits, else heap-allocate. Returns 0 on OOM. */
static char *clv_fs_copy_comp(const uint8_t *p, uint64_t len, char *stack_buf, size_t stack_sz) {
  if (len < stack_sz) {
    memcpy(stack_buf, p, (size_t)len);
    stack_buf[len] = 0;
    return stack_buf;
  }
  if (len >= (uint64_t)SIZE_MAX) return 0;
  char *buf = malloc((size_t)len + 1);
  if (!buf) return 0;
  memcpy(buf, p, (size_t)len);
  buf[len] = 0;
  return buf;
}

/* Step-by-step traversal from owned `base_fd` (consumed on return) to the parent dirfd of
 * `rel` (n bytes), storing the final component in *leaf_out (using leaf_stack if it fits).
 * Every intermediate component is opened with O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC.
 * Returns parent dirfd >= 0 (caller must close) on success, or -1 (errno preserved) on error. */
static int clv_fs_resolve_parent_from(int base_fd, const uint8_t *rel, uint64_t n,
                                      char *leaf_stack, size_t leaf_stack_sz, char **leaf_out) {
  *leaf_out = 0;
  if (base_fd < 0 || !clv_fs_valid_rel(rel, n)) {
    if (base_fd >= 0) close(base_fd);
    errno = EINVAL;
    return -1;
  }
  int cur = base_fd;
  uint64_t start = 0;
  for (uint64_t i = 0; i <= n; i++) {
    if (i == n) {
      uint64_t len = i - start;
      char *leaf = clv_fs_copy_comp(rel + start, len, leaf_stack, leaf_stack_sz);
      if (!leaf) {
        close(cur);
        errno = ENOMEM;
        return -1;
      }
      *leaf_out = leaf;
      return cur;
    }
    if (rel[i] == '/') {
      uint64_t len = i - start;
      char cstack[256];
      char *comp = clv_fs_copy_comp(rel + start, len, cstack, sizeof cstack);
      if (!comp) {
        close(cur);
        errno = ENOMEM;
        return -1;
      }
      int next = openat(cur, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
      int saved = errno;
      if (comp != cstack) free(comp);
      close(cur);
      if (next < 0) {
        errno = saved;
        return -1;
      }
      cur = next;
      start = i + 1;
    }
  }
  close(cur);
  errno = EINVAL;
  return -1;
}

static int clv_fs_resolve_parent(uint64_t dir, const uint8_t *rel, uint64_t n,
                                 char *leaf_stack, size_t leaf_stack_sz, char **leaf_out) {
  *leaf_out = 0;
  if (!clv_fs_valid_rel(rel, n)) {
    errno = EINVAL;
    return -1;
  }
  int base = clv_fs_dup_dirfd(dir);
  if (base < 0) return -1;
  return clv_fs_resolve_parent_from(base, rel, n, leaf_stack, leaf_stack_sz, leaf_out);
}

/* Open the directory at `p` (n bytes) below `dir`, or `dir` itself when allow_self and p == ".".
 * Every component uses O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC. Returns owned dirfd >= 0 or -1. */
static int clv_fs_open_subdir(uint64_t dir, const uint8_t *p, uint64_t n, int allow_self) {
  if (allow_self && n == 1 && p && p[0] == '.') return clv_fs_dup_dirfd(dir);
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return -1;
  int dfd = openat(pfd, leaf, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
  int saved = errno;
  if (leaf != lstack) free(leaf);
  close(pfd);
  if (dfd < 0) errno = saved;
  return dfd;
}

static uint64_t clv_fs_op(uint8_t *fs) { /* counts the operation; is the view read only? */
  clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
  return clv_io_ld(fs + 8);
}

uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  uint64_t ro = clv_fs_op(fs);
  if (mode > 3 || (mode != 0 && ro)) return 0;
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return 0;
  int flags;
  if (mode == 0) flags = O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
  else flags = (mode == 3 ? O_RDWR : O_WRONLY) | O_CREAT |
               (mode == 1 ? O_TRUNC : mode == 2 ? O_APPEND : 0) |
               O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
  int fd;
  do fd = openat(pfd, leaf, flags, 0666);
  while (fd < 0 && errno == EINTR);
  if (leaf != lstack) free(leaf);
  close(pfd);
  if (fd < 0) return 0;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    close(fd);
    return 0;
  }
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl >= 0 && (fl & O_NONBLOCK)) (void)fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
  pthread_mutex_lock(&clv_fs_mu);
  int ok = clv_fs_set_mode_locked(fd, mode + 1);
  if (ok && mode != 0) clv_fs_dcache_clear_locked();
  pthread_mutex_unlock(&clv_fs_mu);
  if (!ok) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 0 && m != 3) return CLV_FAIL;
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = read((int)(h - 1), buf + got, (size_t)(n - got));
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 1 && m != 2 && m != 3) return CLV_FAIL;
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = write((int)(h - 1), src + put, (size_t)(n - put));
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_read_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 0 && m != 3) return CLV_FAIL;
  if (off > (uint64_t)INT64_MAX || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    if (got > (uint64_t)INT64_MAX - off) return got ? got : CLV_FAIL;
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
  if (off > (uint64_t)INT64_MAX || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    if (put > (uint64_t)INT64_MAX - off) return put ? put : CLV_FAIL;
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
  int r;
  do r = ftruncate((int)(h - 1), (off_t)len);
  while (r < 0 && errno == EINTR);
  return r == 0 ? 0 : CLV_FAIL;
}

static int clv_fs_fsync(int fd) {
#ifdef F_FULLFSYNC
  if (fcntl(fd, F_FULLFSYNC) == 0) return 0; /* macOS: through the drive's cache */
#endif
  int r;
  do r = fsync(fd);
  while (r < 0 && errno == EINTR);
  return r;
}

uint64_t clever_fs_sync(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  if (clv_fs_mode(h) < 0) return CLV_FAIL;
  return clv_fs_fsync((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_fs_sync_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  int fd = clv_fs_open_subdir(clv_io_ld(fs), p, n, 1);
  if (fd < 0) return CLV_FAIL;
  uint64_t r = clv_fs_fsync(fd) == 0 ? 0 : CLV_FAIL;
  close(fd);
  return r;
}

uint64_t clever_fs_rename(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  uint64_t dir = clv_io_ld(fs);
  char fstack[256], *fleaf = 0;
  int fdir = clv_fs_resolve_parent(dir, p, n, fstack, sizeof fstack, &fleaf);
  if (fdir < 0) return CLV_FAIL;
  char tstack[256], *tleaf = 0;
  int tdir = clv_fs_resolve_parent(dir, q, m, tstack, sizeof tstack, &tleaf);
  uint64_t r = CLV_FAIL;
  if (tdir >= 0) {
    struct stat st, st2;
    if (fstatat(fdir, fleaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISREG(st.st_mode)) {
      int dst_ok = 1;
      if (fstatat(tdir, tleaf, &st2, AT_SYMLINK_NOFOLLOW) == 0) {
        if (S_ISDIR(st2.st_mode) || S_ISLNK(st2.st_mode)) dst_ok = 0;
      } else if (errno != ENOENT) {
        dst_ok = 0;
      }
      if (dst_ok && renameat(fdir, fleaf, tdir, tleaf) == 0) {
        r = 0;
        clv_fs_dcache_invalidate();
      }
    }
    if (tleaf != tstack) free(tleaf);
    close(tdir);
  }
  if (fleaf != fstack) free(fleaf);
  close(fdir);
  return r;
}

static uint64_t clv_fs_stat_mtime(const struct stat *st) {
#ifdef __APPLE__
  return (uint64_t)st->st_mtimespec.tv_sec * 1000000000u + (uint64_t)st->st_mtimespec.tv_nsec;
#else
  return (uint64_t)st->st_mtim.tv_sec * 1000000000u + (uint64_t)st->st_mtim.tv_nsec;
#endif
}

uint64_t clever_fs_mtime(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  struct stat st;
  if (n == 1 && p && p[0] == '.') {
    int fd = clv_fs_dup_dirfd(dir);
    if (fd < 0) return CLV_FAIL;
    uint64_t r = fstat(fd, &st) == 0 ? clv_fs_stat_mtime(&st) : CLV_FAIL;
    close(fd);
    return r;
  }
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return CLV_FAIL;
  uint64_t r = CLV_FAIL;
  if (fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && !S_ISLNK(st.st_mode))
    r = clv_fs_stat_mtime(&st);
  if (leaf != lstack) free(leaf);
  close(pfd);
  return r;
}

uint64_t clever_fs_close(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return CLV_FAIL;
  pthread_mutex_lock(&clv_fs_mu);
  size_t idx = (size_t)(h - 1);
  if (idx >= clv_fs_nmodes || !clv_fs_modes[idx]) {
    pthread_mutex_unlock(&clv_fs_mu);
    return CLV_FAIL;
  }
  clv_fs_modes[idx] = 0;
  int r = close((int)idx);
  pthread_mutex_unlock(&clv_fs_mu);
  return r == 0 ? 0 : CLV_FAIL;
}

/* Stat a relative path strictly confined inside `base_fd` (consumed). Intermediate
 * directories never follow symlinks. If the final component is a symlink whose target is a
 * valid downward-only relative path (no leading '/', no '.'/'..'), resolve it recursively
 * inside `parent_fd` (capped at depth 16). Sets *was_missing = 1 only if a real ENOENT
 * occurred before encountering any symlink. Returns 0 on success, -1 on failure. */
static int clv_fs_stat_confined_from(int base_fd, const uint8_t *p, uint64_t n,
                                     struct stat *st, int *was_missing, int depth) {
  if (depth == 0) *was_missing = 0;
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent_from(base_fd, p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) {
    if (depth == 0 && errno == ENOENT) *was_missing = 1;
    return -1;
  }
  if (fstatat(pfd, leaf, st, AT_SYMLINK_NOFOLLOW) != 0) {
    int saved = errno;
    if (leaf != lstack) free(leaf);
    close(pfd);
    if (depth == 0 && saved == ENOENT) *was_missing = 1;
    errno = saved;
    return -1;
  }
  if (S_ISLNK(st->st_mode)) {
    if (depth >= 16) {
      if (leaf != lstack) free(leaf);
      close(pfd);
      errno = ELOOP;
      return -1;
    }
    char target[4096];
    ssize_t tlen = readlinkat(pfd, leaf, target, sizeof target);
    if (leaf != lstack) free(leaf);
    if (tlen <= 0 || (size_t)tlen >= sizeof target ||
        !clv_fs_valid_rel((const uint8_t *)target, (uint64_t)tlen)) {
      close(pfd);
      errno = ELOOP;
      return -1;
    }
    /* Pass ownership of pfd to the recursive confined lookup (always inside sandbox). */
    return clv_fs_stat_confined_from(pfd, (const uint8_t *)target, (uint64_t)tlen,
                                     st, was_missing, depth + 1);
  }
  if (leaf != lstack) free(leaf);
  close(pfd);
  return 0;
}

uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  if (!clv_fs_valid_rel(p, n)) return CLV_FAIL;
  int base = clv_fs_dup_dirfd(clv_io_ld(fs));
  if (base < 0) return CLV_FAIL;
  struct stat st;
  int missing = 0;
  if (clv_fs_stat_confined_from(base, p, n, &st, &missing, 0) == 0 &&
      S_ISREG(st.st_mode) && st.st_size >= 0)
    return (uint64_t)st.st_size;
  return CLV_FAIL;
}

uint64_t clever_fs_file_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  if (!clv_fs_valid_rel(p, n)) return CLV_FAIL;
  int base = clv_fs_dup_dirfd(clv_io_ld(fs));
  if (base < 0) return CLV_FAIL;
  struct stat st;
  int missing = 0;
  if (clv_fs_stat_confined_from(base, p, n, &st, &missing, 0) == 0) {
    if (S_ISREG(st.st_mode) && st.st_size >= 0) return (uint64_t)st.st_size;
    return CLV_FAIL;
  }
  return missing ? CLV_FAIL - 1 : CLV_FAIL;
}

uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return 0;
  struct stat st;
  uint64_t r = fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISDIR(st.st_mode) ? 1 : 0;
  if (leaf != lstack) free(leaf);
  close(pfd);
  return r;
}

uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return CLV_FAIL;
  uint64_t r = mkdirat(pfd, leaf, 0777) == 0 ? 0 : CLV_FAIL;
  if (leaf != lstack) free(leaf);
  close(pfd);
  if (r == 0) clv_fs_dcache_invalidate();
  return r;
}

uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  char lstack[256], *leaf = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf);
  if (pfd < 0) return CLV_FAIL;
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && !S_ISLNK(st.st_mode))
    r = unlinkat(pfd, leaf, S_ISDIR(st.st_mode) ? AT_REMOVEDIR : 0) == 0 ? 0 : CLV_FAIL;
  if (leaf != lstack) free(leaf);
  close(pfd);
  if (r == 0) clv_fs_dcache_invalidate();
  return r;
}

static int clv_fs_cmp(const void *a, const void *b) {
  return strcmp(*(char *const *)a, *(char *const *)b);
}

static void clv_fs_stat_times(const struct stat *st, int64_t *ms, int64_t *mn,
                              int64_t *cs, int64_t *cn) {
#ifdef __APPLE__
  *ms = (int64_t)st->st_mtimespec.tv_sec; *mn = (int64_t)st->st_mtimespec.tv_nsec;
  *cs = (int64_t)st->st_ctimespec.tv_sec; *cn = (int64_t)st->st_ctimespec.tv_nsec;
#else
  *ms = (int64_t)st->st_mtim.tv_sec; *mn = (int64_t)st->st_mtim.tv_nsec;
  *cs = (int64_t)st->st_ctim.tv_sec; *cn = (int64_t)st->st_ctim.tv_nsec;
#endif
}

uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  int fd = clv_fs_open_subdir(dir, p, n, 1);
  if (fd < 0) return CLV_FAIL;
  struct stat st;
  int has_st = fstat(fd, &st) == 0;
  int64_t ms = 0, mn = 0, cs = 0, cn = 0;
  if (has_st) clv_fs_stat_times(&st, &ms, &mn, &cs, &cn);

  /* Serve k > 0 from cache when the directory identity and timestamps match. */
  if (k > 0 && has_st) {
    pthread_mutex_lock(&clv_fs_mu);
    if (clv_fs_dcache.valid && clv_fs_dcache.dir == dir &&
        clv_fs_dcache.path_len == (size_t)n &&
        memcmp(clv_fs_dcache.path, p, (size_t)n) == 0 &&
        clv_fs_dcache.dev == st.st_dev && clv_fs_dcache.ino == st.st_ino &&
        clv_fs_dcache.mtime_sec == ms && clv_fs_dcache.mtime_nsec == mn &&
        clv_fs_dcache.ctime_sec == cs && clv_fs_dcache.ctime_nsec == cn) {
      uint64_t r = CLV_FAIL;
      if (k < clv_fs_dcache.count) {
        r = strlen(clv_fs_dcache.names[k]);
        size_t cp = (size_t)(r < m ? r : m);
        if (cp) memcpy(name, clv_fs_dcache.names[k], cp);
      }
      pthread_mutex_unlock(&clv_fs_mu);
      close(fd);
      return r;
    }
    pthread_mutex_unlock(&clv_fs_mu);
  }

  DIR *d = fdopendir(fd);
  if (!d) {
    close(fd);
    return CLV_FAIL;
  }
  char **names = 0;
  size_t count = 0, cap = 0;
  int oom = 0;
  struct dirent *e;
  while ((e = readdir(d))) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    if (count == cap) {
      if (cap > SIZE_MAX / (2 * sizeof(char *))) { oom = 1; break; }
      size_t ncap = cap ? cap * 2 : 32;
      char **nn = realloc(names, ncap * sizeof(char *));
      if (!nn) { oom = 1; break; }
      names = nn;
      cap = ncap;
    }
    char *copy = clv_io_strdup(e->d_name);
    if (!copy) { oom = 1; break; }
    names[count++] = copy;
  }
  closedir(d);
  if (oom) {
    for (size_t i = 0; i < count; i++) free(names[i]);
    free(names);
    return CLV_FAIL;
  }
  if (count > 1) qsort(names, count, sizeof(char *), clv_fs_cmp);
  uint64_t r = CLV_FAIL;
  if (k < count) {
    r = strlen(names[k]);
    size_t cp = (size_t)(r < m ? r : m);
    if (cp) memcpy(name, names[k], cp);
  }

  if (has_st) {
    char *pcopy = malloc((size_t)n + 1);
    if (pcopy) {
      memcpy(pcopy, p, (size_t)n);
      pcopy[n] = 0;
      pthread_mutex_lock(&clv_fs_mu);
      clv_fs_dcache_clear_locked();
      clv_fs_dcache.valid = 1;
      clv_fs_dcache.dir = dir;
      clv_fs_dcache.path = pcopy;
      clv_fs_dcache.path_len = (size_t)n;
      clv_fs_dcache.dev = st.st_dev;
      clv_fs_dcache.ino = st.st_ino;
      clv_fs_dcache.mtime_sec = ms;
      clv_fs_dcache.mtime_nsec = mn;
      clv_fs_dcache.ctime_sec = cs;
      clv_fs_dcache.ctime_nsec = cn;
      clv_fs_dcache.names = names;
      clv_fs_dcache.count = count;
      pthread_mutex_unlock(&clv_fs_mu);
      return r;
    }
  }
  for (size_t i = 0; i < count; i++) free(names[i]);
  free(names);
  return r;
}

uint64_t clever_fs_open_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  int fd = clv_fs_open_subdir(dir, p, n, 0);
  if (fd < 0) return CLV_FAIL;
  pthread_mutex_lock(&clv_fs_mu);
  if (clv_fs_ndirs >= SIZE_MAX / sizeof(int) - 1) {
    pthread_mutex_unlock(&clv_fs_mu);
    close(fd);
    return CLV_FAIL;
  }
  int *nfds = realloc(clv_fs_dirfds, (clv_fs_ndirs + 1) * sizeof(int));
  if (!nfds) {
    pthread_mutex_unlock(&clv_fs_mu);
    close(fd);
    return CLV_FAIL;
  }
  clv_fs_dirfds = nfds;
  uint64_t id = (uint64_t)clv_fs_ndirs;
  clv_fs_dirfds[clv_fs_ndirs++] = fd;
  pthread_mutex_unlock(&clv_fs_mu);
  return id;
}

/* ---- network ------------------------------------------------------------------------ */

/* the oracle (CLEVER_NET): each peer's bytes; handles from 1 in creation order */
/* kind: 0 connection, 1 listener, 2 poller, 3 udp; watch/interest: the poller that reports it */
/* idx: the oracle's peer number of a connection; shut: its write half closed */
typedef struct {
  int listener;
  uint64_t port;
  uint8_t *data;
  size_t len, pos;
  int open;
  uint64_t watch, interest;
  size_t idx;
  int shut;
} clv_net_h;

static pthread_mutex_t clv_net_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic int clv_net_mode = -1; /* -1 unknown, 0 sockets, 1 oracle */
static uint8_t **clv_net_peers;
static size_t *clv_net_peer_len, clv_net_npeers, clv_net_next;
static clv_net_h *clv_net_hs;
static size_t clv_net_nhs;

/* Tracked non-oracle descriptors: 0 untracked, 1 connection, 2 listener, 3 poller, 4 udp */
static unsigned char *clv_net_fds;
static size_t clv_net_nfds;

static int clv_net_track_fd(int fd, unsigned char kind) {
  if (fd < 0) return 0;
  pthread_mutex_lock(&clv_net_mu);
  size_t idx = (size_t)fd;
  if (idx >= clv_net_nfds) {
    if (idx > SIZE_MAX - 64) {
      pthread_mutex_unlock(&clv_net_mu);
      return 0;
    }
    size_t m = idx + 64;
    unsigned char *nf = realloc(clv_net_fds, m);
    if (!nf) {
      pthread_mutex_unlock(&clv_net_mu);
      return 0;
    }
    memset(nf + clv_net_nfds, 0, m - clv_net_nfds);
    clv_net_fds = nf;
    clv_net_nfds = m;
  }
  clv_net_fds[idx] = kind;
  pthread_mutex_unlock(&clv_net_mu);
  return 1;
}

static int clv_net_fd_kind(uint64_t h) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return 0;
  pthread_mutex_lock(&clv_net_mu);
  size_t idx = (size_t)(h - 1);
  int k = (idx < clv_net_nfds) ? (int)clv_net_fds[idx] : 0;
  pthread_mutex_unlock(&clv_net_mu);
  return k;
}

static int clv_hexv(int c) {
  return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : 0;
}

static int clv_net_init(void) {
  int mode = atomic_load_explicit(&clv_net_mode, memory_order_acquire);
  if (mode >= 0) return mode;
  pthread_mutex_lock(&clv_net_mu);
  mode = atomic_load_explicit(&clv_net_mode, memory_order_relaxed);
  if (mode >= 0) {
    pthread_mutex_unlock(&clv_net_mu);
    return mode;
  }
  signal(SIGPIPE, SIG_IGN);
  const char *f = getenv("CLEVER_NET");
  if (!f || !*f) {
    atomic_store_explicit(&clv_net_mode, 0, memory_order_release);
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  FILE *in = fopen(f, "rb");
  if (in) {
    char line[65536];
    while (fgets(line, sizeof line, in)) {
      size_t L = strlen(line);
      if (L && line[L - 1] == '\n') line[--L] = 0;
      if (!L) continue;
      uint8_t *b = malloc(L + 1);
      if (!b) break;
      size_t m = 0;
      for (size_t i = 0; i < L; i++) {
        if (line[i] == '\\' && i + 1 < L) {
          char c = line[i + 1];
          if (c == 'n') { b[m++] = 10; i++; }
          else if (c == 'x' && i + 3 < L) { b[m++] = (uint8_t)(clv_hexv(line[i + 2]) * 16 + clv_hexv(line[i + 3])); i += 3; }
          else { b[m++] = (uint8_t)c; i++; }
        } else b[m++] = (uint8_t)line[i];
      }
      if (clv_net_npeers >= SIZE_MAX / sizeof(uint8_t *) - 1 ||
          clv_net_npeers >= SIZE_MAX / sizeof(size_t) - 1) {
        free(b);
        break;
      }
      uint8_t **np = realloc(clv_net_peers, (clv_net_npeers + 1) * sizeof(uint8_t *));
      if (!np) { free(b); break; }
      clv_net_peers = np;
      size_t *nl = realloc(clv_net_peer_len, (clv_net_npeers + 1) * sizeof(size_t));
      if (!nl) { free(b); break; }
      clv_net_peer_len = nl;
      clv_net_peers[clv_net_npeers] = b;
      clv_net_peer_len[clv_net_npeers++] = m;
    }
    fclose(in);
  }
  atomic_store_explicit(&clv_net_mode, 1, memory_order_release);
  pthread_mutex_unlock(&clv_net_mu);
  return 1;
}

static uint64_t clv_net_new_locked(clv_net_h h) {
  if (clv_net_nhs >= SIZE_MAX / sizeof(clv_net_h) - 1) return 0;
  clv_net_h *nh = realloc(clv_net_hs, (clv_net_nhs + 1) * sizeof(clv_net_h));
  if (!nh) return 0;
  clv_net_hs = nh;
  clv_net_hs[clv_net_nhs++] = h;
  return (uint64_t)clv_net_nhs;
}

static clv_net_h *clv_net_get_locked(uint64_t h) {
  return h >= 1 && h <= clv_net_nhs && clv_net_hs[h - 1].open ? &clv_net_hs[h - 1] : 0;
}

static uint64_t clv_net_peer_locked(void) {
  if (clv_net_next >= clv_net_npeers) return 0;
  clv_net_h h = {0, 0, clv_net_peers[clv_net_next], clv_net_peer_len[clv_net_next], 0, 1, 0, 0, clv_net_next, 0};
  uint64_t id = clv_net_new_locked(h);
  if (id) clv_net_next++;
  return id;
}

static int clv_net_op(uint8_t *net) {
  clv_io_st(net + 8, clv_io_ld(net + 8) + 1);
  return clv_net_init();
}

static uint64_t clv_net_now_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return UINT64_MAX;
  return (uint64_t)ts.tv_sec * 1000 + (uint64_t)ts.tv_nsec / 1000000;
}

static int clv_socket_cloexec(int domain, int type, int proto) {
#ifdef SOCK_CLOEXEC
  return socket(domain, type | SOCK_CLOEXEC, proto);
#else
  int fd = socket(domain, type, proto);
  if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return -1;
  }
  return fd;
#endif
}

static int clv_net_wait_dial(int fd, uint64_t deadline) {
  struct pollfd pf = {fd, POLLOUT, 0};
  for (;;) {
    int remaining = -1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return -1;
      remaining = now < deadline ? (int)(deadline - now) : 0;
    }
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
  int fd = clv_socket_cloexec(addr->ai_family, addr->ai_socktype, addr->ai_protocol);
  if (fd < 0) return -1;
  int r = -1;
  if (deadline == UINT64_MAX) {
    r = connect(fd, addr->ai_addr, addr->ai_addrlen);
    if (r != 0 && errno == EINTR) r = clv_net_wait_dial(fd, UINT64_MAX);
  } else {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0) {
      r = connect(fd, addr->ai_addr, addr->ai_addrlen);
      if (r != 0 && (errno == EINPROGRESS || errno == EINTR)) r = clv_net_wait_dial(fd, deadline);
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
  if (n == 0 || !host || n >= sizeof name || port > 65535 || memchr(host, 0, (size_t)n)) return 0;
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  char ps[16];
  snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
  struct addrinfo hints = {0}, *res = 0;
  hints.ai_family = AF_UNSPEC;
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
      /* Reserve a share of the remaining budget for each subsequent address. */
      attempt_deadline = now + remaining / left + (remaining % left != 0);
      left--;
    }
    fd = clv_net_dial_one(addr, attempt_deadline);
    if (fd >= 0) break;
  }
  freeaddrinfo(res);
  if (fd < 0) return 0;
  if (!clv_net_track_fd(fd, 1)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_connect(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_peer_locked();
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  return clv_net_dial(host, n, port, UINT64_MAX);
}

uint64_t clever_net_connect_timeout(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_peer_locked();
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  return clv_net_dial(host, n, port, ms);
}

uint64_t clever_net_listen(uint8_t *net, uint64_t port) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  if (port > 65535) return 0;
  int fd = clv_socket_cloexec(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in a = {0};
  a.sin_family = AF_INET;
  a.sin_port = htons((uint16_t)port);
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (bind(fd, (struct sockaddr *)&a, sizeof a) != 0 || listen(fd, 1024) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 2)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

/* `listenOn`, and with `reuse` `listenOnReuse`: SO_REUSEPORT before the bind, so several
   listeners (one per worker) share the address and port; 0 where the host has no SO_REUSEPORT */
static uint64_t clv_net_listen_addr(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port, int reuse) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  char text[64];
  if (n == 0 || !addr || n >= sizeof text || port > 65535 || memchr(addr, 0, (size_t)n)) return 0;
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
  int fd = clv_socket_cloexec(ss.ss_family, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (ss.ss_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
  if (reuse) {
#ifdef SO_REUSEPORT
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one) != 0) {
      close(fd);
      return 0;
    }
#else
    close(fd);
    return 0;
#endif
  }
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0 || listen(fd, 1024) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 2)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_listen_on(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  return clv_net_listen_addr(net, addr, n, port, 0);
}

uint64_t clever_net_listen_on_reuse(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  return clv_net_listen_addr(net, addr, n, port, 1);
}

uint64_t clever_net_port(uint8_t *net, uint64_t l) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(l);
    uint64_t p = h && (h->listener == 1 || h->listener == 3) ? h->port : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return p;
  }
  int kind = clv_net_fd_kind(l);
  if (kind != 1 && kind != 2 && kind != 4) return 0;
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(l - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
  if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
  return 0;
}

uint64_t clever_net_accept(uint8_t *net, uint64_t l) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(l);
    uint64_t id = h && h->listener == 1 ? clv_net_peer_locked() : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  if (clv_net_fd_kind(l) != 2) return 0;
  int fd;
  do {
#if defined(__linux__) && defined(SOCK_CLOEXEC)
    fd = accept4((int)(l - 1), 0, 0, SOCK_CLOEXEC);
#else
    fd = accept((int)(l - 1), 0, 0);
#endif
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) return 0;
#if !(defined(__linux__) && defined(SOCK_CLOEXEC))
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return 0;
  }
#endif
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  if (!clv_net_track_fd(fd, 1)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_recv(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    size_t k = h->len - h->pos < n ? h->len - h->pos : (size_t)n;
    if (k) memcpy(buf, h->data + h->pos, k);
    h->pos += k;
    pthread_mutex_unlock(&clv_net_mu);
    return k;
  }
  if (clv_net_fd_kind(c) != 1 || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  ssize_t r;
  do r = recv((int)(c - 1), buf, (size_t)n, 0);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

/* the oracle's transcript of what the program sends on `c` (`a` then `b`): one line
   `net C: <bytes>` on standard error, escaped */
static void clv_net_transcript(uint64_t c, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn) {
  fflush(stdout);
  fprintf(stderr, "net %llu: ", (unsigned long long)c);
  for (int part = 0; part < 2; part++) {
    const uint8_t *src = part ? b : a;
    uint64_t n = part ? bn : an;
    for (uint64_t i = 0; i < n; i++) {
      uint8_t x = src[i];
      if (x == 10) fputs("\\n", stderr);
      else if (x == 92) fputs("\\\\", stderr);
      else if (x >= 32 && x < 127) fputc(x, stderr);
      else fprintf(stderr, "\\x%02x", x);
    }
  }
  fputc('\n', stderr);
}

uint64_t clever_net_send(uint8_t *net, uint64_t c, uint8_t *src, uint64_t n) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener || h->shut) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    clv_net_transcript(c, src, n, 0, 0);
    pthread_mutex_unlock(&clv_net_mu);
    return n;
  }
  if (clv_net_fd_kind(c) != 1 || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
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

/* the most bytes one writev / sendfile call is asked for (a partial write resumes) */
#define CLV_NET_CHUNK ((uint64_t)1 << 30)

uint64_t clever_net_send2(uint8_t *net, uint64_t c, uint8_t *hdr, uint64_t hn, uint8_t *body, uint64_t bn) {
  /* a count is below CLV_AGAIN */
  if (bn > UINT64_MAX - 2 || hn > UINT64_MAX - 2 - bn) {
    clv_net_op(net);
    return CLV_FAIL;
  }
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener || h->shut) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    clv_net_transcript(c, hdr, hn, body, bn);
    pthread_mutex_unlock(&clv_net_mu);
    return hn + bn;
  }
  if (clv_net_fd_kind(c) != 1 || hn > (uint64_t)SIZE_MAX || bn > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t total = hn + bn, put = 0;
  while (put < total) {
    struct iovec iov[2];
    int k = 0;
    uint64_t room = CLV_NET_CHUNK;
    if (put < hn) {
      uint64_t m = hn - put < room ? hn - put : room;
      iov[k].iov_base = hdr + put;
      iov[k].iov_len = (size_t)m;
      room -= m;
      k++;
    }
    uint64_t boff = put < hn ? 0 : put - hn;
    if (room && bn > boff) {
      uint64_t m = bn - boff < room ? bn - boff : room;
      iov[k].iov_base = body + boff;
      iov[k].iov_len = (size_t)m;
      k++;
    }
    ssize_t r = writev((int)(c - 1), iov, k);
    if (r < 0 && errno == EINTR) continue;
    if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return put ? put : CLV_AGAIN;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

/* CLEVER_NET_NO_SENDFILE=1: `sendFile` always takes the pread + send path (the tests run it) */
static int clv_net_no_sendfile(void) {
  static _Atomic int v = -1;
  int x = atomic_load_explicit(&v, memory_order_relaxed);
  if (x < 0) {
    const char *e = getenv("CLEVER_NET_NO_SENDFILE");
    x = e && *e && strcmp(e, "0") != 0;
    atomic_store_explicit(&v, x, memory_order_relaxed);
  }
  return x;
}

/* `n` bytes of file `fd` from `off` sent on socket `s` through a buffer: how many were sent
   (stops early when the socket would block), or -1 with errno */
static int64_t clv_net_copy_send(int fd, int s, uint64_t off, uint64_t n) {
  uint8_t buf[65536];
  uint64_t put = 0;
  while (put < n) {
    size_t want = n - put < sizeof buf ? (size_t)(n - put) : sizeof buf;
    ssize_t r = pread(fd, buf, want, (off_t)(off + put));
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return put ? (int64_t)put : -1;
    if (r == 0) break;
    size_t got = (size_t)r, sent = 0;
    while (sent < got) {
      ssize_t w = send(s, buf + sent, got - sent, 0);
      if (w < 0 && errno == EINTR) continue;
      if (w < 0) {
        int e = errno;
        put += sent;
        if (put) return (int64_t)put;
        errno = e;
        return -1;
      }
      if (w == 0) return (int64_t)(put + sent);
      sent += (size_t)w;
    }
    put += got;
  }
  return (int64_t)put;
}

uint64_t clever_net_send_file(uint8_t *net, uint8_t *fs, uint64_t f, uint64_t c, uint64_t off, uint64_t len) {
  int mode = clv_net_op(net);
  clv_fs_op(fs);
  int fm = clv_fs_mode(f);
  if ((fm != 0 && fm != 3) || off > (uint64_t)INT64_MAX) return CLV_FAIL;
  int fd = (int)(f - 1);
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) return CLV_FAIL;
  uint64_t size = (uint64_t)st.st_size;
  uint64_t avail = off >= size ? 0 : (size - off < len ? size - off : len);
  if (mode == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    int ok = h && !h->listener && !h->shut;
    pthread_mutex_unlock(&clv_net_mu);
    if (!ok || avail > (uint64_t)SIZE_MAX) return CLV_FAIL;
    uint8_t *b = malloc(avail ? (size_t)avail : 1);
    if (!b) return CLV_FAIL;
    uint64_t got = 0;
    while (got < avail) {
      ssize_t r = pread(fd, b + got, (size_t)(avail - got), (off_t)(off + got));
      if (r < 0 && errno == EINTR) continue;
      if (r <= 0) break;
      got += (uint64_t)r;
    }
    pthread_mutex_lock(&clv_net_mu);
    clv_net_transcript(c, b, got, 0, 0);
    pthread_mutex_unlock(&clv_net_mu);
    free(b);
    return got;
  }
  if (clv_net_fd_kind(c) != 1) return CLV_FAIL;
  int s = (int)(c - 1);
  uint64_t put = 0;
  int fallback = clv_net_no_sendfile();
  while (put < avail && !fallback) {
    uint64_t want = avail - put < CLV_NET_CHUNK ? avail - put : CLV_NET_CHUNK;
#if defined(__APPLE__)
    off_t sb = (off_t)want; /* 0 would mean "to the end of the file": `want` is never 0 */
    int r = sendfile(fd, s, (off_t)(off + put), &sb, NULL, 0);
    if (sb > 0) put += (uint64_t)sb; /* also the partial count of an EAGAIN or EINTR */
    if (r == 0) {
      if (sb == 0) break; /* the file ended (it shrank) */
      continue;
    }
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) return put ? put : CLV_AGAIN;
    if (errno == ENOTSUP || errno == EOPNOTSUPP || errno == EINVAL || errno == ENOTSOCK) {
      fallback = 1;
      break;
    }
    return put ? put : CLV_FAIL;
#elif defined(__linux__)
    off_t o = (off_t)(off + put); /* by pointer: the handle's position does not move */
    ssize_t r = sendfile(s, fd, &o, (size_t)want);
    if (r > 0) {
      put += (uint64_t)r;
      continue;
    }
    if (r == 0) break;
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) return put ? put : CLV_AGAIN;
    if (errno == EINVAL || errno == ENOSYS || errno == EOPNOTSUPP) {
      fallback = 1;
      break;
    }
    return put ? put : CLV_FAIL;
#else
    fallback = 1;
#endif
  }
  if (fallback && put < avail) {
    int64_t r = clv_net_copy_send(fd, s, off + put, avail - put);
    if (r < 0) {
      if (put) return put;
      return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
    }
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_net_recv_timeout(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n, uint64_t ms) {
  int mode = clv_net_init();
  if (mode != 1 && ms != UINT64_MAX) {
    if (clv_net_fd_kind(c) != 1) {
      clv_net_op(net);
      return CLV_FAIL;
    }
    uint64_t start = clv_net_now_ms();
    if (start == UINT64_MAX) {
      clv_net_op(net);
      return CLV_FAIL;
    }
    uint64_t cap_ms = ms > 1000000000 ? 1000000000 : ms;
    uint64_t deadline = start + cap_ms;
    struct pollfd pf = {(int)(c - 1), POLLIN, 0};
    for (;;) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) {
        clv_net_op(net);
        return CLV_FAIL;
      }
      int rem = now < deadline ? (int)(deadline - now) : 0;
      int r = poll(&pf, 1, rem);
      if (r > 0) break;
      if (r == 0) {
        clv_net_op(net);
        return CLV_AGAIN;
      }
      if (errno != EINTR) {
        clv_net_op(net);
        return CLV_FAIL;
      }
      if (rem == 0) {
        clv_net_op(net);
        return CLV_AGAIN;
      }
    }
  }
  return clever_net_recv(net, c, buf, n);
}

uint64_t clever_net_shutdown(uint8_t *net, uint64_t c) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    h->shut = 1;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (clv_net_fd_kind(c) != 1) return CLV_FAIL;
  return shutdown((int)(c - 1), SHUT_WR) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_set_nodelay(uint8_t *net, uint64_t c, uint64_t on) {
  if (clv_net_op(net) == 1) {
    if (on > 1) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    uint64_t r = h && !h->listener ? 0 : CLV_FAIL;
    pthread_mutex_unlock(&clv_net_mu);
    return r;
  }
  if (on > 1 || clv_net_fd_kind(c) != 1) return CLV_FAIL;
  int v = (int)on;
  return setsockopt((int)(c - 1), IPPROTO_TCP, TCP_NODELAY, &v, sizeof v) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_peer_addr(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  char text[80];
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    snprintf(text, sizeof text, "127.0.0.1:%llu", (unsigned long long)(50000 + h->idx));
    pthread_mutex_unlock(&clv_net_mu);
  } else {
    if (clv_net_fd_kind(c) != 1) return CLV_FAIL;
    struct sockaddr_storage a;
    socklen_t len = sizeof a;
    char host[INET6_ADDRSTRLEN];
    if (getpeername((int)(c - 1), (struct sockaddr *)&a, &len) != 0) return CLV_FAIL;
    if (a.ss_family == AF_INET6) {
      struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&a;
      if (!inet_ntop(AF_INET6, &a6->sin6_addr, host, sizeof host)) return CLV_FAIL;
      snprintf(text, sizeof text, "[%s]:%u", host, ntohs(a6->sin6_port));
    } else if (a.ss_family == AF_INET) {
      struct sockaddr_in *a4 = (struct sockaddr_in *)&a;
      if (!inet_ntop(AF_INET, &a4->sin_addr, host, sizeof host)) return CLV_FAIL;
      snprintf(text, sizeof text, "%s:%u", host, ntohs(a4->sin_port));
    } else if (a.ss_family == AF_UNIX) {
      snprintf(text, sizeof text, "unix");
    } else {
      return CLV_FAIL;
    }
  }
  uint64_t L = strlen(text);
  size_t cp = (size_t)(L < n ? L : n);
  if (cp) memcpy(buf, text, cp);
  return L;
}

uint64_t clever_net_close(uint8_t *net, uint64_t h) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(h);
    if (!x) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    x->open = 0;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return CLV_FAIL;
  pthread_mutex_lock(&clv_net_mu);
  size_t idx = (size_t)(h - 1);
  if (idx >= clv_net_nfds || !clv_net_fds[idx]) {
    pthread_mutex_unlock(&clv_net_mu);
    return CLV_FAIL;
  }
  clv_net_fds[idx] = 0;
  int r = close((int)idx);
  pthread_mutex_unlock(&clv_net_mu);
  return r == 0 ? 0 : CLV_FAIL;
}

/* ---- readiness ---------------------------------------------------------------------- */

uint64_t clever_net_poller(uint8_t *net) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {2, 0, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
#ifdef __linux__
  int fd = epoll_create1(EPOLL_CLOEXEC);
#else
  int fd = kqueue();
  if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return 0;
  }
#endif
  if (fd < 0) return 0;
  if (!clv_net_track_fd(fd, 3)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(p), *y = clv_net_get_locked(h);
    if (!x || x->listener != 2 || !y || y->listener == 2 || interest > 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    y->watch = interest ? p : 0;
    y->interest = interest;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  int hk = clv_net_fd_kind(h);
  if (clv_net_fd_kind(p) != 3 || (hk != 1 && hk != 2 && hk != 4) || interest > 3) return CLV_FAIL;
  int fd = (int)(h - 1);
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return CLV_FAIL;
#ifdef __linux__
  if (interest == 0) {
    if (epoll_ctl((int)(p - 1), EPOLL_CTL_DEL, fd, 0) != 0 && errno != ENOENT) return CLV_FAIL;
    return 0;
  }
  struct epoll_event ev = {0};
  ev.events = (interest & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (interest & 2 ? EPOLLOUT : 0);
  ev.data.u64 = h;
  if (epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) != 0) {
    if (errno != ENOENT || epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) != 0) return CLV_FAIL;
  }
#else
  struct kevent ch[2];
  EV_SET(&ch[0], fd, EVFILT_READ, EV_ADD | (interest & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  EV_SET(&ch[1], fd, EVFILT_WRITE, EV_ADD | (interest & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  if (kevent((int)(p - 1), ch, 2, 0, 0, 0) != 0) return CLV_FAIL;
#endif
  return 0;
}

uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms) {
  uint64_t max = n / 16;
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(p);
    if (!x || x->listener != 2) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    if (max == 0) {
      pthread_mutex_unlock(&clv_net_mu);
      return 0;
    }
    uint64_t k = 0;
    for (size_t i = 0; i < clv_net_nhs && k < max; i++) {
      clv_net_h *y = &clv_net_hs[i];
      if (!y->open || y->watch != p || !y->interest) continue;
      uint64_t fl = 0;
      if (y->listener == 1) fl = (y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0;
      else if (y->listener == 3) fl = ((y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0) | (y->interest & 2);
      else fl = (y->interest & 1) | (y->interest & 2);
      if (!fl) continue;
      clv_io_st(evs + 16 * k, (uint64_t)i + 1);
      clv_io_st(evs + 16 * k + 8, fl);
      k++;
    }
    pthread_mutex_unlock(&clv_net_mu);
    return k ? k : CLV_FAIL;
  }
  if (clv_net_fd_kind(p) != 3) return CLV_FAIL;
  if (max == 0) return 0;
  if (max > 1024) max = 1024;
  uint64_t deadline = UINT64_MAX;
  if (ms != UINT64_MAX) {
    uint64_t start = clv_net_now_ms();
    if (start == UINT64_MAX) return CLV_FAIL;
    deadline = start + (ms > 1000000000 ? 1000000000 : ms);
  }
#ifdef __linux__
  struct epoll_event ev[1024];
  int r;
  for (;;) {
    int timeout = -1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return CLV_FAIL;
      timeout = now < deadline ? (int)(deadline - now) : 0;
    }
    r = epoll_wait((int)(p - 1), ev, (int)max, timeout);
    if (r >= 0) break;
    if (errno != EINTR) return CLV_FAIL;
    if (timeout == 0) { r = 0; break; }
  }
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].events & EPOLLIN ? 1 : 0) | (ev[i].events & EPOLLOUT ? 2 : 0) |
      (ev[i].events & (EPOLLHUP | EPOLLRDHUP) ? 4 : 0) | (ev[i].events & EPOLLERR ? 8 : 0);
    clv_io_st(evs + 16 * i, ev[i].data.u64);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#else
  struct kevent ev[1024];
  int r;
  for (;;) {
    struct timespec ts, *tp = 0;
    uint64_t rem = 1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return CLV_FAIL;
      rem = now < deadline ? deadline - now : 0;
      ts.tv_sec = (time_t)(rem / 1000);
      ts.tv_nsec = (long)(rem % 1000) * 1000000;
      tp = &ts;
    }
    r = kevent((int)(p - 1), 0, 0, ev, (int)max, tp);
    if (r >= 0) break;
    if (errno != EINTR) return CLV_FAIL;
    if (rem == 0) { r = 0; break; }
  }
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
  if (clv_net_op(net) == 1) return 0;
  int sv[2];
#ifdef SOCK_CLOEXEC
  if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) != 0) return 0;
#else
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 0;
  if (fcntl(sv[0], F_SETFD, FD_CLOEXEC) != 0 || fcntl(sv[1], F_SETFD, FD_CLOEXEC) != 0) {
    close(sv[0]);
    close(sv[1]);
    return 0;
  }
#endif
  /* room for a loop iteration's traffic between two threads: the default buffers (8 KiB
     on macOS) split a batch of pipelined commands into many writes and wake-ups */
  for (int i = 0; i < 2; i++) {
    int sz = 4 << 20;
    setsockopt(sv[i], SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    setsockopt(sv[i], SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
  }
  if (!clv_net_track_fd(sv[0], 1) || !clv_net_track_fd(sv[1], 1)) {
    pthread_mutex_lock(&clv_net_mu);
    if ((size_t)sv[0] < clv_net_nfds) clv_net_fds[sv[0]] = 0;
    if ((size_t)sv[1] < clv_net_nfds) clv_net_fds[sv[1]] = 0;
    close(sv[0]);
    close(sv[1]);
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  return ((uint64_t)sv[0] + 1) << 32 | ((uint64_t)sv[1] + 1);
}

/* ---- UDP sockets -------------------------------------------------------------------- */

uint64_t clever_net_udp_bind(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  if (clv_net_op(net) == 1) {
    if (port > 65535) return 0;
    clv_net_h h = {3, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  char text[64];
  if (n == 0 || !addr || n >= sizeof text || port > 65535 || memchr(addr, 0, (size_t)n)) return 0;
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
  int fd = clv_socket_cloexec(ss.ss_family, SOCK_DGRAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (ss.ss_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 4)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_udp_port(uint8_t *net, uint64_t s) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    uint64_t p = h && h->listener == 3 ? h->port : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return p;
  }
  if (clv_net_fd_kind(s) != 4) return 0;
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(s - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
  if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
  return 0;
}

uint64_t clever_net_udp_send_to(uint8_t *net, uint64_t s, uint8_t *host, uint64_t hn,
    uint64_t port, uint8_t *src, uint64_t sn) {
  if (clv_net_op(net) == 1) {
    if (hn == 0 || !host || hn >= 256 || port > 65535 || memchr(host, 0, (size_t)hn)) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    if (!h || h->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    fflush(stdout);
    fprintf(stderr, "udp %llu -> %.*s:%llu: ", (unsigned long long)s, (int)hn, (const char *)host,
        (unsigned long long)port);
    for (uint64_t i = 0; i < sn; i++) {
      uint8_t b = src[i];
      if (b == 10) fputs("\\n", stderr);
      else if (b == 92) fputs("\\\\", stderr);
      else if (b >= 32 && b < 127) fputc(b, stderr);
      else fprintf(stderr, "\\x%02x", b);
    }
    fputc('\n', stderr);
    pthread_mutex_unlock(&clv_net_mu);
    return sn;
  }
  char name[256];
  if (clv_net_fd_kind(s) != 4 || hn == 0 || !host || hn >= sizeof name || port > 65535 ||
      memchr(host, 0, (size_t)hn) || sn > (uint64_t)SIZE_MAX || (sn > 0 && !src)) return CLV_FAIL;
  memcpy(name, host, (size_t)hn);
  name[hn] = 0;
  struct sockaddr_storage ss = {0};
  socklen_t sl = 0;
  struct sockaddr_in *a4 = (struct sockaddr_in *)&ss;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&ss;
  const void *payload = sn ? (const void *)src : (const void *)"";
  if (inet_pton(AF_INET, name, &a4->sin_addr) == 1) {
    a4->sin_family = AF_INET;
    a4->sin_port = htons((uint16_t)port);
    sl = sizeof *a4;
  } else if (inet_pton(AF_INET6, name, &a6->sin6_addr) == 1) {
    a6->sin6_family = AF_INET6;
    a6->sin6_port = htons((uint16_t)port);
    sl = sizeof *a6;
  } else {
    struct sockaddr_storage local = {0};
    socklen_t ll = sizeof local;
    int fam = AF_UNSPEC;
    if (getsockname((int)(s - 1), (struct sockaddr *)&local, &ll) == 0) fam = local.ss_family;
    char ps[16];
    snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
    struct addrinfo hints = {0}, *res = 0;
    hints.ai_family = fam;
    hints.ai_socktype = SOCK_DGRAM;
    if (getaddrinfo(name, ps, &hints, &res) != 0 || !res) return CLV_FAIL;
    if (res->ai_addrlen > sizeof ss) {
      freeaddrinfo(res);
      return CLV_FAIL;
    }
    memcpy(&ss, res->ai_addr, res->ai_addrlen);
    sl = res->ai_addrlen;
    freeaddrinfo(res);
  }
  ssize_t r;
  do r = sendto((int)(s - 1), payload, (size_t)sn, 0, (struct sockaddr *)&ss, sl);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

uint64_t clever_net_udp_recv_from(uint8_t *net, uint64_t s, uint8_t *buf, uint64_t bn,
    uint8_t *peer, uint64_t pn) {
  if (clv_net_op(net) == 1) {
    if (bn > (uint64_t)SIZE_MAX || pn > (uint64_t)SIZE_MAX) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    if (!h || h->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    if (clv_net_next >= clv_net_npeers) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_AGAIN;
    }
    size_t idx = clv_net_next++;
    size_t cp = clv_net_peer_len[idx] < bn ? clv_net_peer_len[idx] : (size_t)bn;
    if (cp && buf) memcpy(buf, clv_net_peers[idx], cp);
    char text[80];
    snprintf(text, sizeof text, "127.0.0.1:%llu", (unsigned long long)(50000 + idx));
    if (pn && peer) {
      memset(peer, 0, (size_t)pn);
      size_t L = strlen(text);
      size_t pc = L < pn ? L : (size_t)pn;
      if (pc) memcpy(peer, text, pc);
    }
    pthread_mutex_unlock(&clv_net_mu);
    return (uint64_t)cp;
  }
  if (clv_net_fd_kind(s) != 4 || bn > (uint64_t)SIZE_MAX || pn > (uint64_t)SIZE_MAX ||
      (bn > 0 && !buf) || (pn > 0 && !peer)) return CLV_FAIL;
  uint8_t dummy = 0;
  struct sockaddr_storage from = {0};
  socklen_t flen = sizeof from;
  ssize_t r;
  do r = recvfrom((int)(s - 1), bn ? (void *)buf : (void *)&dummy, (size_t)bn, 0,
      (struct sockaddr *)&from, &flen);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  if (pn) {
    memset(peer, 0, (size_t)pn);
    char text[80] = {0};
    char host[INET6_ADDRSTRLEN];
    if (from.ss_family == AF_INET6) {
      struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&from;
      if (inet_ntop(AF_INET6, &a6->sin6_addr, host, sizeof host))
        snprintf(text, sizeof text, "[%s]:%u", host, ntohs(a6->sin6_port));
    } else if (from.ss_family == AF_INET) {
      struct sockaddr_in *a4 = (struct sockaddr_in *)&from;
      if (inet_ntop(AF_INET, &a4->sin_addr, host, sizeof host))
        snprintf(text, sizeof text, "%s:%u", host, ntohs(a4->sin_port));
    }
    size_t L = strlen(text);
    size_t pc = L < pn ? L : (size_t)pn;
    if (pc) memcpy(peer, text, pc);
  }
  return (uint64_t)r;
}

uint64_t clever_net_udp_close(uint8_t *net, uint64_t s) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(s);
    if (!x || x->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    x->open = 0;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (s == 0 || s - 1 > (uint64_t)INT_MAX) return CLV_FAIL;
  pthread_mutex_lock(&clv_net_mu);
  size_t idx = (size_t)(s - 1);
  if (idx >= clv_net_nfds || clv_net_fds[idx] != 4) {
    pthread_mutex_unlock(&clv_net_mu);
    return CLV_FAIL;
  }
  clv_net_fds[idx] = 0;
  int r = close((int)idx);
  pthread_mutex_unlock(&clv_net_mu);
  return r == 0 ? 0 : CLV_FAIL;
}
