/* Looks into executables of `cleverc exe` from outside (exe_security_parity.py). They have no
 * symbols, no libc and no hooks, so:
 *
 * macOS: a library for DYLD_INSERT_LIBRARIES.
 *   PROBE=sandbox   after the program's own sandbox_init (interposed; the real one runs) try what
 *                   it may not do. PROBE=open: the same at once, for a build without --sandbox.
 *   PROBE=refuse    sandbox_init fails.
 *   PROBE=watch     a thread answers each byte on descriptor 3 on descriptor 4 with the DIT bit of
 *                   the main thread and how many words of the expanded key are on its stack.
 * Linux: a static program without libc (clang -nostdlib), a ptrace parent.
 *   steps PROG ARG  single-step it: a hash of the addresses run with PSTATE.DIT set, and how often
 *                   the bit went on and off
 *   calls PROG      at its first write to standard output, make system calls in its place */
#include <stddef.h>
#include <stdint.h>
#define WORDS 64
static uint64_t expanded(uint64_t i) {
  static const uint64_t key[4] = {0x0123456789abcdefULL, 0xfedcba9876543210ULL, 0x0f1e2d3c4b5a6978ULL, 0x8796a5b4c3d2e1f0ULL};
  return key[i & 3] ^ (i * 0x9E3779B97F4A7C15ULL);
}
#ifdef __APPLE__
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <mach/mach.h>
#include <pthread.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
extern int sandbox_init(const char *, uint64_t, char **);
static const char *why(int bad) { return !bad ? "ok" : errno == EPERM ? "EPERM" : errno == ECONNREFUSED ? "ok" : strerror(errno); }
static void attempts(void) {
  char line[1024], file[600];
  int fd = open("/etc/passwd", O_RDONLY);
  int n = snprintf(line, sizeof line, "probe open=%s", why(fd < 0));
  const char *root = getenv("PROBE_ROOT"), *out = getenv("PROBE_OUT");
  snprintf(file, sizeof file, "%s/probe.txt", root);
  fd = open(file, O_CREAT | O_WRONLY, 0600);
  n += snprintf(line + n, sizeof line - n, " create=%s", why(fd < 0));
  snprintf(file, sizeof file, "%s/probe.txt", out);
  fd = open(file, O_CREAT | O_WRONLY, 0600);
  n += snprintf(line + n, sizeof line - n, " outside=%s", why(fd < 0));
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  int s = socket(AF_INET, SOCK_STREAM, 0);
  n += snprintf(line + n, sizeof line - n, " bind=%s", why(bind(s, (void *)&a, sizeof a) < 0));
  s = socket(AF_INET, SOCK_STREAM, 0);
  a.sin_port = htons(9);
  n += snprintf(line + n, sizeof line - n, " connect=%s", why(connect(s, (void *)&a, sizeof a) < 0));
  pid_t p = fork();
  if (p == 0) _exit(0);
  n += snprintf(line + n, sizeof line - n, " fork=%s", why(p < 0));
  char *argv[] = {"true", 0}, *env[] = {0};
  int e = posix_spawn(&p, "/usr/bin/true", 0, 0, argv, env);
  errno = e;
  n += snprintf(line + n, sizeof line - n, " exec=%s\n", why(e != 0));
  write(2, line, n);
}
static int init(const char *profile, uint64_t flags, char **err) {
  const char *mode = getenv("PROBE");
  if (mode && !strcmp(mode, "refuse")) { *err = "refused by the test"; return -1; }
  int r = sandbox_init(profile, flags, err);
  if (r == 0 && mode && !strcmp(mode, "sandbox")) attempts();
  return r;
}
__attribute__((used, section("__DATA,__interpose"))) static struct { const void *a, *b; } hook = {init, sandbox_init};
static thread_t mainThread;
static pthread_t mainPthread;
static void *watch(void *unused) {
  char c;
  while (read(3, &c, 1) == 1) {
    arm_thread_state64_t st;
    mach_msg_type_number_t count = ARM_THREAD_STATE64_COUNT;
    thread_suspend(mainThread);
    thread_get_state(mainThread, ARM_THREAD_STATE64, (thread_state_t)&st, &count);
    uint64_t sp = __darwin_arm_thread_state64_get_sp(st);
    uint64_t end = (uint64_t)pthread_get_stackaddr_np(mainPthread);
    int hits = 0;
    /* the frames in use are searched too: main does not hold these words */
    for (uint64_t p = (sp - 2000000) & ~7ULL; p < end; p += 8)
      for (uint64_t i = 1; i < WORDS; i++) hits += *(volatile uint64_t *)p == expanded(i);
    thread_resume(mainThread);
    char line[80];
    int n = snprintf(line, sizeof line, "dit=%d words=%d\n", (int)(st.__cpsr >> 24) & 1, hits);
    write(4, line, n);
  }
  return 0;
}
__attribute__((constructor)) static void start(void) {
  const char *mode = getenv("PROBE");
  if (mode && !strcmp(mode, "open")) attempts();
  if (mode && !strcmp(mode, "watch")) {
    pthread_t t;
    mainThread = mach_thread_self();
    mainPthread = pthread_self();
    pthread_create(&t, 0, watch, 0);
  }
}
#else
#if defined(__aarch64__)
enum { READ = 63, WRITE = 64, EXIT = 93, CLONE = 220, EXECVE = 221, WAIT4 = 260, PTRACE = 117, KILL = 129, OPENAT = 56, SOCKET = 198, BIND = 200, CONNECT = 203, MMAP = 222, MPROTECT = 226, IOURING = 425 };
struct regs { uint64_t r[31], sp, pc, state; };
#define NR(g) (g).r[8]
#define RET(g) (g).r[0]
#define PC(g) (g).pc
#define SP(g) (g).sp
#define INSN 4
static void args(struct regs *g, long nr, const long *a) { for (int i = 0; i < 6; i++) g->r[i] = a[i]; g->r[8] = nr; }
static long sys(long n, long a, long b, long c, long d, long e, long f) {
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c, x3 __asm__("x3") = d, x4 __asm__("x4") = e, x5 __asm__("x5") = f;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory");
  return x0;
}
__asm__(".globl _start\n_start: mov x0, sp\n bl run\n");
#else
enum { READ = 0, WRITE = 1, EXIT = 60, CLONE = 56, EXECVE = 59, WAIT4 = 61, PTRACE = 101, KILL = 62, OPENAT = 257, SOCKET = 41, BIND = 49, CONNECT = 42, MMAP = 9, MPROTECT = 10, IOURING = 425 };
struct regs { uint64_t r15, r14, r13, r12, bp, bx, r11, r10, r9, r8, ax, cx, dx, si, di, orig, ip, cs, flags, sp, ss, fs, gs, ds, es, fs_, gs_; };
#define NR(g) (g).orig
#define RET(g) (g).ax
#define PC(g) (g).ip
#define SP(g) (g).sp
#define INSN 2
static void args(struct regs *g, long nr, const long *a) { g->di = a[0]; g->si = a[1]; g->dx = a[2]; g->r10 = a[3]; g->r8 = a[4]; g->r9 = a[5]; g->ax = nr; }
static long sys(long n, long a, long b, long c, long d, long e, long f) {
  register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9) : "rcx", "r11", "memory");
  return r;
}
__asm__(".globl _start\n_start: mov %rsp, %rdi\n and $-16, %rsp\n call run\n");
#endif
void *memcpy(void *d, const void *s, size_t n) { for (size_t i = 0; i < n; i++) ((volatile char *)d)[i] = ((const char *)s)[i]; return d; }
void *memset(void *d, int c, size_t n) { for (size_t i = 0; i < n; i++) ((volatile char *)d)[i] = c; return d; }
static void text(const char *s) { long n = 0; while (s[n]) n++; sys(WRITE, 2, (long)s, n, 0, 0, 0); }
static void num(uint64_t x) { char b[24]; int i = 23; b[i] = 0; do { b[--i] = '0' + x % 10; x /= 10; } while (x); text(b + i); }
static long trace(long op, long pid, long a, long b) { return sys(PTRACE, op, pid, a, b, 0, 0); }
static void get(long pid, struct regs *g) { struct { void *p; uint64_t n; } v = {g, sizeof *g}; trace(0x4204, pid, 1, (long)&v); }
static void set(long pid, struct regs *g) { struct { void *p; uint64_t n; } v = {g, sizeof *g}; trace(0x4205, pid, 1, (long)&v); }
static int status;
static long wait(long pid) { status = 0; return sys(WAIT4, pid, (long)&status, 0x40000000, 0, 0, 0); }
static int stopped(void) { return (status & 255) == 127; }
static void put(long pid, uint64_t at, const void *p, int n) { for (int i = 0; i < n; i += 8) trace(4, pid, at + i, *(const long *)((const char *)p + i)); }
/* a system call in the place of the one that pid has just left (g: its registers then) */
static long call(long pid, struct regs g, long nr, long a, long b, long c, long d, long e, long f) {
  long v[6] = {a, b, c, d, e, f};
  PC(g) -= INSN;
  args(&g, nr, v);
  set(pid, &g);
  for (int i = 0; i < 2; i++) {
    trace(24, pid, 0, 0);
    wait(pid);
    /* the event stop of a new process comes in between */
    while (stopped() && (status >> 16)) { trace(24, pid, 0, 0); wait(pid); }
    if (!stopped()) return 0;
  }
  get(pid, &g);
  return (long)RET(g);
}
static void result(const char *name, long r) {
  text(" "); text(name); text("=");
  if (r >= 0 || r == -111) text("ok"); else if (r == -1) text("EPERM"); else if (r == -13) text("EACCES"); else { text("errno"); num(-r); }
}
static void calls(long pid) {
  struct regs g;
  do {
    trace(24, pid, 0, 0); wait(pid);
    if (!stopped()) { text("probe: the program ended first\n"); sys(EXIT, 1, 0, 0, 0, 0, 0); }
    get(pid, &g);
  } while (NR(g) != WRITE);
  trace(24, pid, 0, 0); wait(pid); get(pid, &g);
  /* strings and addresses, far below the stack in use */
  static const char passwd[32] = "/etc/passwd", in[32] = "/tmp/root/probe.txt", out[32] = "/tmp/out/probe.txt", exe[32] = "/bin/true";
  static const unsigned char any[16] = {2, 0, 0, 0, 127, 0, 0, 1}, nine[16] = {2, 0, 0, 9, 127, 0, 0, 1};
  uint64_t m = (SP(g) - 65536) & ~15ULL;
  put(pid, m, passwd, 32); put(pid, m + 32, in, 32); put(pid, m + 64, out, 32); put(pid, m + 96, exe, 32);
  put(pid, m + 128, any, 16); put(pid, m + 144, nine, 16);
  text("probe");
  result("open", call(pid, g, OPENAT, -100, m, 0, 0, 0, 0));
  result("create", call(pid, g, OPENAT, -100, m + 32, 0101, 0600, 0, 0));
  result("outside", call(pid, g, OPENAT, -100, m + 64, 0101, 0600, 0, 0));
  long s = call(pid, g, SOCKET, 2, 1, 0, 0, 0, 0);
  result("socket", s);
  if (s >= 0) {
    result("bind", call(pid, g, BIND, s, m + 128, 16, 0, 0, 0));
    result("connect", call(pid, g, CONNECT, call(pid, g, SOCKET, 2, 1, 0, 0, 0, 0), m + 144, 16, 0, 0, 0));
  }
  result("wx", call(pid, g, MMAP, 0, 4096, 7, 0x22, -1, 0));
  result("mprotect", call(pid, g, MPROTECT, m & ~4095ULL, 4096, 5, 0, 0, 0));
  result("io_uring", call(pid, g, IOURING, 0, 0, 0, 0, 0, 0) == -1 ? -1 : 0);
  long child = call(pid, g, CLONE, 17, 0, 0, 0, 0, 0);
  result("fork", child);
  if (child > 0) sys(KILL, child, 9, 0, 0, 0, 0);
  long e = call(pid, g, EXECVE, m + 96, 0, 0, 0, 0, 0);
  result("exec", e < 0 && e != -14 ? e : 0);
  text("\n");
  sys(KILL, pid, 9, 0, 0, 0, 0);
}
static void steps(long pid) {
  uint64_t n = 0, inside = 0, hash = 14695981039346656037ULL, on = 0, off = 0, was = 0;
  struct regs g;
#if defined(__aarch64__)
  while (stopped()) {
    get(pid, &g);
    uint64_t dit = (g.state >> 24) & 1;
    n++;
    if (dit) { inside++; hash = (hash ^ g.pc) * 1099511628211ULL; }
    on += dit && !was; off += was && !dit; was = dit;
    trace(9, pid, 0, 0); wait(pid);
  }
#endif
  text("steps "); num(n); text(" inside "); num(inside); text(" on "); num(on); text(" off "); num(off); text(" hash "); num(hash); text("\n");
}
void run(long *sp) {
  char **argv = (char **)(sp + 1), **env = argv + sp[0] + 1;
  long pid = sys(CLONE, 17, 0, 0, 0, 0, 0);
  if (pid == 0) {
    trace(0, 0, 0, 0);
    sys(EXECVE, (long)argv[2], (long)(argv + 2), (long)env, 0, 0, 0);
    sys(EXIT, 127, 0, 0, 0, 0, 0);
  }
  wait(pid);
  /* kill it with this process; stop new processes */
  trace(0x4200, pid, 0, 0x100000 | 2 | 8);
  if (argv[1][0] == 's') steps(pid); else calls(pid);
  sys(EXIT, 0, 0, 0, 0, 0, 0);
}
#endif
