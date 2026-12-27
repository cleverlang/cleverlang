/* tests/sandbox/run.sh, linux.sh: linked into an executable (`--link probe_unix.c`), it runs
 * after `main`, inside the kernel sandbox, and tries Unix domain sockets straight through libc:
 *
 *   connect_outside   connect to $PROBE_OUT/out.sock (a socket file nobody listens on, so
 *                     ECONNREFUSED counts as allowed)
 *   bind_outside      bind $PROBE_OUT/new.sock
 *   bind_root         bind $PROBE_ROOT/probe.sock
 *   pair              socketpair, which reaches nothing outside the process
 *
 * One line, `unix NAME=RESULT ...`: `ok` or the errno's name. */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/socket.h>
#include <sys/un.h>

static const char *at(const char *dir, const char *name, int serve) {
  struct sockaddr_un a;
  memset(&a, 0, sizeof a);
  a.sun_family = AF_UNIX;
  if (!dir || snprintf(a.sun_path, sizeof a.sun_path, "%s/%s", dir, name) >= (int)sizeof a.sun_path) return "bad path";
  int fd = socket(AF_UNIX, SOCK_STREAM, 0);
  int r = fd < 0 ? -1 : serve ? bind(fd, (struct sockaddr *)&a, sizeof a) : connect(fd, (struct sockaddr *)&a, sizeof a);
  int e = errno;
  if (fd >= 0) close(fd);
  return r == 0 ? "ok" : e == EPERM ? "EPERM" : e == EACCES ? "EACCES" : e == ECONNREFUSED ? "ok(ECONNREFUSED)" : strerror(e);
}
static void probe(void) {
  int sv[2];
  const char *out = getenv("PROBE_OUT"), *root = getenv("PROBE_ROOT");
  fflush(stdout);
  printf("unix connect_outside=%s", at(out, "out.sock", 0));
  printf(" bind_outside=%s", at(out, "new.sock", 1));
  printf(" bind_root=%s", at(root, "probe.sock", 1));
  printf(" pair=%s\n", socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0 ? "ok" : strerror(errno));
  fflush(stdout);
}
__attribute__((constructor)) static void start(void) { atexit(probe); }
