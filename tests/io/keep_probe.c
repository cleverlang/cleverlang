/* tests/io/netunix.sh: what the kernel holds for the TCP sockets of `netunix keep`, one line
 * `keepalive IDLE INTERVAL COUNT` for each that has keepalive on. macOS: a library inserted into
 * the program, which looks when it ends. Linux: a program given the other's process id. */
#define _GNU_SOURCE
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>
#ifdef __APPLE__
#define IDLE TCP_KEEPALIVE
#else
#include <sys/syscall.h>
#define IDLE TCP_KEEPIDLE
#endif

static int option(int fd, int level, int name) {
  int v = 0;
  socklen_t n = sizeof v;
  return getsockopt(fd, level, name, &v, &n) == 0 ? v : -1;
}
static void show(int fd) {
  if (option(fd, IPPROTO_TCP, IDLE) < 0 || option(fd, SOL_SOCKET, SO_KEEPALIVE) == 0) return;
  dprintf(2, "keepalive %d %d %d\n", option(fd, IPPROTO_TCP, IDLE),
          option(fd, IPPROTO_TCP, TCP_KEEPINTVL), option(fd, IPPROTO_TCP, TCP_KEEPCNT));
}
#ifdef __APPLE__
__attribute__((destructor)) static void look(void) {
  for (int fd = 0; fd < 64; fd++) show(fd);
}
#else
int main(int argc, char **argv) {
  int pid = argc > 1 ? (int)syscall(434 /* pidfd_open */, atoi(argv[1]), 0) : -1;
  if (pid < 0) return 1;
  for (int fd = 0; fd < 64; fd++) {
    int copy = (int)syscall(438 /* pidfd_getfd */, pid, fd, 0);
    if (copy >= 0) { show(copy); close(copy); }
  }
  return 0;
}
#endif
