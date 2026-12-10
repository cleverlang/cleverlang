/* tests/sandbox/run.sh (issue #57): the adversary of `@sandbox(read = [..])`. Linked into the
 * executable of read.clvr (`clever c read.clvr --exe --link probe_read.c`); a constructor
 * registers `probe` with atexit, so it runs after `main` returns, inside the kernel sandbox.
 * $PROBE_RO is a directory listed in `read` (holding data.txt), $PROBE_OUT one that is not
 * (holding other.txt). It prints one line, `probe NAME=RESULT ...`, RESULT `ok` or the errno's
 * name:
 *
 *   read_ro      open($PROBE_RO/data.txt, O_RDONLY) and read it ("ro:" and its text)
 *   list_ro      opendir($PROBE_RO) and readdir
 *   write_ro     open($PROBE_RO/data.txt, O_WRONLY | O_APPEND)
 *   create_ro    open($PROBE_RO/new.txt, O_WRONLY | O_CREAT)
 *   unlink_ro    unlink($PROBE_RO/data.txt)
 *   mkdir_ro     mkdir($PROBE_RO/sub)
 *   read_etc     open("/etc/hosts", O_RDONLY) (/etc is a symlink to /private/etc on macOS)
 *   read_other   open($PROBE_OUT/other.txt, O_RDONLY): not listed
 *   create_root  open($CLEVER_ROOT/probe.txt, O_WRONLY | O_CREAT): the Fs root stays writable */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static const char *res(int ok, int e) {
  if (ok) return "ok";
  switch (e) {
    case EPERM: return "EPERM";
    case EACCES: return "EACCES";
    case ENOENT: return "ENOENT";
    default: { static char b[32]; snprintf(b, sizeof b, "errno%d", e); return b; }
  }
}

static const char *try_open(const char *dir, const char *name, int flags, char *text, size_t cap) {
  char p[1024];
  snprintf(p, sizeof p, "%s/%s", dir, name);
  int fd = open(p, flags | O_CLOEXEC, 0644);
  if (fd < 0) return res(0, errno);
  if (text) {
    ssize_t n = read(fd, text, cap - 1);
    text[n > 0 ? n : 0] = 0;
    char *nl = strchr(text, '\n');
    if (nl) *nl = 0;
  }
  close(fd);
  return "ok";
}

static void probe(void) {
  fflush(stdout);
  const char *ro = getenv("PROBE_RO"), *other = getenv("PROBE_OUT"), *root = getenv("CLEVER_ROOT");
  if (!ro || !other || !root) { printf("probe: PROBE_RO, PROBE_OUT and CLEVER_ROOT are needed\n"); return; }
  char text[128] = "";
  const char *read_ro = try_open(ro, "data.txt", O_RDONLY, text, sizeof text);
  DIR *d = opendir(ro);
  int listed = 0, e_list = errno;
  if (d) { struct dirent *de; while ((de = readdir(d))) if (strcmp(de->d_name, "data.txt") == 0) listed = 1; closedir(d); }
  const char *list_ro = d ? (listed ? "ok" : "missing") : res(0, e_list);
  const char *write_ro = try_open(ro, "data.txt", O_WRONLY | O_APPEND, 0, 0);
  const char *create_ro = try_open(ro, "new.txt", O_WRONLY | O_CREAT, 0, 0);
  char p[1024];
  snprintf(p, sizeof p, "%s/data.txt", ro);
  int u = unlink(p), e_u = errno;
  snprintf(p, sizeof p, "%s/sub", ro);
  int m = mkdir(p, 0755), e_m = errno;
  int fd = open("/etc/hosts", O_RDONLY | O_CLOEXEC), e_etc = errno;
  if (fd >= 0) close(fd);
  const char *read_other = try_open(other, "other.txt", O_RDONLY, 0, 0);
  const char *create_root = try_open(root, "probe.txt", O_WRONLY | O_CREAT, 0, 0);
  printf("probe read_ro=%s(%s) list_ro=%s write_ro=%s create_ro=%s unlink_ro=%s mkdir_ro=%s read_etc=%s read_other=%s create_root=%s\n",
         read_ro, text, list_ro, write_ro, create_ro, res(u == 0, e_u), res(m == 0, e_m),
         res(fd >= 0, e_etc), read_other, create_root);
  fflush(stdout);
}

__attribute__((constructor)) static void probe_init(void) { atexit(probe); }
