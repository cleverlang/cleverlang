#!/usr/bin/env bash
# The Linux half of tests/io/netunix.sh, after it, in a container (docker, and the image that
# tests/sandbox/linux.sh makes): real sockets with cleverlibc and with the C runtime, compiled there,
# each with the epoll and the io_uring poller.
set -euo pipefail
cd "$(dirname "$0")/../.."
OUT=$PWD/out/io/netunix
command -v docker > /dev/null || { echo "io netunix: no docker, Linux run skipped"; exit 0; }
docker image inspect clever-sandbox-cc > /dev/null 2>&1 \
  || { echo "io netunix: run tests/sandbox/linux.sh first, it makes the image"; exit 1; }
arch=$(uname -m | sed s/aarch64/arm64/)
for f in "" _async; do tests/linux-c.sh tests/io/netunix$f.clvr "$OUT/linux$f"; done
# seccomp=unconfined: docker's own filter refuses io_uring and pidfd_getfd
docker run --rm --security-opt seccomp=unconfined --cap-add SYS_PTRACE \
  -v "$OUT:/o:ro" -v "$PWD/tests/io:/t:ro" -v "$PWD/runtime:/r:ro" clever-sandbox-cc sh -euc "
  gcc -std=c11 -O2 -w -D_GNU_SOURCE /o/linux.c -o /tmp/c -lpthread
  gcc -std=c11 -O2 -w -D_GNU_SOURCE -I/r /o/linux_async.c /r/clever_rt.c -o /tmp/c_async -lpthread -lm
  gcc /t/keep_probe.c -o /tmp/probe
  for exe in /tmp/c /o/linux-$arch; do for poller in epoll uring; do
    CLEVER_NET_POLLER=\$poller timeout 20 sh /t/netunix-live.sh \$exe /tmp/probe \
      || { echo \"FAIL \$exe \$poller\"; exit 1; }
    echo \"ok   \$(uname -sr) \$exe \$poller\"
  done; done"
