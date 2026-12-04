#!/usr/bin/env bash
# `--sandbox` on Linux (Landlock + no_new_privs + seccomp-bpf, Clever/Backend/Sandbox.lean),
# run on a real Linux kernel in a container: the C that `clever c --exe --sandbox` writes for
# tests/sandbox/{pure,fs,net,fsnet}.clvr is compiled there by gcc (musl) with probe.c and run.
# Also ports.clvr (`@sandbox(connect = [47123], listen = [47123])`, no --sandbox flag): TCP
# only on 47123 (Landlock ABI >= 4; an older kernel refuses to run it, exit 70).
# Expected (EPERM from the kernel; unlike Seatbelt, seccomp makes socket() itself fail):
#
#               open /etc/passwd  create in root  socket  bind   connect  fork   exec
#   pure        EACCES*           EACCES*         EPERM   -      EPERM    EPERM  EPERM
#   fs          EACCES*           ok              EPERM   -      EPERM    EPERM  EPERM
#   net         EACCES*           EACCES*         ok      ok     ok       EPERM  EPERM
#   fsnet       EACCES*           ok              ok      ok     ok       EPERM  EPERM
#
#   * Landlock denies a path access with EACCES (Seatbelt says EPERM).
#
# Needs docker (an arm64 or x86-64 Linux); builds the image `clever-sandbox-cc` (alpine 3.20
# with gcc, musl-dev) once, which downloads the packages. Not part of tests/run.sh (it needs
# a container runtime and, the first time, the network): SANDBOX_LINUX=1 tests/sandbox/run.sh
# runs it after the macOS checks.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/sandbox-linux
rm -rf "$OUT"; mkdir -p "$OUT"
command -v docker > /dev/null || { echo "tests/sandbox/linux.sh: no docker (skipped)"; exit 0; }
IMG=clever-sandbox-cc
if ! docker image inspect "$IMG" > /dev/null 2>&1; then
  docker rm -f clever-sandbox-cc-build > /dev/null 2>&1 || true
  docker run --name clever-sandbox-cc-build alpine:3.20 sh -c 'apk add --no-cache gcc musl-dev > /dev/null'
  docker commit clever-sandbox-cc-build "$IMG" > /dev/null
  docker rm clever-sandbox-cc-build > /dev/null
fi
for p in pure fs net fsnet; do
  "$CLEVER" c tests/sandbox/$p.clvr --exe --sandbox -o "$OUT/$p" 2> /dev/null || true  # writes $p.c (the macOS link may differ)
  test -s "$OUT/$p.c"
  "$CLEVER" c tests/sandbox/$p.clvr --exe -o "$OUT/$p-open" 2> /dev/null || true
done
"$CLEVER" c tests/sandbox/ports.clvr --exe -o "$OUT/ports" 2> /dev/null || true   # @sandbox: no flag
test -s "$OUT/ports.c"
cp tests/sandbox/probe.c "$OUT/"
cat > "$OUT/in.sh" <<'IN'
set -e
cd /w
uname -sr
for p in pure fs net fsnet; do
  gcc -std=c11 -O2 -w -D_GNU_SOURCE $p.c probe.c -o $p -lpthread
  gcc -std=c11 -O2 -w -D_GNU_SOURCE $p-open.c probe.c -o $p-open -lpthread
  mkdir -p root-$p root-$p-open
  echo "== $p"; CLEVER_ROOT=root-$p ./$p || echo " [exit $?]"; echo
  echo "== $p-open"; CLEVER_ROOT=root-$p-open ./$p-open || echo " [exit $?]"; echo
done
gcc -std=c11 -O2 -w -D_GNU_SOURCE ports.c probe.c -o ports -lpthread
echo "== ports"; ./ports || echo " [exit $?]"; echo
echo "== fail-closed"; CLEVER_ROOT=/no/such/dir ./fs || echo " [exit $?]"
IN
docker run --rm -v "$PWD/$OUT:/w" "$IMG" sh /w/in.sh > "$OUT/log.txt" 2>&1 || true
cat "$OUT/log.txt" > /dev/stderr
fail=0
check() {  # check <name> <work> <probe line>
  local block; block=$(awk -v n="== $1" '$0 == n {f=1; next} /^== / {f=0} f' "$OUT/log.txt")
  if [[ $block == *"$2"* && $block == *"$3"* ]]; then echo "ok   linux $1: ${3#probe }"
  else echo "FAIL linux $1: $block"; echo "     want: $2 ... $3"; fail=1; fi
}
check pure "fib(90) = 2880067194370816120" "probe open_outside=EACCES create_root=EACCES socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM"
check fs "read back: sandboxed hello" "probe open_outside=EACCES create_root=ok socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM"
check net "echoed: ping over loopback" "probe open_outside=EACCES create_root=EACCES socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
check fsnet "stored 22" "probe open_outside=EACCES create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
# @sandbox(connect = [47123], listen = [47123]): Landlock's TCP port rules (ABI >= 4)
check ports "echoed: allowed port" "probe open_outside=EACCES create_root=EACCES socket=ok bind=EACCES connect=EACCES fork=EPERM exec=EPERM"
for p in pure fs net fsnet; do
  check $p-open "" "probe open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok"
  # exec succeeded in the control: the process became `true`, so no exec= field follows
  awk -v n="== $p-open" '$0 == n {f=1; next} /^== / {f=0} f' "$OUT/log.txt" | grep -q "exec=" \
    && { echo "FAIL linux $p-open: exec failed without the sandbox"; fail=1; } || true
done
grep -q "cannot open a path to allow: /no/such/dir" "$OUT/log.txt" && grep -q "\[exit 70\]" "$OUT/log.txt" \
  && echo "ok   linux fail-closed: exit 70 before main" || { echo "FAIL linux fail-closed"; fail=1; }
echo "kernel: $(head -1 "$OUT/log.txt")"
[[ $fail == 0 ]] && echo "tests/sandbox/linux.sh: all checks passed"
exit $fail
