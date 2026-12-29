#!/usr/bin/env bash
# Unix domain sockets under `--sandbox` and `@sandbox` (macOS; linux.sh has the Linux run).
# unix.clvr echoes through a socket below its Fs root, then probe_unix.c, linked in, tries
# sockets the program was not given. A build that names no socket gets none at all, `Net` or
# not, and `@sandbox(connect = [..])` grants TCP ports only. Run by tests/sandbox/run.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $(uname -s) != Darwin ]]; then echo "tests/sandbox/unix.sh: needs macOS (skipped)"; exit 0; fi
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/sandbox/unix
rm -rf "$OUT"; mkdir -p "$OUT"
# a socket's path is short, and Seatbelt rules are for real paths: not below $OUT
T=$(cd "$(mktemp -d /tmp/clever-unix.XXXXXX)" && pwd -P)
trap 'rm -rf "$T"' EXIT
mkdir "$T/out"
python3 -c 'import socket, sys; socket.socket(socket.AF_UNIX).bind(sys.argv[1])' "$T/out/out.sock"
(echo '@sandbox(connect = [443])'; cat tests/sandbox/unix.clvr) > "$OUT/unix-ports.clvr"
P="--link tests/sandbox/probe_unix.c"
"$CLEVER" c tests/sandbox/unix.clvr --exe --sandbox $P -o "$OUT/unix" & a=$!
"$CLEVER" c tests/sandbox/unix.clvr --exe $P -o "$OUT/open" & b=$!
"$CLEVER" c "$OUT/unix-ports.clvr" --exe $P -o "$OUT/ports" & c=$!
"$CLEVER" c tests/sandbox/net.clvr --exe --sandbox $P -o "$OUT/net" & d=$!
"$CLEVER" c tests/sandbox/fsnet.clvr --exe --sandbox $P -o "$OUT/fsnet" & e=$!
"$CLEVER" c tests/sandbox/unix.clvr --exe --sandbox --llvm --cleverlibc --platform darwin-arm64 -o "$OUT/libc" & f=$!
for p in $a $b $c $d $e $f; do wait $p; done
fail=0
check() {  # check <what> <executable> <want>
  local got code=0
  rm -rf "$T/root" "$T/out/new.sock"; mkdir "$T/root"
  got=$(CLEVER_ROOT="$T/root" PROBE_ROOT="$T/root" PROBE_OUT="$T/out" "$OUT/$2") || code=$?
  if [[ $code == 0 && $got == "$3" ]]; then echo "ok   $1: ${got//$'\n'/ | }"
  else echo "FAIL $1 (exit $code): $got"; echo "     want: $3"; fail=1; fi
}
check "Unix socket, --sandbox" unix $'echoed: ping through a file\nunix connect_outside=EPERM bind_outside=EPERM bind_root=ok pair=ok'
check "the control, no --sandbox" open $'echoed: ping through a file\nunix connect_outside=ok(ECONNREFUSED) bind_outside=ok bind_root=ok pair=ok'
check "@sandbox(connect = [443])" ports $'no listener\nunix connect_outside=EPERM bind_outside=EPERM bind_root=EPERM pair=ok'
check "Net alone" net $'echoed: ping over loopback\nunix connect_outside=EPERM bind_outside=EPERM bind_root=EPERM pair=ok'
check "Fs and Net, no Unix socket" fsnet $'stored 22\nunix connect_outside=EPERM bind_outside=EPERM bind_root=EPERM pair=ok'
check "cleverlibc, --sandbox" libc "echoed: ping through a file"
exit $fail
