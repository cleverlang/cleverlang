#!/usr/bin/env bash
# Net's multi-core server members (SPEC-v3 §4.4, 2026-11-24): listenOnReuse, send2, sendFile.
#   * tests/io/sysserve.clv `oracle` under sys/serve.net on the interpreter (twice), native
#     and wasm: sys/serve.out and sys/serve.err on every host (the transcript of send2 and
#     sendFile, the refusals: no file, a file opened to write, a listener, after shutdown,
#     closed). The expected files were checked by hand against the program's page.
#   * `loopback` natively over TCP on 127.0.0.1, with sendfile and again with
#     CLEVER_NET_NO_SENDFILE=1 (the pread + send path): two SO_REUSEPORT listeners on one
#     port both accept 64 connections between them (the split is printed, not checked),
#     a port held without SO_REUSEPORT is refused either way round; exact bytes of send2 and
#     of file slices (also past the end and of length 0); kind confusion refused; 4 MiB of
#     file and 3 MiB of body on a non-blocking connection with a slower reader (netAgain,
#     resumption); a file outside an `under` view cannot be sent.
# Every process runs under a time limit, so a hang cannot hold the host.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/io/serve
rm -rf "$OUT"
mkdir -p "$OUT"
S=tests/io/sys
fail() { echo "io serve: $*"; exit 1; }
limit() { perl -e '$t = shift; $SIG{ALRM} = sub { kill 9, $pid; exit 124 }; $pid = fork; if (!$pid) { exec @ARGV } alarm $t; waitpid $pid, 0; exit($? >> 8)' "$@"; }

"$CLEVER" c tests/io/sysserve.clv --exe -o "$OUT/sysserve"
"$CLEVER" wasm tests/io/sysserve.clv -o "$OUT/sysserve.wasm"

n=0
for h in interp interp2 native wasm; do
  d=$OUT/oracle.$h
  mkdir -p "$d/root"
  set +e
  case $h in
    interp|interp2)
      limit 60 "$CLEVER" run tests/io/sysserve.clv main --root "$d/root" --net $S/serve.net -- oracle \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    native)
      CLEVER_ROOT="$d/root" CLEVER_NET=$PWD/$S/serve.net limit 60 "$OUT/sysserve" oracle \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    wasm)
      CLEVER_ROOT="$d/root" CLEVER_NET=$PWD/$S/serve.net limit 60 "$NODE" tests/io/main.mjs "$OUT/sysserve.wasm" oracle \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
  esac
  st=$?
  set -e
  [ $st = 0 ] || { cat "$d/stderr"; fail "oracle ($h): exit status $st"; }
  cmp -s $S/serve.out "$d/stdout" && cmp -s $S/serve.err "$d/stderr" \
    || { diff $S/serve.out "$d/stdout"; diff $S/serve.err "$d/stderr"; fail "oracle ($h) differs"; }
  n=$((n + 1))
done

splits=""
for path in sendfile copy; do
  d=$OUT/loopback.$path
  mkdir -p "$d/root"
  nosf=0
  [ $path = copy ] && nosf=1
  set +e
  CLEVER_ROOT="$d/root" CLEVER_NET_NO_SENDFILE=$nosf limit 120 "$OUT/sysserve" loopback \
    < /dev/null > "$d/stdout" 2> "$d/stderr"
  st=$?
  set -e
  [ $st = 0 ] && [ ! -s "$d/stderr" ] || { cat "$d/stdout" "$d/stderr"; fail "loopback ($path): exit status $st"; }
  [ "$(grep -v '^split ' "$d/stdout")" = "$(printf 'reuse ok\nexact ok\nlarge ok\nunder ok')" ] \
    || { cat "$d/stdout"; fail "loopback ($path): output differs"; }
  splits="$splits $(grep '^split ' "$d/stdout" | awk '{print $2}' | paste -sd/ -)"
done
echo "io serve: $n oracle runs agree (interp twice, native, wasm); loopback with sendfile and with pread + send ok; SO_REUSEPORT accepts split over 2 listeners:$splits"
