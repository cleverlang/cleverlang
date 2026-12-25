#!/usr/bin/env bash
# Net.connectUnix, Net.listenUnix and Net.setKeepAlive (tests/io/netunix.clvr): the network
# oracle on every host, then real sockets with each native runtime (direct LLVM, the C runtime,
# cleverlibc through C), where keep_probe.c reads the keepalive times back from the kernel. The
# netunix_async.clvr does the same in tasks. The Linux executables are only built here; NETUNIX_LINUX=1 also runs them (netunix-linux.sh).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/io/netunix
rm -rf "$OUT"
mkdir -p "$OUT"
P=tests/io/netunix.clvr
fail() { echo "io netunix: $*"; exit 1; }
build() {  # build <name> <options>: <name> and <name>_async, without a fall back to the C route
  local name=$1 f; shift
  for f in "" _async; do
    "$CLEVER" c tests/io/netunix$f.clvr --exe "$@" -o "$OUT/$name$f" > "$OUT/$name$f.log" 2>&1 \
      && ! grep -q "is built through C" "$OUT/$name$f.log" || { cat "$OUT/$name$f.log"; fail "build of $name$f"; }
  done
}
live="c"
pids=()
build c --via-c & pids+=($!)
build linux-arm64 --llvm --cleverlibc --platform linux-arm64 & pids+=($!)
build linux-x86_64 --llvm --cleverlibc --platform linux-x86_64 & pids+=($!)
"$CLEVER" wasm $P -o "$OUT/netunix.wasm" & pids+=($!)
if [ "$(uname -sm)" = "Darwin arm64" ]; then
  live="c llvm cleverlibc-c"
  build llvm --llvm --cleverlibc --platform darwin-arm64 & pids+=($!)
  build cleverlibc-c --via-c --cleverlibc --platform darwin-arm64 & pids+=($!)
fi
for p in "${pids[@]}"; do wait $p; done

printf 'hello oracle\nsecond peer\n' > "$OUT/peers"
F=18446744073709551615
printf '%s\n' "absolute 0" "parent 0" "empty 0" "listener 1" "port 0" "connection 2" "accepted 3" \
  "hello oracle" "sent 11" "keepalive 0" "off 0" "most 0" "idle over $F" "interval 0 $F" \
  "interval over $F" "count 0 $F" "count over $F" "of a listener $F" "of a closed one $F" \
  "no peer left 0" "read-only listener 0" > "$OUT/want.out"
echo "net 3: over a file" > "$OUT/want.err"
for h in interp native wasm; do
  case $h in
    interp) "$CLEVER" run $P main --net "$OUT/peers" -- oracle ;;
    native) CLEVER_NET=$OUT/peers "$OUT/c" oracle ;;
    wasm) CLEVER_NET=$OUT/peers "$NODE" tests/io/main.mjs "$OUT/netunix.wasm" oracle ;;
  esac < /dev/null > "$OUT/$h.out" 2> "$OUT/$h.err"
  diff "$OUT/want.out" "$OUT/$h.out" && diff "$OUT/want.err" "$OUT/$h.err" || fail "oracle ($h) differs"
done

if [ "$(uname -s)" = Darwin ]; then cc -dynamiclib tests/io/keep_probe.c -o "$OUT/probe"
else
  cc tests/io/keep_probe.c -o "$OUT/probe"
  live="$live linux-$(uname -m | sed s/aarch64/arm64/)"
fi
for exe in $live; do
  sh tests/io/netunix-live.sh "$OUT/$exe" "$OUT/probe" || fail "real sockets ($exe)"
done
echo "io netunix: the oracle on 3 hosts; real Unix sockets and keepalive with: $live"
if [ "${NETUNIX_LINUX:-0}" = 1 ]; then bash tests/io/netunix-linux.sh; fi
