#!/usr/bin/env bash
# The host `Io` capabilities (Clever/Prelude/io.clvr over runtime/clever_io.c) in cleverc's
# native executables, checked with the reference's own test programs and scripts
# (cleverlang/tests/io): world.sh (files, arguments, `withUnder`, the network oracle, TCP
# echo blocking and polled), sys.sh (random access, truncate, sync, rename, syncDir, mtime,
# the wall clock, the environment, standard input, exit status, the network oracle, real TCP
# on loopback with listenOn / connectTimeout / peerAddr / setNoDelay / shutdown /
# recvTimeout), udp.sh (UDP oracle and loopback), and the stdin programs and oracles of
# run.sh. Each script's native builds go to cleverc through scripts/clever_cc_shim.sh (its
# interpreter and wasm runs stay the Lean `clever`'s, so every native run is compared with
# them and with the expected files). Then `withMappedFile` (mapfile.clvr, mapscan.clvr) and
# the async/runtime programs, cleverc build vs Lean build.
#   scripts/io_caps.sh                 receipt lines on stdout
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
REF=${CLEVERLANG:-/Users/betterclever/projects/cleverlang}
LEAN=${CLEVER:-$REF/.lake/build/bin/clever}
export CLEVER_REAL="$LEAN"
CL=$(mktemp -d)
CL=$(cd "$CL" && pwd -P)
trap 'rm -rf "$CL"' EXIT
mkdir -p "$CL/tests"
cp -R "$REF/tests/io" "$CL/tests/io"
# the workspace manifest of tests/ (only std: the io programs import nothing else)
mkdir -p "$CL/lib"
cp -R "$REF/lib/std" "$CL/lib/std"
printf '[deps]\nstd = { path = "../lib/std" }\n' > "$CL/tests/clever.toml"
# run.sh without its last lines (it calls the other scripts, and mapfile.sh checks the
# reference's own C)
sed '/^tests\/io\/world.sh$/,$d' "$CL/tests/io/run.sh" > "$CL/tests/io/run_only.sh"
export CLEVER="$here/scripts/clever_cc_shim.sh"
export SHIM_LOG="$CL/shim.log"
: > "$SHIM_LOG"
cd "$CL"
for s in run_only world sys udp; do
  bash tests/io/$s.sh 2>&1 | tail -1
done
echo "native builds by cleverc: $(grep -c '^cleverc' "$SHIM_LOG") ($(sed -n 's/^cleverc: tests\/io\/\([a-z_]*\)\.clvr.*/\1/p' "$SHIM_LOG" | sort -u | tr '\n' ' ')); by Lean clever: $(grep -c '^lean' "$SHIM_LOG") (--caps=host)"

# withMappedFile: cleverc build vs Lean build on one generated tree
O=$CL/out/map
mkdir -p "$O/t/dir"
python3 - "$O/t" <<'PY'
import sys
d = sys.argv[1]
def gen(n, seed):
    out = bytearray(); x = seed
    while len(out) < n:
        x = (x * 6364136223846793005 + 1442695040888963407) % 2**64
        out += (x >> 32).to_bytes(4, "little")
    return bytes(out[:n])
files = {"big.bin": gen(5 * 2**20 + 123, 1), "exact.bin": gen(131072, 2), "mid.bin": gen(100001, 3),
         "small.txt": b"hello mapped\n", "empty.bin": b"", "dir/inner.txt": b"inner"}
for name, data in files.items():
    open(d + "/" + name, "wb").write(data)
PY
for p in mapfile mapscan; do
  "$here/bin/cleverc" exe tests/io/$p.clvr -o "$O/$p.cc"
  "$LEAN" c tests/io/$p.clvr --exe -o "$O/$p.lean" > /dev/null
done
for reps in 3 70000; do
  CLEVER_ROOT=$O/t "$O/mapfile.cc" $reps > "$O/cc.$reps.out"
  CLEVER_ROOT=$O/t "$O/mapfile.lean" $reps > "$O/lean.$reps.out"
  cmp -s "$O/cc.$reps.out" "$O/lean.$reps.out" || { diff "$O/lean.$reps.out" "$O/cc.$reps.out"; echo "FAIL: mapfile $reps"; exit 1; }
done
for f in big.bin exact.bin mid.bin empty.bin small.txt; do
  for m in map read; do
    a=$(CLEVER_ROOT=$O/t "$O/mapscan.cc" $m $f 2 2> /dev/null || true)
    b=$(CLEVER_ROOT=$O/t "$O/mapscan.lean" $m $f 2 2> /dev/null || true)
    [ "$a" = "$b" ] || { echo "FAIL: mapscan $m $f: $a (cleverc) vs $b (Lean)"; exit 1; }
  done
done
echo "io map: mapfile.clvr (3 and 70000 mappings) and mapscan.clvr (map and read of 5 files): cleverc build == Lean build"
