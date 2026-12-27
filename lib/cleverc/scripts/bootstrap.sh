#!/bin/sh
# Self-hosting bootstrap: Stage 0 (Lean `clever`) builds stage1; stage1 builds stage2;
# stage2 builds stage3. Each cleverc stage emits split-unit C into out/stageN/c (one unit per
# source file, clv_shared.h, clv_main.c, clv_rt.c), compiled in parallel by clang.
# Fixpoint: out/stage2/c and out/stage3/c byte-identical, stage2/stage3 binaries identical.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
RT=${CLEVER_RUNTIME:-$here/out/runtime}
CC=${CC:-clang}
CFLAGS=${CFLAGS:--O2}
CFLAGS="$CFLAGS -ffp-contract=off"
rel() { printf '%s' "$1" | sed 's|^/||'; }
entry=$(rel "$here/src/main.clvr")
stage() { # stage N using core $1
  n=$1; core=$2
  rm -rf "out/stage$n"; mkdir -p "out/stage$n/c" "out/stage$n/o"
  t0=$(date +%s.%N 2>/dev/null || date +%s)
  (cd / && "$core" split "$entry" -o "$(rel "$here/out/stage$n/c")/")
  for u in $(cat "out/stage$n/c/units.txt"); do
    echo "$CC $CFLAGS -std=gnu11 -w -I$RT -Iout/stage$n/c -c out/stage$n/c/$u -o out/stage$n/o/${u%.c}.o"
  done | tr '\n' '\0' | xargs -0 -n1 -P "$(nproc 2>/dev/null || sysctl -n hw.ncpu)" sh -c
  $CC out/stage$n/o/*.o -o "out/stage$n/cleverc-core" -lpthread -lm
  rm -f "out/stage$n/c/units.txt.bak"
}
echo "== stage 0: Lean clever -> out/stage1/cleverc-core"
./build0.sh
echo "== stage 1: stage1 compiles cleverc -> out/stage2"
stage 2 "$here/out/stage1/cleverc-core"
echo "== stage 2: stage2 compiles cleverc -> out/stage3"
stage 3 "$here/out/stage2/cleverc-core"
echo "== fixpoint"
if diff -ru out/stage2/c out/stage3/c > /dev/null; then echo "C: out/stage2/c == out/stage3/c (byte-identical)"; else echo "C DIFFERS"; diff -ru out/stage2/c out/stage3/c | head -20; exit 1; fi
shasum -a 256 out/stage2/c/* | sed "s|out/stage2/c/||" > out/stage2/c.sha256
shasum -a 256 out/stage3/c/* | sed "s|out/stage3/c/||" > out/stage3/c.sha256
cmp out/stage2/c.sha256 out/stage3/c.sha256
echo "C hashes identical"
cmp out/stage2/cleverc-core out/stage3/cleverc-core
shasum -a 256 out/stage1/cleverc-core out/stage2/cleverc-core out/stage3/cleverc-core
cat out/stage2/c/* | shasum -a 256 | sed "s/-/(all stage2 C)/"
cat out/stage3/c/* | shasum -a 256 | sed "s/-/(all stage3 C)/"
