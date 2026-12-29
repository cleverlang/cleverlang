#!/bin/sh
# Fast end-to-end native build using parallel LLVM Codegen Units (--cgu N).
# Usage:
#   tests/mirror/build-fast.sh [OPTIONS] INPUT.clvr -o OUT
# Options:
#   --compiler BIN        cleverc-mirror executable (default: out/cleverc-cgu)
#   --toolchain DIR       toolchain root (default: .)
#   --platform TARGET     darwin-arm64|linux-arm64|linux-x86_64 (default: darwin-arm64)
#   --cgu N               number of LLVM codegen units (default: min(nproc, 16))
#   -O0|-O1|-O2|-O3       LLVM opt/llc optimization level (default: -O2)
#   --no-opt              pass --no-opt to compiler
#   --standalone-opt      pass --standalone-opt to compiler (default)
#   --keep-ll             keep emitted .ll shard files after linking
set -eu

compiler=${CLEVERC:-out/cleverc-cgu}
toolchain=.
platform=darwin-arm64
opt_level=-O2
opt_mode=--standalone-opt
keep_ll=0
input=""
out=""

ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)
cgu=$ncpu
if [ "$cgu" -gt 16 ]; then cgu=16; fi

while [ $# -gt 0 ]; do
  case "$1" in
    --compiler) compiler=$2; shift 2;;
    --toolchain) toolchain=$2; shift 2;;
    --platform) platform=$2; shift 2;;
    --cgu) cgu=$2; shift 2;;
    -O0|-O1|-O2|-O3|-Os|-Oz) opt_level=$1; shift;;
    --no-opt|--standalone-opt) opt_mode=$1; shift;;
    --keep-ll) keep_ll=1; shift;;
    -o) out=$2; shift 2;;
    -*) echo "build-fast: unknown option $1" >&2; exit 2;;
    *) input=$1; shift;;
  esac
done

if [ -z "$input" ] || [ -z "$out" ]; then
  echo "usage: tests/mirror/build-fast.sh [OPTIONS] INPUT.clvr -o OUT" >&2
  exit 2
fi

rm -f "$out.ll" "$out".[0-9]*.ll "$out.flow"

now_ms() {
  python3 -c 'import time; print(int(time.time()*1000))'
}

t0=$(now_ms)
"$compiler" bundle "$input" -o "$out" --toolchain "$toolchain" --platform "$platform" "$opt_mode" --cgu "$cgu"
t1=$(now_ms)

sh scripts/link-llvm.sh "$opt_level" --cgu "$cgu" "$out" "$out"
t2=$(now_ms)

if [ "$keep_ll" -eq 0 ]; then
  rm -f "$out.ll" "$out".[0-9]*.ll "$out.flow"
fi

emit_ms=$((t1 - t0))
llvm_ms=$((t2 - t1))
total_ms=$((t2 - t0))
printf 'build-fast: cgu=%s %s | emit=%d.%03ds llvm+ld=%d.%03ds total=%d.%03ds\n' \
  "$cgu" "$opt_level" \
  $((emit_ms / 1000)) $((emit_ms % 1000)) \
  $((llvm_ms / 1000)) $((llvm_ms % 1000)) \
  $((total_ms / 1000)) $((total_ms % 1000))
