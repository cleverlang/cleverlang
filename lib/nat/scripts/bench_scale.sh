#!/bin/sh
# Scale benchmarks (bench/scale): natWeaveVerifyAll before / after on an N-function module, then the
# CPC2 self-test and receipts for N functions and for 5000 (about 500 KB of ARM64 .text).
#   CLEVER=... scripts/bench_scale.sh [N] [auto|linear|graph]      (N defaults to 16000)
set -e
here=$(cd "$(dirname "$0")/.." && pwd -P)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$here/out"
cd "$here/bench/scale" && "$CLEVER" c main.clvr --exe -o "$here/out/nat-scale" </dev/null
n=${1:-16000}
ra=${2:-auto}
"$here/out/nat-scale" weave "$n" "$ra"
"$here/out/nat-scale" cpc2 "$n" "$ra"
"$here/out/nat-scale" cpc2 5000 "$ra" > "$here/out/cpc2-5000.log"
sed -n '/^cpc2 receipts/,$p' "$here/out/cpc2-5000.log"
