#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
mkdir -p out/sme2
.lake/build/bin/clever c bench/i8mm/gemm.clvr -o out/sme2/baselines.c
.lake/build/bin/clever c bench/sme2/gemm.clvr --require-noabort -o out/sme2/gemm.c
${CC:-clang} -std=c11 -O3 -mcpu=native out/sme2/baselines.c out/sme2/gemm.c bench/sme2/driver.c -o out/sme2/gemm
for n in 256 1024; do out/sme2/gemm "$n" "${1:-15}"; done
