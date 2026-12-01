#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
mkdir -p out/i8mm
.lake/build/bin/clever c bench/i8mm/gemm.clvr -o out/i8mm/gemm.c
${CC:-clang} -std=c11 -O3 -mcpu=native out/i8mm/gemm.c bench/i8mm/driver.c -o out/i8mm/gemm
for n in 256 1024; do out/i8mm/gemm "$n" "${1:-7}"; done
