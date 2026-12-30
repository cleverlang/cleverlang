#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
mkdir -p out/sme2
for flag in -march=armv8.6-a+sme2 -mcpu=apple-m5 -mcpu=native; do
  echo "$flag"
  ${CC:-clang} -std=c11 -O3 "$flag" bench/sme2/probe.c -o out/sme2/probe
  out/sme2/probe
 done
xcrun llvm-objdump -d --triple=aarch64-unknown-linux-gnu --mattr=+sme2 out/sme2/probe > out/sme2/probe.disasm
