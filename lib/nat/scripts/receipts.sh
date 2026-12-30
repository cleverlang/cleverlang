#!/bin/sh
# Regenerates the correctness receipts of CLEVER_NAT_READY.md:
#   receipts/kernels_parity.txt   every kernel: clever-nat (arm64 Mach-O and x86-64 ELF in an
#                                 amd64 container) vs clang -O3 vs the Lean reference compiler
#   receipts/encoder_proofs.txt   scripts/prove_enc.sh
set -e
cd "$(dirname "$0")/.."
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
mkdir -p out/rc out/rc/x64 receipts
R=receipts/kernels_parity.txt; : > $R
for k in vec bytes field chacha sha256 control matmul; do
  clang -O3 -ffp-contract=off -o out/rc/c_$k bench/kernels/$k.c
  bin/clever-nat build bench/kernels/$k.clvr -o out/rc/n_$k
  bin/clever-nat build bench/kernels/$k.clvr -o out/rc/x64/$k --target x64
  "$CLEVER" c bench/kernels/$k.clvr --exe -o out/rc/l_$k </dev/null >/dev/null 2>&1
done
docker run --rm --platform linux/amd64 -v "$(pwd -P)/out/rc/x64:/w" alpine:3.20 sh -c \
  'for k in vec bytes field chacha sha256 control matmul; do /w/$k > /w/$k.out; done'
for k in vec bytes field chacha sha256 control matmul; do
  c=$(out/rc/c_$k | tr '\n' ' '); n=$(out/rc/n_$k | tr '\n' ' '); l=$(out/rc/l_$k | tr '\n' ' ')
  x=$(tr '\n' ' ' < out/rc/x64/$k.out)
  st=MISMATCH; [ "$c" = "$n" ] && [ "$c" = "$l" ] && [ "$c" = "$x" ] && st=IDENTICAL
  echo "$st $k: clang-O3 / clever-nat arm64 / clever-nat x86-64 (docker amd64) / Lean clever: $c" >> $R
done
cat $R
sh scripts/prove_enc.sh > receipts/encoder_proofs.txt; cat receipts/encoder_proofs.txt
