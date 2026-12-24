#!/bin/sh
# NatIR round trip: for every benchmark kernel, `emit-ir` -> `compile-ir` -> run must print exactly
# what direct compilation (`build`) prints, on arm64 (native) and x86-64 (amd64 container).
#   scripts/roundtrip_ir.sh  -> receipts/natir_roundtrip.txt
set -e
cd "$(dirname "$0")/.."
W=out/rt; mkdir -p $W/x64 receipts
R=receipts/natir_roundtrip.txt; : > $R
K="vec bytes field chacha sha256 control matmul"
for k in $K; do
  bin/clever-nat build bench/kernels/$k.clvr -o $W/direct_$k
  bin/clever-nat emit-ir bench/kernels/$k.clvr -o $W/$k.natir
  bin/clever-nat compile-ir $W/$k.natir -o $W/ir_$k
  bin/clever-nat build bench/kernels/$k.clvr -o $W/x64/direct_$k --target x64
  bin/clever-nat compile-ir $W/$k.natir -o $W/x64/ir_$k --target x64
done
docker run --rm --platform linux/amd64 -v "$(pwd -P)/$W/x64:/w" alpine:3.20 sh -c \
  "for k in $K; do /w/direct_\$k > /w/direct_\$k.out; /w/ir_\$k > /w/ir_\$k.out; done"
for k in $K; do
  d=$($W/direct_$k | tr '\n' ' '); i=$($W/ir_$k | tr '\n' ' ')
  xd=$(tr '\n' ' ' < $W/x64/direct_$k.out); xi=$(tr '\n' ' ' < $W/x64/ir_$k.out)
  st=MISMATCH; [ "$d" = "$i" ] && [ "$d" = "$xd" ] && [ "$d" = "$xi" ] && st=IDENTICAL
  echo "$st $k ($(wc -l < $W/$k.natir | tr -d ' ') NatIR lines): build a64 / compile-ir a64 / build x64 / compile-ir x64: $d" >> $R
done
cat $R
