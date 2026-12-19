#!/bin/sh
# WMem atomics, checked in the bytes: tests/bridge/atomics.natir and atomics_wmem.natir are compiled
# for Mach-O arm64, ELF arm64 and ELF x86-64; every LSE form the ARM64 isel can pick must appear in
# the disassembly of both ARM64 images (otool for Mach-O, objdump for ELF), the x86-64 image must
# carry the byte / word LOCK forms, and the Mach-O images run here and print their .expect.
#   scripts/test_wmem.sh          (after scripts/build.sh; the live runs need Apple Silicon)
here=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$here" || exit 2
W=out/wmem; mkdir -p $W
bad=0
for b in atomics atomics_wmem; do
  for t in a64 linux-arm64 x64; do
    bin/clever-nat compile-ir tests/bridge/$b.natir -o $W/${b}_$t --target $t || { echo "FAIL $b $t: compile-ir"; bad=$((bad+1)); }
  done
  if $W/${b}_a64 | cmp -s - tests/bridge/$b.expect; then echo "live Mach-O arm64: $b OK"; else echo "FAIL live Mach-O arm64: $b"; bad=$((bad+1)); fi
done
mach=$( (otool -tv $W/atomics_a64; otool -tv $W/atomics_wmem_a64) )
elf=$( (objdump -d $W/atomics_linux-arm64; objdump -d $W/atomics_wmem_linux-arm64) )
for m in ldaddalb ldaddalh ldaddal casalb casalh casal swpalb swpalh swpal ldclralb ldeoralb ldsetalb ldarb ldarh ldar stlrb stlrh stlr; do
  nm=$(printf '%s\n' "$mach" | grep -cw "$m")
  ne=$(printf '%s\n' "$elf" | grep -cw "$m")
  if [ "$nm" -gt 0 ] && [ "$ne" -gt 0 ]; then printf '  %-9s Mach-O %2d  ELF %2d\n' "$m" "$nm" "$ne"; else echo "FAIL $m: Mach-O $nm, ELF $ne"; bad=$((bad+1)); fi
done
x=$(objdump -d $W/atomics_wmem_x64)
for m in xaddb xaddw cmpxchgb cmpxchgw xchgb xchgw; do
  n=$(printf '%s\n' "$x" | grep -cw "$m")
  if [ "$n" -gt 0 ]; then printf '  x86-64 %-9s %2d\n' "$m" "$n"; else echo "FAIL x86-64 $m missing"; bad=$((bad+1)); fi
done
# every xadd / cmpxchg carries LOCK (objdump prints the F0 prefix on the line before)
nl=$(printf '%s\n' "$x" | grep -B1 -E "xadd|cmpxchg" | grep -cw lock)
nr=$(printf '%s\n' "$x" | grep -cE "xadd|cmpxchg")
[ "$nl" = "$nr" ] && echo "  x86-64 LOCK on $nr / $nr xadd / cmpxchg" || { echo "FAIL x86-64 LOCK on $nl / $nr"; bad=$((bad+1)); }
[ $bad = 0 ] && echo "wmem: ok" || { echo "wmem: $bad failures"; exit 1; }
