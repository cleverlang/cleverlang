#!/bin/sh
# x86-64 encoder check: the emitter's bytes for every instruction form in src/x64_selftest.clvr,
# disassembled by objdump (a TEST-ONLY oracle, never part of the build), must read exactly as
# tests/x64_selftest.expect.
here=$(cd "$(dirname "$0")/.." && pwd -P)
out=$here/out/x64_selftest.elf
"$here/bin/clever-nat" x64-selftest -o "$out" || exit 1
objdump -d --no-show-raw-insn --x86-asm-syntax=intel "$out" | grep -E '^ +[0-9a-f]+:' | sed -E 's/^ +[0-9a-f]+:[[:space:]]+//; s/ #.*//; s/[[:space:]]+$//; s/[[:space:]]+/ /g' > "$here/out/x64_selftest.got"
if diff "$here/tests/x64_selftest.expect" "$here/out/x64_selftest.got" > "$here/out/x64_selftest.diff"; then
  echo "x86-64 encoder: $(wc -l < "$here/tests/x64_selftest.expect" | tr -d ' ') instructions match the objdump oracle"
else
  echo "x86-64 encoder: MISMATCH"; cat "$here/out/x64_selftest.diff"; exit 1
fi
