#!/bin/sh
# Vector backends cross-check: the same hand-built NatIR vector program (src/vectest.clvr) built for
# AArch64 (NEON, run natively) and x86-64 (SSE2/SSE4.1/FMA3, run in an amd64 container) must print
# identical results.
here=$(cd "$(dirname "$0")/.." && pwd -P)
o=$here/out
"$here/bin/clever-nat" build "$here/tests/e2e/vectest.clvr" -o "$o/vectest_a" --vectest || exit 1
"$here/bin/clever-nat" build "$here/tests/e2e/vectest.clvr" -o "$o/vectest_x" --vectest --target x64 || exit 1
"$o/vectest_a" > "$o/vectest_a.txt"
docker run --rm --platform linux/amd64 -v "$o:$o" alpine:3.20 "$o/vectest_x" > "$o/vectest_x.txt"
if cmp -s "$o/vectest_a.txt" "$o/vectest_x.txt"; then
  echo "vector backends: AArch64 NEON == x86-64 SSE on $(wc -l < "$o/vectest_a.txt" | tr -d ' ') checksums"
else
  echo "vector backends: MISMATCH"; paste "$o/vectest_a.txt" "$o/vectest_x.txt"; exit 1
fi
