#!/bin/sh
# In-memory entry check: tests/api/api_smoke.clvr links lib/nat as a package and calls
# natCompileIrBytes in its own process. For every tests/bridge/*.natir and every target its image
# must be byte-identical to `clever-nat compile-ir`; the atomics image is then run as Mach-O arm64
# (natively) and as ELF64 x86-64 / arm64 (containers) and must print tests/bridge/atomics.expect.
#   CLEVER=... scripts/test_api.sh [--no-build]
here=$(cd "$(dirname "$0")/.." && pwd -P)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
cd "$here" || exit 2
W=out/api; mkdir -p $W
if [ "$1" != "--no-build" ]; then
  "$CLEVER" c tests/api/api_smoke.clvr --exe -o out/api_smoke </dev/null || exit 1
fi
n=0; bad=0
for f in tests/bridge/*.natir; do
  b=$(basename "$f" .natir)
  for t in 0 1 2; do
    case $t in 0) tn=a64;; 1) tn=x64;; 2) tn=linux-arm64;; esac
    out/api_smoke "$f" "$W/mem_${b}_$t" $t || { echo "FAIL $b $tn: natCompileIrBytes"; bad=$((bad+1)); continue; }
    bin/clever-nat compile-ir --no-rt-cache "$f" -o "$W/cli_${b}_$t" --target $tn || { echo "FAIL $b $tn: compile-ir"; bad=$((bad+1)); continue; }
    if cmp -s "$W/mem_${b}_$t" "$W/cli_${b}_$t"; then n=$((n+1)); else echo "FAIL $b $tn: bytes differ"; bad=$((bad+1)); fi
    out/api_smoke "$f" "$W/link_${b}_$t" $t cached || { echo "FAIL $b $tn: cached API"; bad=$((bad+1)); continue; }
    bin/clever-nat compile-ir "$f" --rt-cache "$W" -o "$W/auto_${b}_$t" --target $tn || { echo "FAIL $b $tn: auto"; bad=$((bad+1)); continue; }
    if cmp -s "$W/link_${b}_$t" "$W/auto_${b}_$t"; then n=$((n+1)); else echo "FAIL $b $tn: cached bytes differ"; bad=$((bad+1)); fi
  done
done
echo "cached and uncached APIs: $n images byte-identical to clever-nat compile-ir, $bad failures"
chmod +x $W/mem_atomics_0 $W/mem_atomics_1 $W/mem_atomics_2
$W/mem_atomics_0 | cmp -s - tests/bridge/atomics.expect && echo "live Mach-O arm64 (in-memory): atomics OK" || { echo "FAIL live Mach-O arm64"; bad=$((bad+1)); }
x=$(docker run --rm --platform linux/amd64 -v "$here/$W:/w" alpine:3.20 /w/mem_atomics_1)
[ "$x" = "$(cat tests/bridge/atomics.expect)" ] && echo "live ELF64 x86-64 (in-memory): atomics OK" || { echo "FAIL live ELF64 x86-64"; bad=$((bad+1)); }
x=$(docker run --rm --platform linux/arm64 -v "$here/$W:/w" alpine:3.20 /w/mem_atomics_2)
[ "$x" = "$(cat tests/bridge/atomics.expect)" ] && echo "live ELF64 arm64 (in-memory): atomics OK" || { echo "FAIL live ELF64 arm64"; bad=$((bad+1)); }
[ $bad -eq 0 ]
