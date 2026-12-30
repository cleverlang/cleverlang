#!/bin/bash
set -euo pipefail
export PATH="$PATH:/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin"
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
native=$(uname -s | tr A-Z a-z)-$(uname -m)
platform=${1:-$native}
dir=$PWD/out/llvm/weave/$platform
mkdir -p "$dir"
"$c" c tests/llvm/weave.clvr --exe --llvm --cleverlibc --release --keep-ll --platform "$platform" -o "$dir/test"
sed -n '/^define .*@clv_f_sumInto(/,/^}/p' "$dir/test.ll" >"$dir/sum.ll"
sed -n '/^define .*@app\.f.*) cold noinline/,/^}/p' "$dir/test.ll" >"$dir/shared.ll"
# Hidden result, two possibly empty slices, and a fixed-size Buf cell.
grep -Eq '@clv_f_sumInto\(ptr noalias [^,]*, ptr noalias align 1 readonly %a[0-9]+, i64 [^,]*, ptr noalias align 1 (writeonly )?%a[0-9]+, i64 [^,]*, ptr noalias align 1 readonly nonnull dereferenceable\(8\)' "$dir/sum.ll"
for fact in 'load i64, .* !alias.scope .* !noalias' 'store i64 .* !alias.scope .* !noalias' \
    'load i64, .* !range !{i64 0, i64 1099511627776}' 'getelementptr inbounds' \
    'icmp ule i64 .* 2305843009213693951' 'call void @llvm.assume'; do
  grep -q "$fact" "$dir/sum.ll"
done
grep -q '^define .*i64 .*ptr .*ptr ' "$dir/shared.ll"
if grep -E 'noalias|readonly|alias.scope|invariant.load' "$dir/shared.ll" || grep -F '!invariant.load' "$dir/sum.ll"; then exit 1; fi
if [ "$platform" = "$native" ]; then
  "$dir/test" >"$dir/output"
else
  arch=${platform#linux-}
  docker run --rm --platform "linux/${arch/x86_64/amd64}" -v "$dir:/t:ro" alpine:3.20 /t/test >"$dir/output"
fi
printf '42\n770\n2048\n4\n2\n' | cmp - "$dir/output"
echo "PASS $platform Weave borrows, extents and load bounds"
