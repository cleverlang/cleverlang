#!/bin/sh
# Link an executable LLVM module (or sharded STEM.0.ll .. STEM.<N-1>.ll)
# using the target specified in the IR.
set -eu
opt_level=-O2
cgu=""
while [ $# -gt 2 ]; do
  case "$1" in
    -O0|-O1|-O2|-O3|-Os|-Oz) opt_level=$1; shift;;
    --cgu) cgu=$2; shift 2;;
    *) echo "cleverc: unknown option $1" >&2; exit 2;;
  esac
done
ll=$1
out=$2
PATH="${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}:$PATH:/opt/homebrew/opt/lld/bin"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cleverc-link.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

shards=""
if [ -n "$cgu" ] && [ "$cgu" -gt 1 ]; then
  i=0
  while [ "$i" -lt "$cgu" ]; do
    shards="$shards $ll.$i.ll"
    i=$((i + 1))
  done
  first="$ll.0.ll"
elif [ ! -f "$ll" ] && [ -f "$ll.0.ll" ]; then
  first="$ll.0.ll"
  i=0
  while [ -f "$ll.$i.ll" ]; do
    shards="$shards $ll.$i.ll"
    i=$((i + 1))
  done
else
  first="$ll"
fi

triple=$(sed -n '1,2s/^target triple = "\([^"]*\)"$/\1/p' "$first")
case "$triple" in
  arm64-apple-macos15.0|aarch64-unknown-linux-gnu) arch=-mattr=-outline-atomics;;
  x86_64-unknown-linux-gnu) arch=;;
  *) echo "cleverc: unsupported LLVM target" >&2; exit 2;;
esac

if [ -n "$shards" ]; then
  jobs=$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)
  printf '%s\n' $shards | xargs -P "$jobs" -I {} sh -c '
    set -eu
    opt_level=$1; triple=$2; arch=$3; tmp=$4; f=$5
    base=$(basename "$f" .ll)
    opt "$opt_level" "$f" -o "$tmp/$base.bc"
    llc "$opt_level" -mtriple="$triple" -filetype=obj -function-sections -data-sections \
      -relocation-model=pic $arch "$tmp/$base.bc" -o "$tmp/$base.o"
  ' _ "$opt_level" "$triple" "$arch" "$tmp" {}
  objs=""
  for f in $shards; do
    base=$(basename "$f" .ll)
    objs="$objs $tmp/$base.o"
  done
else
  opt "$opt_level" "$ll" -o "$tmp/module.bc"
  llc "$opt_level" -mtriple="$triple" -filetype=obj -function-sections -data-sections \
    -relocation-model=pic $arch "$tmp/module.bc" -o "$tmp/module.o"
  objs="$tmp/module.o"
fi

case "$triple" in
  arm64-apple-macos15.0)
    sdk=${SDKROOT:-$(xcrun --sdk macosx --show-sdk-path)}
    version=$(xcrun --sdk macosx --show-sdk-version)
    /usr/bin/ld -arch arm64 -platform_version macos 15.0 "$version" -syslibroot "$sdk" \
      -pie -dead_strip $objs -lSystem -o "$out";;
  *) ld.lld --gc-sections -static -pie --no-dynamic-linker -z noexecstack -z relro \
       -z now -e _start $objs -o "$out";;
esac
