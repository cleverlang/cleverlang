#!/bin/sh
# Link an emitted Darwin LLVM bundle (single STEM.ll or sharded STEM.0.ll ..).
# Usage: link-darwin.sh STEM [-O2|-O3]
set -eu
stem=$1
opt_level=${2:--O2}
bin=${LLVM_BIN:-$(brew --prefix llvm)/bin}
sdk=$(xcrun --show-sdk-path)
version=$(xcrun --show-sdk-version)

if [ -f "$stem.0.ll" ] && { [ ! -f "$stem.ll" ] || [ "$stem.0.ll" -nt "$stem.ll" ]; }; then
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/cleverc-darwin.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  jobs=$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)
  shards=""
  i=0
  while [ -f "$stem.$i.ll" ]; do
    shards="$shards $stem.$i.ll"
    i=$((i + 1))
  done
  printf '%s\n' $shards | xargs -P "$jobs" -I {} sh -c '
    set -eu
    bin=$1; opt_level=$2; tmp=$3; f=$4
    base=$(basename "$f" .ll)
    "$bin/opt" "$opt_level" "$f" -o "$tmp/$base.bc"
    "$bin/llc" "$opt_level" -mtriple=arm64-apple-macos15.0 -filetype=obj -function-sections \
      -data-sections -relocation-model=pic -mattr=-outline-atomics "$tmp/$base.bc" -o "$tmp/$base.o"
  ' _ "$bin" "$opt_level" "$tmp" {}
  objs=""
  for f in $shards; do
    base=$(basename "$f" .ll)
    objs="$objs $tmp/$base.o"
  done
  ld -arch arm64 -platform_version macos 15.0 "$version" \
    -syslibroot "$sdk" -pie -dead_strip $objs -lSystem -o "$stem"
else
  "$bin/opt" "$opt_level" "$stem.ll" -o "$stem.bc"
  "$bin/llc" "$opt_level" -mtriple=arm64-apple-macos15.0 -filetype=obj -function-sections \
    -data-sections -relocation-model=pic -mattr=-outline-atomics "$stem.bc" -o "$stem.o"
  ld -arch arm64 -platform_version macos 15.0 "$version" \
    -syslibroot "$sdk" -pie -dead_strip "$stem.o" -lSystem -o "$stem"
fi
