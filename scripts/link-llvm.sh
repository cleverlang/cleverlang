#!/bin/sh
# Link an executable LLVM module using the target specified in the IR.
set -eu
ll=$1
out=$2
PATH="${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}:$PATH:/opt/homebrew/opt/lld/bin"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cleverc-link.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
triple=$(sed -n '1s/^target triple = "\([^"]*\)"$/\1/p' "$ll")
case "$triple" in
  arm64-apple-macos15.0|aarch64-unknown-linux-gnu) arch=-mattr=-outline-atomics;;
  x86_64-unknown-linux-gnu) arch=;;
  *) echo "cleverc: unsupported LLVM target" >&2; exit 2;;
esac
opt -O2 "$ll" -o "$tmp/module.bc"
llc -O2 -mtriple="$triple" -filetype=obj -function-sections -data-sections \
  -relocation-model=pic $arch "$tmp/module.bc" -o "$tmp/module.o"
case "$triple" in
  arm64-apple-macos15.0)
    sdk=${SDKROOT:-$(xcrun --sdk macosx --show-sdk-path)}
    version=$(xcrun --sdk macosx --show-sdk-version)
    /usr/bin/ld -arch arm64 -platform_version macos 15.0 "$version" -syslibroot "$sdk" \
      -pie -dead_strip "$tmp/module.o" -lSystem -o "$out";;
  *) ld.lld --gc-sections -static -pie --no-dynamic-linker -z noexecstack -z relro \
       -z now -e _start "$tmp/module.o" -o "$out";;
esac
