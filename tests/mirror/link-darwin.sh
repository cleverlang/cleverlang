#!/bin/sh
# Link an emitted Darwin LLVM bundle. The argument is its stem.
set -eu
bin=${LLVM_BIN:-$(brew --prefix llvm)/bin}
"$bin/opt" -O2 "$1.ll" -o "$1.bc"
"$bin/llc" -O2 -mtriple=arm64-apple-macos15.0 -filetype=obj -function-sections \
  -data-sections -relocation-model=pic -mattr=-outline-atomics "$1.bc" -o "$1.o"
ld -arch arm64 -platform_version macos 15.0 "$(xcrun --show-sdk-version)" \
  -syslibroot "$(xcrun --show-sdk-path)" -pie -dead_strip "$1.o" -lSystem -o "$1"
