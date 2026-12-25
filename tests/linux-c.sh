#!/usr/bin/env bash
# tests/linux-c.sh FILE.clvr OUT [OPTIONS]: the C that `clever c --exe` writes for Linux on this
# machine's CPU, as OUT.c, to be compiled in a container. C made for macOS does not do there: the
# embedded runtime is specialized for its system. `--platform linux-*` wants a target pack to
# link with, which nothing here needs, so it gets an empty one and the link itself fails.
set -euo pipefail
cd "$(dirname "$0")/.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
src=$1 out=$2; shift 2
arch=$(uname -m | sed s/aarch64/arm64/)
pack=$(mktemp -d)
trap 'rm -rf "$pack"' EXIT
mkdir -p "$pack/linux-$arch/lib" "$pack/clang/include"
touch "$pack/clang/include/stddef.h"
for f in libc.a libclang_rt.builtins.a rcrt1.o crti.o crtn.o; do touch "$pack/linux-$arch/lib/$f"; done
llvm=$(sed -n 's/^LLVM_COMMIT=//p' tools/cross/build-linux-targets.sh)
printf 'triple = "%s-linux-musl"\nllvm = "%s"\n' "${arch/arm64/aarch64}" "$llvm" > "$pack/linux-$arch/target.toml"
rm -f "$out.c"
log=$(CLEVER_TARGETS=$pack "$CLEVER" c "$src" --exe --via-c --keep-c --platform "linux-$arch" "$@" -o "$out" 2>&1) || true
[ -s "$out.c" ] || { echo "$log" >&2; exit 1; }
