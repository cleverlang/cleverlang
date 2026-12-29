#!/bin/sh
# cleverc as WebAssembly: the C that cleverc (out/stage2/cleverc-core) emits for its own
# sources, compiled freestanding for wasm32 with wasm/include (a few libc functions, a heap of
# size classes over memory.grow, and an in-memory file system for the Fs capability) into
# out/wasm/cleverc.wasm. Run it with node: node wasm/run.mjs ARGS...
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
CORE=${CLEVERC_CORE:-$here/out/stage2/cleverc-core}
W=out/wasm
rm -rf "$W"; mkdir -p "$W"
entry=$(printf '%s' "$here/src/main.clvr" | sed 's|^/||')
(cd / && "$CORE" c "$entry" -o "$(printf '%s' "$here/$W/cleverc.c" | sed 's|^/||')")
clang --target=wasm32 -O2 -nostdlib -ffreestanding -fno-builtin -mbulk-memory -w \
  -I wasm/include -I "$W" -Wl,--no-entry -Wl,-z,stack-size=16777216 -Wl,--initial-memory=33554432 \
  -o "$W/cleverc.wasm" "$W/cleverc.c" "$W/clv_rt.c"
command -v wasm-validate >/dev/null && wasm-validate "$W/cleverc.wasm"
ls -l "$W/cleverc.wasm" | awk '{print $5 " bytes  " $NF}'
