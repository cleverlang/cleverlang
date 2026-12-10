#!/usr/bin/env bash
# SPEC-v3 §2.6: scoped arenas on the compiled targets.
#
# 1. tests/cases/heap_arena.clvr through `clever c`, built with driver.c at -O2 and with
#    ASan + UBSan (-fno-sanitize-recover=all): every call must give its value and leave
#    `clv_heap_used == 0` with no arena open.
# 2. tests/cases/mem_limit_arena.clvr with `--trap=return` (64 KiB heap): out of memory
#    inside nested arenas skips their exits; `clv_reset` must release every arena so the
#    out-of-memory points never move. C (reset.c, plain and ASan + UBSan), wasm (reset.mjs)
#    and wasm `--heap=host`, where the host checks that every block came back. Every run
#    must print reset.expect.
# 3. exe.clvr as an executable, one C unit and --split-units (--dev, --release, --asan):
#    the same output.
set -euo pipefail
cd "$(dirname "$0")/../../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
NODE=${NODE:-node}
OUT=out/heap-arena
mkdir -p "$OUT"
dir=tests/heap/arena
SAN=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all)

"$CLEVER" c tests/cases/heap_arena.clvr -o "$OUT/arena.c"
gen="\"$PWD/$OUT/arena.c\""
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -DCLV_GENERATED="$gen" "$dir/driver.c" -o "$OUT/arena"
"$OUT/arena"
"$CC" -std=c11 "${SAN[@]}" -DCLV_GENERATED="$gen" "$dir/driver.c" -o "$OUT/arena-asan"
ASAN_OPTIONS="halt_on_error=1:detect_leaks=${DETECT_LEAKS:-0}" "$OUT/arena-asan"

want=$dir/reset.expect
check() {  # check <what> <command...>
  local what=$1; shift
  if ! "$@" > "$OUT/got.txt" 2> "$OUT/err.txt" || ! cmp -s "$want" "$OUT/got.txt"; then
    echo "heap arena ($what) differs from $want:"; diff "$want" "$OUT/got.txt" | head; cat "$OUT/err.txt"; exit 1
  fi
}
src=tests/cases/mem_limit_arena.clvr
"$CLEVER" c "$src" --trap=return -o "$OUT/reset.c"
rgen="\"$PWD/$OUT/reset.c\""
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -DCLV_GENERATED="$rgen" "$dir/reset.c" -o "$OUT/reset"
check "C" "$OUT/reset"
"$CC" -std=c11 "${SAN[@]}" -DCLV_GENERATED="$rgen" "$dir/reset.c" -o "$OUT/reset-asan"
check "C, ASan+UBSan" "$OUT/reset-asan"
"$CLEVER" wasm "$src" --trap=return -o "$OUT/reset.wasm"
check "wasm" "$NODE" "$dir/reset.mjs" "$OUT/reset.wasm" builtin
"$CLEVER" wasm "$src" --trap=return --heap=host -o "$OUT/reset-host.wasm"
check "wasm, --heap=host" "$NODE" "$dir/reset.mjs" "$OUT/reset-host.wasm" host
ex=tests/heap/arena/exe.clvr
"$CLEVER" c "$ex" --exe -o "$OUT/exe.one" > /dev/null
want_exe=$("$OUT/exe.one")
for prof in --dev --release --asan; do
  "$CLEVER" c "$ex" --exe --split-units $prof -o "$OUT/exe$prof" > /dev/null 2>&1
  got=$("$OUT/exe$prof")
  [[ "$got" == "$want_exe" ]] || { echo "heap arena: --split-units $prof printed $got, one unit $want_exe"; exit 1; }
done
echo "heap arena: values and clv_heap_used == 0 after every call (C -O2, ASan+UBSan); out of memory inside nested arenas then clv_reset on C, wasm and wasm --heap=host; --split-units"
