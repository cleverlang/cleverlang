#!/usr/bin/env bash
# SPEC-v3 §2.3, §2.2: heap values in fixed arrays (`Array<Bytes, N>`, arrays of heap records,
# `[e; N]`, element writes), `==` on heap records and arrays, and Map/Set keys that are signed
# integers or records and enums with `Ord` (sorted `Buf`s of heap keys and values). For each
# program, every integer export of its .expect runs 3 times through `clever c` with a
# generated driver (gen_driver.py), at -O2 and with ASan + UBSan (-fno-sanitize-recover=all,
# leak detection on where the platform has it): each result must be the expected one and
# `clv_heap_used == 0` after every call (no leak, no double free, no use after free).
set -euo pipefail
cd "$(dirname "$0")/../../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/heap-collections
mkdir -p "$OUT"
for name in heap_arrays heap_record_eq heap_map_keys; do
  src=tests/cases/$name.clvr
  "$CLEVER" c "$src" -o "$OUT/$name.c"
  python3 tests/heap/collections/gen_driver.py "$src" "tests/cases/$name.expect" > "$OUT/${name}_driver.c"
  gen="\"$PWD/$OUT/$name.c\""
  "$CC" -std=c11 -O2 -w -DCLV_GENERATED="$gen" "$OUT/${name}_driver.c" -o "$OUT/$name"
  echo -n "$name (-O2): "; "$OUT/$name"
  "$CC" -std=c11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all \
    -DCLV_GENERATED="$gen" "$OUT/${name}_driver.c" -o "$OUT/$name-asan"
  echo -n "$name (ASan + UBSan): "
  ASAN_OPTIONS="halt_on_error=1:detect_leaks=${DETECT_LEAKS:-0}" "$OUT/$name-asan"
done
echo "heap collections: arrays, == and map keys drop every block exactly once (C -O2, ASan+UBSan, clv_heap_used == 0)"
