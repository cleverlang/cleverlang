#!/usr/bin/env bash
# `@variadic(N) extern fun` (issue #57): C variadic host functions called with the platform's
# variadic ABI. tests/variadic/variadic.clvr built with `clever c --caps=host` and linked with
# variadic_driver.c, natively:
#
# * the prototypes end in `...` after N fixed parameters, under a private name bound to the
#   symbol by an assembler label (so they compile next to the system headers' own `open` and
#   `snprintf`), and each variadic argument is promoted explicitly by its Clever type;
# * va_probe (a C variadic function) reads back exactly what was passed: I8 -5, U16 65535,
#   I32 -123456, U32 4000000000, I64 -9e18, U64 max, Bool, a pointer; snprintf formats
#   `%d|%lld|%llu|%s`; open(path, O_CREAT | .., 0640) creates a file of mode 0640;
# * the control (the same program without `@variadic`, a fixed-arity prototype): on Apple
#   arm64, where variadic arguments go on the stack, va_probe reads something else;
# * `@variadic` keeps the fixed-arity import on wasm (a wasm host has no C varargs).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/variadic
rm -rf "$OUT"; mkdir -p "$OUT"
fail=0
src=tests/variadic/variadic.clvr
"$CLEVER" c "$src" --caps=host -o "$OUT/host.c"
for want in \
    'extern uint64_t clv_va_va_probe(uint32_t a0, ...) __asm__(CLV_ASM_SYM("va_probe"));' \
    'extern uint32_t clv_va_snprintf(uint8_t *a0, uint64_t a1, uint8_t *a2, ...) __asm__(CLV_ASM_SYM("snprintf"));' \
    'extern uint32_t clv_va_open(uint8_t *a0, uint32_t a1, ...) __asm__(CLV_ASM_SYM("open"));' \
    ' *   extern uint32_t open(uint8_t *a0, uint32_t a1, ...);' \
    'clv_va_va_probe(v0_tag, (int)(int8_t)v1_a, (int)v2_b, (int)(int32_t)v3_x, (unsigned)v4_d, (long long)(int64_t)v5_e, (unsigned long long)v6_f, (int)v7_g, (void *)((uint8_t *)v8_s));' \
    'clv_va_open(((uint8_t *)v0_path), v1_flags, (unsigned)v2_mode);'; do
  grep -qF -- "$want" "$OUT/host.c" || { echo "FAIL generated C lacks: $want"; fail=1; }
done
# next to the system headers' prototypes of the same functions (the runtime of an executable
# includes <fcntl.h> and <stdio.h>)
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -include fcntl.h -include stdio.h -c "$OUT/host.c" -o "$OUT/host.o"
"$CC" -O2 -w "$OUT/host.o" tests/variadic/variadic_driver.c -o "$OUT/host"
got=$("$OUT/host" "$OUT/created.txt") || true
want='probe 7000: a=-5 b=65535 x=-123456 d=4000000000 e=-9000000000000000000 f=18446744073709551615 g=1 s=same pointer
format 46: -42|-1234567890123|18446744073709551615|clever
create: mode 640'
if [[ $got == "$want" ]]; then
  echo "ok   $(uname -s) $(uname -m): every variadic argument arrives as passed (va_probe, snprintf, open's mode 0640)"
else
  echo "FAIL variadic calls:"; echo "$got"; echo "want:"; echo "$want"; fail=1
fi
# the control: a fixed-arity prototype of the same functions
sed 's/@variadic([0-9]*) //' "$src" > "$OUT/fixed.clvr"
"$CLEVER" c "$OUT/fixed.clvr" --caps=host -o "$OUT/fixed.c"
"$CC" -O2 -w "$OUT/fixed.c" tests/variadic/variadic_driver.c -DCONTROL -o "$OUT/fixed"
ctl=$("$OUT/fixed")
if [[ $(uname -s) == Darwin && $(uname -m) == arm64 ]]; then
  if [[ $ctl != "$(head -1 <<<"$want")" ]]; then
    echo "ok   control: through a fixed-arity prototype va_probe reads the stack instead ($ctl)"
  else echo "FAIL control: the fixed-arity call read the right values on Apple arm64"; fail=1; fi
else
  echo "ok   control: built (the mismatch is Apple arm64's; here: $ctl)"
fi
# wasm: the import keeps every parameter (no C varargs across the wasm boundary)
"$CLEVER" wasm-c "$src" --caps=host -o "$OUT/host.wasm.c"
if grep -q 'import_name("open"))) extern uint32_t clv_i[0-9]*_open(uint8_t \*a0, uint32_t a1, uint32_t a2);' "$OUT/host.wasm.c" \
    && ! grep -q '\.\.\.)' "$OUT/host.wasm.c"; then
  echo "ok   wasm32 C: fixed-arity imports (open(path, flags, mode))"
else echo "FAIL wasm32 C imports:"; grep -n 'import_name' "$OUT/host.wasm.c"; fail=1; fi
exit $fail
