#!/usr/bin/env bash
# SPEC-v3 §4.8, §4.11: C and Rust call Clever. `clever header` and `clever rust` declare the
# exports of interop.clvr; c_driver.c and rust_driver.rs are compiled against them (the
# layout assertions are part of the declarations) and linked with the C of `clever c`.
# Also: the `--trap=return` header of tests/heap/reset/reset.clvr compiles with its driver.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
RUSTC=${RUSTC:-rustc}
OUT=out/interop
mkdir -p "$OUT"
"$CLEVER" c tests/interop/interop.clvr -o "$OUT/interop.c"
"$CLEVER" header tests/interop/interop.clvr -o "$OUT/interop.h"
"$CLEVER" rust tests/interop/interop.clvr -o "$OUT/interop.rs"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -c "$OUT/interop.c" -o "$OUT/interop.o"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -I "$OUT" tests/interop/c_driver.c "$OUT/interop.o" -o "$OUT/c_driver"
c=$("$OUT/c_driver")
cp tests/interop/rust_driver.rs "$OUT/main.rs"
ar rcs "$OUT/libinterop.a" "$OUT/interop.o"
"$RUSTC" --edition 2021 -O -D warnings "$OUT/main.rs" -L "$OUT" -l static=interop -o "$OUT/rust_driver"
r=$("$OUT/rust_driver")
# the same declarations under edition 2024 (which wants `unsafe extern`), pulled in with include!
# as a build.rs that writes them to OUT_DIR would, with no warning
cat > "$OUT/include2024.rs" <<'RS'
mod ffi { include!("interop.rs"); }
fn main() { let _ = ffi::clv_reset as unsafe extern "C" fn(); }
RS
if grep -q 'pub fn clv_reset' "$OUT/interop.rs"; then :; else
  printf 'mod ffi { include!("interop.rs"); }\nfn main() {}\n' > "$OUT/include2024.rs"; fi
"$RUSTC" --edition 2024 -D warnings -A dead_code "$OUT/include2024.rs" -o "$OUT/include2024"
# and the C header from C++, which needs its extern "C" block to link
if command -v "${CXX:-clang++}" >/dev/null; then
  printf '#include "interop.h"\nint main() { return 0; }\n' > "$OUT/cpp_host.cpp"
  "${CXX:-clang++}" -std=c++17 -Wall -Werror -fsyntax-only -I "$OUT" "$OUT/cpp_host.cpp"
  grep -q '^extern "C" {$' "$OUT/interop.h" || { echo "interop: the header has no extern \"C\" block for C++"; exit 1; }
fi
# the --trap=return declarations match the wrappers
"$CLEVER" c tests/heap/reset/reset.clvr --trap=return -o "$OUT/reset.c"
"$CLEVER" header tests/heap/reset/reset.clvr --trap=return -o "$OUT/reset.h"
grep -q '^uint32_t sum(uint64_t a, uint64_t b, uint64_t \*clv_out);$' "$OUT/reset.h" \
  && grep -q '^void clv_reset(void);$' "$OUT/reset.h" \
  || { echo "interop: the --trap=return header does not declare the wrappers"; exit 1; }
cat > "$OUT/reset_host.c" <<'C'
#include "reset.h"
#include <stdio.h>
int main(void) {
  uint64_t r = 0;
  uint32_t a = sum(2, 3, &r), b = sum(UINT64_MAX, 1, &r), c = sum(2, 3, &r);
  clv_reset();
  uint32_t d = sum(2, 3, &r);
  printf("%u %u %u %u %llu\n", a, b, c, d, (unsigned long long)r);
  return 0;
}
C
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -c "$OUT/reset.c" -o "$OUT/reset.o"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -I "$OUT" "$OUT/reset_host.c" "$OUT/reset.o" -o "$OUT/reset_host"
[[ $("$OUT/reset_host") == "0 1 255 0 5" ]] \
  || { echo "interop: the --trap=return header does not call the wrappers right"; exit 1; }
echo "interop: $c; $r; --trap=return header agrees with its C"
