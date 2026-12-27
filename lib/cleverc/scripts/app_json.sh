#!/bin/sh
# clever-json (/Users/betterclever/projects/clever-json, read-only) as a C library built by
# cleverc (`cleverc lib src/json.clvr`) and by the Lean `clever` (`clever c`... the
# committed dist/ build): the header's declarations against dist/clever_json.h, then its
# C driver tests/c/cj.c linked against each, on every JSONTestSuite file in five modes.
# Output in $OUT (default /tmp/cleverc-apps/json).
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
J=${JSON:-/Users/betterclever/projects/clever-json}
OUT=${OUT:-/tmp/cleverc-apps/json}
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$OUT/lean"
CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core} "$here/bin/cleverc" lib "$J/src/json.clvr" -o "$OUT/clever_json.c"
decls() { grep -E '^[a-z].*\(' "$1" | sed 's/  */ /g' | sort; }
decls "$OUT/clever_json.h" > "$OUT/decls.cleverc"; decls "$J/dist/clever_json.h" > "$OUT/decls.dist"
if cmp -s "$OUT/decls.cleverc" "$OUT/decls.dist"; then echo "ABI: header declarations == dist/clever_json.h"; else echo "ABI: DIFFERENT"; diff "$OUT/decls.cleverc" "$OUT/decls.dist" | head; exit 1; fi
(cd "$J" && "$CLEVER" c src/json.clvr -o "$OUT/lean/clever_json.c" &&
  "$CLEVER" header src/json.clvr -o "$OUT/lean/clever_json.h")
clang -O2 -w -I"$OUT" "$J/tests/c/cj.c" "$OUT/clever_json.c" -o "$OUT/cj-cleverc"
clang -O2 -w -I"$OUT/lean" "$J/tests/c/cj.c" "$OUT/lean/clever_json.c" -o "$OUT/cj-lean"
n=$(ls "$J"/tests/suite/*.json | wc -l | tr -d ' ')
for m in validate canon minify roundtrip query; do
  "$OUT/cj-cleverc" -f $m "$J"/tests/suite/*.json > "$OUT/$m.cleverc" 2>&1 || true
  "$OUT/cj-lean" -f $m "$J"/tests/suite/*.json > "$OUT/$m.lean" 2>&1 || true
  if cmp -s "$OUT/$m.cleverc" "$OUT/$m.lean"; then echo "$m: identical ($n files)"; else echo "$m: DIFFERENT"; exit 1; fi
done
