#!/bin/bash
# The @noabort(strict) checker (src/noabort_check.clvr):
#   1. every cleverlang tests/effects/noabort_*.clvr that has a .prove: cleverc's verdict lines
#      (sites with line:col, allocation / check point / host call counts, recursive functions)
#      against the reference's;
#   2. the real cores: clever-redis src/core/api.clvr (22 exports), clever-sqlite
#      src/core/api.clvr (30 exports), cleverc's own 16 @noabort(strict) functions;
#   3. tests/noabort/probes.clvr: adversarial off-by-one / unchecked probes (8 must fail,
#      8 must be proven);
#   4. `cleverc c F --require-noabort -o F.c` (a library: lib C) and `cleverc checks F`.
here=$(cd "$(dirname "$0")/.." && pwd)
projects=${CLEVER_PROJECTS:-/Users/betterclever/projects}
CL=${CLEVERLANG:-$projects/cleverlang}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
C="$here/bin/cleverc"
OUT=${OUT:-$here/out/noabort}; rm -rf "$OUT"; mkdir -p "$OUT"
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }
echo "== 1. the reference's fixtures (tests/effects/noabort_*.prove)"
m=0; t=0
for p in "$CL"/tests/effects/noabort_*.prove; do
  f=${p%.prove}; n=$(basename "$f"); t=$((t + 1))
  "$C" check "$f.clvr" --require-noabort > "$OUT/$n.txt" 2>&1; code=$?
  want=$(sed -n 's/^exit //p' "$p" | head -1)
  if diff <(grep '^noabort' "$OUT/$n.txt" | sort) <(grep '^noabort' "$p" | sort) > "$OUT/$n.diff" && [ "$code" = "$want" ]; then
    m=$((m + 1)); echo "ok   $n: $(grep -c '^noabort' "$p") verdict line(s) identical (exit $code, reference $want)"
  else bad "$n (exit $code, expected $want)"; cat "$OUT/$n.diff"; fi
done
echo "     $m / $t fixtures identical"
echo "== 2. real cores"
for spec in "clever-redis:22" "clever-sqlite:30"; do
  p=${spec%%:*}; n=${spec#*:}
  "$C" check "$projects/$p/src/core/api.clvr" --require-noabort > "$OUT/$p.txt" 2>&1
  tail -1 "$OUT/$p.txt" | grep -q "$n obligation(s), $n proven, 0 failed" && ok "$p src/core/api.clvr: $(tail -1 "$OUT/$p.txt")" || { bad "$p"; grep -v 'proven' "$OUT/$p.txt"; }
done
"$C" check "$here/src/main.clvr" --require-noabort > "$OUT/cleverc.txt" 2>&1
tail -1 "$OUT/cleverc.txt" | grep -q "16 obligation(s), 16 proven, 0 failed" && ok "cleverc src/ (laws.clvr's helpers and the rest): $(tail -1 "$OUT/cleverc.txt")" || { bad cleverc; tail -5 "$OUT/cleverc.txt"; }
echo "== 3. adversarial probes"
"$C" check "$here/tests/noabort/probes.clvr" --require-noabort > "$OUT/probes.txt" 2>&1; code=$?
nb=$(grep -c '^noabort     bad.*FAILED' "$OUT/probes.txt"); no=$(grep -c '^noabort     ok.*proven' "$OUT/probes.txt")
[ $code = 4 ] && [ "$nb" = 8 ] && [ "$no" = 8 ] && ok "probes: 8/8 bad caught, 8/8 ok proven" || { bad "probes ($nb bad, $no ok, exit $code)"; cat "$OUT/probes.txt"; }
echo "== 4. commands"
"$C" c "$projects/clever-redis/src/core/api.clvr" --require-noabort -o "$OUT/rcore.c" > "$OUT/c.txt" 2>&1 && [ -s "$OUT/rcore.c" ] && grep -q 'rc_glob' "$OUT/rcore.h" \
  && ok "cleverc c api.clvr --require-noabort -o rcore.c: $(tail -1 "$OUT/c.txt"); C + header written" || { bad "c --require-noabort"; cat "$OUT/c.txt"; }
"$C" c "$CL/tests/effects/noabort_fail.clvr" --require-noabort -o "$OUT/nf.c" > "$OUT/nf.txt" 2>&1; code=$?
[ $code = 4 ] && [ ! -s "$OUT/nf.c" ] && ok "a failed obligation: exit 4, no C" || bad "noabort_fail: exit $code"
"$C" checks "$CL/tests/effects/noabort_fail.clvr" > "$OUT/checks.txt" && grep -q 'bump: 1 trap site' "$OUT/checks.txt" && ok "checks: $(head -1 "$OUT/checks.txt")" || bad "checks"
[ $fail = 0 ] && echo "noabort_check: all checks passed"
exit $fail
