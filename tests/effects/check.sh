#!/usr/bin/env bash
# SPEC-v3 §4.3, §4.6: the `effects` checks that are not differential runs.
#
# * `clever check --effects F` prints the inferred effect set of every function. Each
#   tests/effects/NAME.effects is written by hand from the rules of §4.3 (never from
#   Clever's output) and must equal the output for tests/cases/NAME.clv.
# * `clever prove F` checks the `@noabort` obligations and proves the laws. Each
#   tests/effects/NAME.prove holds the expected exit code and the expected `noabort` lines
#   and law verdicts (status and name) for tests/effects/NAME.clv or, if there is none,
#   tests/cases/NAME.clv: the conservation law of the STF example (eff_stf) is proven.
set -euo pipefail
cd "$(dirname "$0")/../.."
# `proof by bv` needs the SAT solver of the pinned toolchain (as tests/run.sh sets it)
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/effects
mkdir -p "$OUT"
bad=0
for want in tests/effects/*.effects; do
  name=$(basename "$want" .effects)
  if ! diff -u "$want" <("$CLEVER" check --effects "tests/cases/$name.clv"); then
    echo "tests/effects/$name.effects: effect sets differ"; bad=1
  fi
done
for want in tests/effects/*.prove; do
  name=$(basename "$want" .prove)
  src=tests/effects/$name.clv
  [[ -f $src ]] || src=tests/cases/$name.clv
  set +e
  "$CLEVER" prove "$src" -o "$OUT/$name.proofs.json" --cache "$OUT/cache" > "$OUT/$name.log" 2>&1
  code=$?
  set -e
  got=$( { echo "exit $code"; grep -E '^(noabort |proven |failed |FAILED |unproven )' "$OUT/$name.log" \
    | sed -E -e 's/^(proven \(assuming [^)]*\)) +([^ ]+).*/\1  \2/' -e 't' \
             -e 's/^proven \(clever kernel\) +([^ ]+).*/proven         \1/' -e 't' \
             -e 's/^(proven|failed|FAILED|unproven) +([^ ]+).*/\1         \2/' ; } )
  if ! diff -u "$want" <(echo "$got"); then
    echo "tests/effects/$name.prove: \`clever prove $src\` differs (log: $OUT/$name.log)"; bad=1
  fi
done
# `clever c --require-noabort` fails the build exactly when an obligation fails
for name in noabort_ok noabort_fail; do
  set +e
  "$CLEVER" c "tests/effects/$name.clv" --require-noabort -o "$OUT/$name.c" > "$OUT/$name.c.log" 2>&1
  code=$?
  set -e
  want=0; [[ $name == noabort_fail ]] && want=1
  if [[ $code != "$want" ]]; then
    echo "clever c --require-noabort tests/effects/$name.clv: exit $code, want $want"; bad=1
  fi
done
# `--require-noabort` checks the build the command makes (SPEC-v3 §4.3): with the manifest's
# proven `ensures`, noabort_ensures's table index has no site (exit 0), without it the site
# stays (exit 1), on `clever c` and on `clever wasm`; another program's manifest fails; a
# recursive strict export fails; any other command rejects the flag (exit 2)
M="$OUT/noabort_ensures.proofs.json"
expect_exit() {
  local want=$1; shift
  set +e; "$CLEVER" "$@" > "$OUT/require.log" 2>&1; local code=$?; set -e
  if [[ $code != "$want" ]]; then echo "clever $*: exit $code, want $want"; bad=1; fi
}
expect_exit 0 c tests/effects/noabort_ensures.clv --use-proofs "$M" --require-noabort -o "$OUT/ne.c"
expect_exit 1 c tests/effects/noabort_ensures.clv --require-noabort -o "$OUT/ne.c"
expect_exit 0 c -o "$OUT/ne.c" --require-noabort tests/effects/noabort_ensures.clv --use-proofs "$M"
expect_exit 0 wasm tests/effects/noabort_ensures.clv --use-proofs "$M" --require-noabort -o "$OUT/ne.wasm"
expect_exit 1 wasm tests/effects/noabort_ensures.clv --require-noabort -o "$OUT/ne.wasm"
expect_exit 1 c tests/effects/noabort_ensures.clv --use-proofs "$OUT/noabort_ok.proofs.json" --require-noabort -o "$OUT/ne.c"
expect_exit 1 c tests/effects/noabort_recursion.clv --require-noabort -o "$OUT/nr.c"
expect_exit 2 js tests/effects/noabort_ensures.clv --require-noabort -o "$OUT/ne.js"
# the arithmetic `ensures` of noabort_ensures_expr is assumed at the call site
expect_exit 0 c tests/effects/noabort_ensures_expr.clv --use-proofs "$OUT/noabort_ensures_expr.proofs.json" --require-noabort -o "$OUT/nx.c"
expect_exit 1 c tests/effects/noabort_ensures_expr.clv --require-noabort -o "$OUT/nx.c"
# a package: `clever prove` of the entry proves the other file's `ensures` (`p::ix`), and the
# entry's build assumes it; without the manifest the obligation fails
expect_exit 0 prove tests/effects/pkg_ensures/main.clv -o "$OUT/pkg_ensures.proofs.json" --cache "$OUT/cache"
grep -q '"name": "p::ix.ensures.0".*"status": "proven (clever kernel)"' "$OUT/pkg_ensures.proofs.json" \
  || { echo "clever prove tests/effects/pkg_ensures/main.clv: p::ix.ensures.0 not proven"; bad=1; }
expect_exit 0 c tests/effects/pkg_ensures/main.clv --use-proofs "$OUT/pkg_ensures.proofs.json" --require-noabort -o "$OUT/pk.c"
expect_exit 1 c tests/effects/pkg_ensures/main.clv --require-noabort -o "$OUT/pk.c"
# SPEC-v1 §4.7: an `inline fun` still called in the printed C is declared `always_inline`
"$CLEVER" c tests/effects/inline_leak.clv -o "$OUT/inline_leak.c" > "$OUT/inline_leak.log" 2>&1 \
  || { echo "clever c tests/effects/inline_leak.clv failed (log: $OUT/inline_leak.log)"; bad=1; }
if grep -qE '^ +clv_f[0-9]+_bump\(' "$OUT/inline_leak.c" &&
   ! grep -qE '^static inline void clv_f[0-9]+_bump\(.*always_inline' "$OUT/inline_leak.c"; then
  echo "tests/effects/inline_leak.clv: a call of the inline fun bump remains without always_inline"; bad=1
fi
# `--consensus` (SPEC-v3 §5.7): the build is consensus code, so a program with floats fails
# exactly as if it declared `@consensus`, and one without them is unaffected
set +e
msg=$("$CLEVER" check --consensus tests/cases/flt_misc.clv 2>&1); code=$?
"$CLEVER" check --consensus tests/cases/arith_checked.clv > /dev/null 2>&1; code2=$?
set -e
if [[ $code != 1 ]] || ! grep -q "tests/cases/flt_misc.clv:5:.*floats are not allowed in consensus code" <<<"$msg"; then
  echo "clever check --consensus tests/cases/flt_misc.clv: exit $code: $msg"; bad=1
fi
if [[ $code2 != 0 ]]; then echo "clever check --consensus tests/cases/arith_checked.clv: exit $code2"; bad=1; fi
[[ $bad == 0 ]] && echo "effects: $(ls tests/effects/*.effects tests/effects/*.prove | wc -l | tr -d ' ') checks agree"
exit $bad
