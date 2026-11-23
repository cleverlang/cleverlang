#!/usr/bin/env bash
# The Lean model and `clever prove` of a file that is one of several in a package, or that
# imports a package (SPEC-v3 §3.4, §3.8, §8.1):
#   1. order/: the model declares the records of other files in field order, also through a
#      `Buf<T>` field (`Top` of a.clv holds `Mid` of t.clv, which holds `Buf<Leaf>` of u.clv);
#      the model checks;
#   2. eqlaws/: the laws of an `Eq` impl, derived (`R`) or written with proofs (`P`), are
#      proven by `clever prove` of the file that declares them (src/a.clv), and are another
#      file's obligations everywhere else: in a sibling file of the package (src/b.clv) and in
#      a program that imports the package (dep/e.clv) they are stated unproven, never FAILED,
#      and `clever prove` exits 0 (their `eq` is renamed and sealed there, so a re-proof failed).
# Run from anywhere; exits non-zero on any failure.
set -euo pipefail
export PATH="/usr/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
D=tests/leanmodel/packages
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
bad=0
fail() { echo "FAIL $*"; bad=1; }

# 1. declaration order across files
"$C" lean $D/order/src/a.clv -o "$OUT/order.lean"
order=$(grep -oE '^structure («ord::)?(Leaf|Mid|Top)»?' "$OUT/order.lean" | sed -E 's/structure («ord::)?//; s/»//' | tr '\n' ' ')
[[ $order == "Leaf Mid Top " ]] || fail "$D/order: structures in the order '$order', want 'Leaf Mid Top'"
if ! out=$(lake env lean "$OUT/order.lean" 2>&1) || grep -q "error" <<<"$out"; then
  fail "$D/order: the model does not check: $(grep -m3 error <<<"$out")"
fi

# 2. Eq laws: proven where declared, unproven (not FAILED) elsewhere
prove() {  # FILE -> the report in $OUT/report, the exit code in $code
  set +e
  "$C" prove "$1" -o "$OUT/p.json" --cache "$OUT/cache" > "$OUT/report" 2>&1
  code=$?
  set -e
}
prove $D/eqlaws/src/a.clv
[[ $code == 0 ]] || fail "clever prove $D/eqlaws/src/a.clv: exit $code"
for t in R P; do
  for l in lawful reflexive symmetric transitive; do
    grep -qE "^proven +Eq\.$l<$t>" "$OUT/report" || fail "$D/eqlaws/src/a.clv: Eq.$l<$t> not proven"
  done
done
for f in src/b.clv dep/e.clv; do
  prove $D/eqlaws/$f
  [[ $code == 0 ]] || fail "clever prove $D/eqlaws/$f: exit $code"
  if grep -q "FAILED" "$OUT/report"; then fail "$D/eqlaws/$f: $(grep -m2 FAILED "$OUT/report")"; fi
  for t in R P; do
    for l in reflexive symmetric transitive; do
      grep -qE "^unproven +Eq\.$l<eq::$t>" "$OUT/report" || fail "$D/eqlaws/$f: Eq.$l<eq::$t> is not listed unproven"
    done
    if grep -q "Eq.lawful<eq::$t>" "$OUT/report"; then fail "$D/eqlaws/$f: states Eq.lawful<eq::$t>"; fi
  done
done

[[ $bad == 0 ]] && echo "leanmodel packages: ok"
exit $bad
