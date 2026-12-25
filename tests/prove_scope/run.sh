#!/usr/bin/env bash
# `clever prove F` decides the laws of F's own package; `--all-deps` every law of the program
# (issue #55; Clever/Proof/Prove.lean, "The scope of a run").
#
# tests/prove_scope/app.clvr imports std and names `Eq` and `Ord`, so its program has the
# prelude's impl laws (`Eq.reflexive<I32>`, `Ord.consistent<U8>`, `Eq.reflexive<String>`, ..)
# besides its own: a top-level law, the derived laws of its record `Point` (with the model's
# `Eq.lawful<Point>`), the law of its trait's impl for `U32` and the laws of its impl of the
# prelude's `Eq` for std's `FoldHasher`.
#   1. by default its own laws are decided and the prelude's are not listed;
#   2. with --all-deps the prelude's are proven too, and its own lines are the same;
#   3. each manifest verifies in its own scope: `clever prove --verify` of the default one, and
#      `clever c --use-proofs M --verify` (which tries the target's scope, then every law) of the
#      --all-deps one.
# Every run has a fresh cache, so the Lean and kernel verdicts are this run's.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/prove_scope
rm -rf "$OUT"
mkdir -p "$OUT"
F=tests/prove_scope/app.clvr
fail=0
bad() { echo "FAIL: $*"; fail=1; }

own=('double_add' 'Eq.lawful<Point>' 'Eq.reflexive<Point>' 'Eq.symmetric<Point>' 'Eq.transitive<Point>'
     'Ord.consistent<Point>' 'Halve.small<U32>' 'Eq.reflexive<FoldHasher>' 'Eq.symmetric<FoldHasher>')
deps=('Eq.reflexive<I32>' 'Ord.consistent<U8>' 'Eq.reflexive<String>' 'Ord.leTransitive<Bytes>')
# the law names of a `clever prove` output
names() { sed -nE 's/^(proven \(clever kernel( \+ lean)?\)|proven|unproven|FAILED) +([^ ]+).*/\3/p' "$1"; }
has() { names "$1" | grep -Fxq "$2"; }

code=0
"$CLEVER" prove "$F" -o "$OUT/local.json" --cache "$OUT/cache-local" > "$OUT/local.out" 2>&1 || code=$?
code_all=0
"$CLEVER" prove "$F" --all-deps -o "$OUT/all.json" --cache "$OUT/cache-all" > "$OUT/all.out" 2>&1 || code_all=$?

# 1. the default: the file's own laws, proven as before; none of the prelude's
[[ $code == 0 ]] || bad "clever prove $F: exit $code (log $OUT/local.out)"
for l in "${own[@]}"; do has "$OUT/local.out" "$l" || bad "clever prove $F does not list its own law $l"; done
for l in "${deps[@]}"; do
  if has "$OUT/local.out" "$l"; then bad "clever prove $F proves the prelude's law $l without --all-deps"; fi
done
grep -q '^proven (clever kernel)  double_add ' "$OUT/local.out" || bad "double_add is not proven by default"
grep -q '^proven         Eq.reflexive<Point> ' "$OUT/local.out" || bad "Eq.reflexive<Point> is not proven by default"
grep -q '^proven (clever kernel)  Halve.small<U32> ' "$OUT/local.out" || bad "Halve.small<U32> is not proven by default"
# an impl of the prelude's trait for std's type, written here: the file's own
grep -q '^proven (clever kernel)  Eq.reflexive<FoldHasher> ' "$OUT/local.out" || bad "Eq.reflexive<FoldHasher> is not proven by default"

# 2. --all-deps: the prelude's laws too, and the file's own lines exactly as by default
[[ $code_all == 0 ]] || bad "clever prove $F --all-deps: exit $code_all (log $OUT/all.out)"
for l in "${deps[@]}"; do
  grep -Eq "^proven( \(clever kernel\))? +${l//[<>]/.} " "$OUT/all.out" || bad "clever prove $F --all-deps does not prove $l"
done
grep -v -e ' laws; Lean' -e '^wrote ' "$OUT/local.out" > "$OUT/local.lines"
missing=$(grep -Fxv -f "$OUT/all.out" "$OUT/local.lines" || true)
[[ -z $missing ]] || bad "lines of the default run that the --all-deps run does not have: $missing"
n_local=$(names "$OUT/local.out" | wc -l); n_all=$(names "$OUT/all.out" | wc -l)
(( n_all > n_local )) || bad "--all-deps lists $n_all laws, the default $n_local"

# 3. each manifest verifies in its scope
"$CLEVER" prove "$F" --verify "$OUT/local.json" > "$OUT/verify-local.out" 2>&1 \
  || bad "clever prove $F --verify of the default manifest: $(tail -1 "$OUT/verify-local.out")"
"$CLEVER" c "$F" --use-proofs "$OUT/all.json" --verify -o "$OUT/app.c" > "$OUT/verify-all.out" 2>&1 \
  || bad "clever c $F --use-proofs of the --all-deps manifest --verify: $(tail -1 "$OUT/verify-all.out")"

if [[ $fail == 0 ]]; then
  echo "ok clever prove: $n_local laws of the file by default, $n_all with --all-deps; both manifests verify"
else exit 1; fi
