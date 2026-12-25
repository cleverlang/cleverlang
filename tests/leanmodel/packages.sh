#!/usr/bin/env bash
# The Lean model and `clever prove` of a file that is one of several in a package, or that
# imports a package (SPEC-v3 §3.4, §3.8, §8.1, §8.9):
#   1. order/, deep/: the model declares the types of other files and packages in field
#      order: through a `Buf<T>` field over three files (order/), and over three packages
#      through type arguments, `Option`, `Result`, arrays and enum payloads, with records
#      that hold each other through buffers (deep/); words/: a package and what it declares
#      are spelled like words of Lean and names of the model; the models check;
#   2. par/: `par for` in generic functions of another package (default and impl methods,
#      two type parameters, zipped sources, recursion inside and around the body): the model
#      checks, every `.mono` theorem included, and nothing of the instances is sealed;
#   3. eqlaws/: the laws of an impl are proven where it is declared, and nowhere else
#      (except a sibling's derived `Eq` that the entry's own derived laws need): elsewhere
#      they are stated unproven, never FAILED, and `clever prove` exits 0. A wrong `Eq` still
#      fails where it is declared, and a proof that uses an unproven law is not proven;
#   4. the lock of a package names its dependencies, with their impls' laws, and no others.
# --fast: the models and what the text of the model shows, without `clever prove` (seconds).
# Run from anywhere; exits non-zero on any failure.
set -euo pipefail
export PATH="/usr/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
D=tests/leanmodel/packages
fast=0
[[ ${1:-} == --fast ]] && fast=1
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
bad=0
fail() { echo "FAIL $*"; bad=1; }

model() {  # FILE -> $OUT/m.lean, checked by Lean
  if ! out=$("$C" lean "$1" -o "$OUT/m.lean" 2>&1); then
    fail "clever lean $1: $out"; : > "$OUT/m.lean"; return
  fi
  if ! out=$(lake env lean "$OUT/m.lean" 2>&1) || grep -q "error" <<<"$out"; then
    fail "$1: the model does not check: $(grep -m3 error <<<"$out")"
  fi
}
has() { grep -qE -- "$2" "$OUT/m.lean" || fail "$1: the model has no line matching $2"; }
hasnt() { if grep -qE -- "$2" "$OUT/m.lean"; then fail "$1: the model has a line matching $2"; fi; }

# 1. declaration order across files and packages
model $D/order/src/a.clvr
order=$(grep -oE '^structure («ord::)?(Leaf|Mid|Top)»?' "$OUT/m.lean" | sed -E 's/structure («ord::)?//; s/»//' | tr '\n' ' ')
[[ $order == "Leaf Mid Top " ]] || fail "$D/order: structures in the order '$order', want 'Leaf Mid Top'"
model $D/deep/app/app.clvr
model $D/words/app/m.clvr

# 2. par for in generics of another package
P=$D/par/app/main.clvr
model $P
has $P '^theorem .*steps\$parlib::Add».mono'
has $P '^theorem .*walk\$Xor\$\$par0».mono'
has $P '^theorem .*inner\$Xor\$\$par0».mono'
hasnt $P 'def «parlib::[a-zA-Z]*\$.*\.impl '
hasnt $P 'def «parlib::Op.ap\$Xor».impl '
has $P 'def «parlib::Op.ap\$parlib::Add».impl '

# 3. the laws of impls, in the text of the model
"$C" lean $D/eqlaws/src/a.clvr -o "$OUT/m.lean"
has a.clvr '^theorem «Eq.lawful\$R»'
"$C" lean $D/eqlaws/src/b.clvr -o "$OUT/m.lean"
hasnt b.clvr 'Eq.lawful\$eq::'
hasnt b.clvr 'def «Eq.eq\$eq::R».impl '
"$C" lean $D/eqlaws/src/c.clvr -o "$OUT/m.lean"
has c.clvr '^theorem «Eq.lawful\$eq::R»'
has c.clvr '^theorem «Eq.lawful\$Mine»'
for f in dep/e.clvr dep/q.clvr dep2/d.clvr dep3/e.clvr; do
  "$C" lean $D/eqlaws/$f -o "$OUT/m.lean"
  hasnt $f 'Eq.lawful\$[a-zA-Z0-9]*::'
  hasnt $f 'Eq.lawful\$Far'
done

# 4. the lock
cp -R $D/eqlaws "$OUT/lockws"
rm -rf "$OUT/lockws/src/bad.clvr" "$OUT/lockws/dep"
"$C" lock --accept "$OUT/lockws/dep2" > /dev/null || fail "clever lock $D/eqlaws/dep2"
deps=$(grep '^dep ' "$OUT/lockws/dep2/clever.lock" | tr '\n' ' ')
[[ $deps == "dep eq " ]] || fail "the lock of dep2 names '$deps', want 'dep eq'"
# a law with a proof clause is `claimed` in a lock (the lock does not run the prover, §8.4)
grep -q '^  law Eq.reflexive<eq::R> claimed' "$OUT/lockws/dep2/clever.lock" ||
  fail "the lock of dep2 does not list Eq.reflexive<eq::R> as a claimed law of eq"
if grep -q 'Far' "$OUT/lockws/dep2/clever.lock"; then fail "the lock of dep2 lists its own type"; fi
# `Far` of dep2 derives `Eq` over a type of another package, so its laws have no proof there
"$C" lock --accept "$OUT/lockws/dep3" > /dev/null || fail "clever lock $D/eqlaws/dep3"
deps=$(grep '^dep ' "$OUT/lockws/dep3/clever.lock" | tr '\n' ' ')
[[ $deps == "dep dep2 dep eq " ]] || fail "the lock of dep3 names '$deps', want 'dep dep2 dep eq'"
grep -q '^  law Eq.reflexive<dep2::Far> tested' "$OUT/lockws/dep3/clever.lock" ||
  fail "the lock of dep3 does not list Eq.reflexive<dep2::Far> as tested"
grep -q '^  law Eq.reflexive<eq::R> claimed' "$OUT/lockws/dep3/clever.lock" ||
  fail "the lock of dep3 does not list Eq.reflexive<eq::R> as claimed"

if [[ $fast == 1 ]]; then
  [[ $bad == 0 ]] && echo "leanmodel packages (fast): ok"
  exit $bad
fi

# 3. the laws of impls, proven: every file's report first, a few at a time
files=(eqlaws/src/a.clvr eqlaws/src/c.clvr eqlaws/src/bad.clvr eqlaws/src/ord.clvr eqlaws/src/b.clvr
  eqlaws/dep/e.clvr eqlaws/dep/q.clvr eqlaws/dep/o.clvr eqlaws/dep/lemma.clvr eqlaws/dep2/d.clvr
  eqlaws/dep3/e.clvr par/app/main.clvr)
report() { echo "$OUT/report.${1//\//_}"; }
n=0
for f in "${files[@]}"; do
  r=$(report "$f")
  ("$C" prove $D/$f -o "$r.json" --cache "$r.cache" > "$r" 2>&1 && echo 0 > "$r.code" || echo $? > "$r.code") &
  n=$((n + 1))
  if ((n % ${CLEVER_JOBS:-3} == 0)); then wait; fi
done
wait
prove() {  # FILE -> its report in $OUT/report, the exit code in $code
  local r
  r=$(report "$1")
  cp "$r" "$OUT/report"
  code=$(cat "$r.code")
}
is() { grep -qE "^$2 +$3( |\$)" "$OUT/report" || fail "$1: $3 is not $2"; }
code_is() { [[ $code == "$2" ]] || fail "clever prove $1: exit $code, want $2"; }
prove eqlaws/src/a.clvr
code_is src/a.clvr 0
for t in R P; do for l in lawful reflexive symmetric transitive; do is a.clvr proven "Eq\.$l<$t>"; done; done
prove eqlaws/src/c.clvr
code_is src/c.clvr 0
for t in Mine eq::R; do for l in lawful reflexive symmetric transitive; do is c.clvr proven "Eq\.$l<$t>"; done; done
prove eqlaws/src/bad.clvr
code_is src/bad.clvr 4
is bad.clvr FAILED 'Eq\.lawful<Q>'
is bad.clvr FAILED 'Eq\.symmetric<Q>'
if grep -qE '^proven +Eq\.[a-z]+<Q>' "$OUT/report"; then fail "bad.clvr: $(grep -m1 -E '^proven +Eq\.[a-z]+<Q>' "$OUT/report")"; fi
prove eqlaws/src/ord.clvr
code_is src/ord.clvr 0
is ord.clvr proven 'Eq\.lawful<V>'
is ord.clvr unproven 'Ord\.consistent<V>'
is ord.clvr proven 'Norm\.again<N>'
for f in src/b.clvr dep/e.clvr; do
  prove eqlaws/$f
  code_is $f 0
  if grep -q "FAILED" "$OUT/report"; then fail "$f: $(grep -m2 FAILED "$OUT/report")"; fi
  for t in R P; do for l in reflexive symmetric transitive; do is $f unproven "Eq\.$l<eq::$t>"; done; done
  if grep -q "Eq.lawful<eq::" "$OUT/report"; then fail "$f: states $(grep -m1 "Eq.lawful<eq::" "$OUT/report")"; fi
done
prove eqlaws/dep/q.clvr
code_is dep/q.clvr 0
is dep/q.clvr unproven 'Eq\.symmetric<eq::Q>'
prove eqlaws/dep/o.clvr
code_is dep/o.clvr 0
is dep/o.clvr unproven 'Eq\.reflexive<eq::V>'
is dep/o.clvr unproven 'eq::Norm\.again<eq::N>'
prove eqlaws/dep/lemma.clvr
code_is dep/lemma.clvr 4
is dep/lemma.clvr FAILED viaR
for f in dep2/d.clvr dep3/e.clvr; do
  prove eqlaws/$f
  code_is $f 0
  is $f unproven 'Eq\.reflexive<(dep2::)?Far>'
done

# 2. a proof about an impl of another package's trait
prove par/app/main.clvr
code_is $P 0
is $P proven xorAp

[[ $bad == 0 ]] && echo "leanmodel packages: ok"
exit $bad
