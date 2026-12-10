#!/usr/bin/env bash
# SPEC-v3 §6 (stream `trust`): the trust report, content hashes, legalization lemmas.
#
# * Golden trust reports (tests/trust/golden/): for every lib/crypto program the report
#   `clever c` and `clever wasm` write with `--trust-report R --no-env`, and the text and
#   JSON reports of examples/goldilocks_contracts.clvr, tests/cases/eff_stf.clvr and
#   examples/u128.clvr (laws proven by the Clever kernel, their translation proven) built
#   with the manifest `clever prove` writes for them. The goldens are produced by Clever,
#   so they are regression tests, reviewed by hand when they change (§6.9), not oracles:
#   after a deliberate change run `tests/trust/check.sh --update` and read the diff.
# * Environment rows (no --no-env): the compiler hash is the SHA-256 of the binary
#   (`sha256sum`/`shasum`), and the wasm `size` row equals the code section that
#   tests/trust/wasm_code_size.py reads from the linked module.
# * Every lemma Clever/Trust/Legalize.lean names exists in Clever/Flow/LegalizeProofs.lean.
# * What the build uses (§6.1): tests/trust/reach/ imports std; the report lists only the std
#   code the program reaches, each function block under the file that declares it.
# * Hash invariance: tests/trust/hash/check.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/trust
mkdir -p "$OUT"
update=0; [[ "${1:-}" == --update ]] && update=1
bad=0
golden() {  # golden <name> <file produced>
  local want=tests/trust/golden/$1
  if [[ $update == 1 ]]; then cp "$2" "$want"; return; fi
  if [[ ! -f $want ]]; then echo "missing golden $want (tests/trust/check.sh --update)"; bad=1; return; fi
  if ! diff -u "$want" "$2" > "$OUT/$1.diff"; then
    echo "trust report differs from $want:"; head -n 40 "$OUT/$1.diff"; bad=1
  fi
}
n=0
# the lib/crypto builds are independent: run them in parallel, then compare in order
build() {  # build <c|wasm> <src>
  local name; name=$(basename "$2" .clvr)
  "$CLEVER" "$1" "$2" -o "$OUT/$name.$1" --trust-report "$OUT/$name.$1.txt" --no-env \
    > "$OUT/$name.$1.log" 2>&1 || { echo "clever $1 $2 failed (log: $OUT/$name.$1.log)"; return 1; }
}
export -f build
JOBS=${CLEVER_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
for src in lib/crypto/src/*/*.clvr; do printf '%s\0%s\0' c "$src" wasm "$src"; done \
  | CLEVER="$CLEVER" OUT="$OUT" xargs -0 -n 2 -P"$JOBS" bash -c 'build "$0" "$1"' || bad=1
for src in lib/crypto/src/*/*.clvr; do
  name=$(basename "$src" .clvr)
  for t in c wasm; do
    [[ -f $OUT/$name.$t.txt ]] && golden "$name.$t.txt" "$OUT/$name.$t.txt"
    n=$((n + 1))
  done
done
for src in examples/goldilocks_contracts.clvr tests/cases/eff_stf.clvr examples/u128.clvr; do
  name=$(basename "$src" .clvr)
  "$CLEVER" prove "$src" -o "$OUT/$name.proofs.json" --cache "$OUT/cache" > "$OUT/$name.prove.log" 2>&1 \
    || { echo "clever prove $src failed (log: $OUT/$name.prove.log)"; bad=1; continue; }
  "$CLEVER" trust "$src" --use-proofs "$OUT/$name.proofs.json" --no-env > "$OUT/$name.trust.txt"
  # the manifest path is in the report; make it independent of $OUT
  sed -i.bak "s#$OUT/#OUT/#g" "$OUT/$name.trust.txt"
  golden "$name.trust.txt" "$OUT/$name.trust.txt"
  "$CLEVER" trust "$src" --use-proofs "$OUT/$name.proofs.json" --no-env --json --target wasm > "$OUT/$name.trust.json"
  sed -i.bak "s#$OUT/#OUT/#g" "$OUT/$name.trust.json"
  golden "$name.trust.json" "$OUT/$name.trust.json"
  n=$((n + 2))
done
# programs without laws to prove: Mono instances (poly), externs with models (effects), the
# assumed lock and atomics of shared state (SPEC-v3 §10.12)
for src in tests/cases/poly_generic_fun.clvr tests/cases/eff_extern_models.clvr tests/cases/adt_result.clvr \
    tests/cases/shared_locked.clvr tests/cases/shared_atomic.clvr; do
  name=$(basename "$src" .clvr)
  "$CLEVER" trust "$src" --no-env > "$OUT/$name.trust.txt"
  golden "$name.trust.txt" "$OUT/$name.trust.txt"
  n=$((n + 1))
done
[[ $update == 1 ]] && { echo "updated $n golden reports"; exit 0; }
for name in shared_locked shared_atomic; do
  grep -q "shared state  *[0-9]* locked members, [0-9]* atomic operations" "$OUT/$name.trust.txt" \
    || { echo "$name: no 'assumed shared state' row in its trust report"; bad=1; }
done
echo "golden trust reports: $n compared"

# what the build uses (SPEC-v3 §6.1): a std import adds no rows for std code the program does
# not reach, and a function block names the file that declares the function
# (no goldens: the Flow rows of these reports count all of std, which other changes move)
R=tests/trust/reach
"$CLEVER" trust $R/std_monoid.clvr --no-env > "$OUT/std_monoid.trust.txt"
if grep -Eq "^assumed|^ +(laws|extern contracts|capability refinements) |^function " "$OUT/std_monoid.trust.txt"; then
  echo "std_monoid: the report lists std code the program does not use:"; cat "$OUT/std_monoid.trust.txt"; bad=1
fi
"$CLEVER" trust $R/std_base64.clvr --no-env > "$OUT/std_base64.trust.txt"
for want in "function base64Encode  (lib/std/src/base64/base64.clvr:" "function strIsUtf8  (Clever/Prelude/text.clvr:"; do
  grep -Fq "$want" "$OUT/std_base64.trust.txt" || { echo "std_base64: no '$want' in its trust report"; bad=1; }
done
if grep -Eq "^function .*\($R/std_base64.clvr:" "$OUT/std_base64.trust.txt" \
   || grep -Eq "^ +(extern contracts|capability refinements) " "$OUT/std_base64.trust.txt"; then
  echo "std_base64: std functions labelled with the program's file, or unused externs listed:"
  grep -E "^function|extern|capab" "$OUT/std_base64.trust.txt"; bad=1
fi
"$CLEVER" trust $R/own_decls.clvr --no-env --json > "$OUT/own_decls.trust.json"
for law in 'Eq.reflexive<P>' 'Eq.lawful<P>' 'Size.nonneg<P>' 'helper_half' 'helper.ensures.0'; do
  grep -Fq "\"name\": \"$law\"" "$OUT/own_decls.trust.json" \
    || { echo "own_decls: law $law missing from its trust report"; bad=1; }
done
for fn in 'Show.show<P>' 'helper'; do
  grep -F -A1 "\"name\": \"$fn\"," "$OUT/own_decls.trust.json" | grep -Fq "\"file\": \"$R/own_decls.clvr\"" \
    || { echo "own_decls: no block for $fn under $R/own_decls.clvr"; bad=1; }
done
echo "reachability: std_monoid lists no std code, std_base64 names std's and the prelude's files, own_decls keeps the program's own laws and blocks"

# environment rows
"$CLEVER" wasm lib/crypto/src/hash/sha256.clvr -o "$OUT/env.wasm" --trust-report "$OUT/env.txt" 2> "$OUT/env.log"
want_size=$(python3 tests/trust/wasm_code_size.py "$OUT/env.wasm")
grep -q "^size  *wasm code section  *$want_size B$" "$OUT/env.txt" \
  || { echo "size row: expected $want_size B (tests/trust/wasm_code_size.py)"; grep '^size' "$OUT/env.txt" || true; bad=1; }
if command -v sha256sum >/dev/null; then h=$(sha256sum "$CLEVER" | cut -d' ' -f1)
else h=$(shasum -a 256 "$CLEVER" | cut -d' ' -f1); fi
grep -q "compiler  *sha256:$h\$" "$OUT/env.txt" \
  || { echo "compiler row: expected sha256:$h"; bad=1; }
grep -q "clang/LLVM .*sha256:[0-9a-f]\{64\}" "$OUT/env.txt" \
  || { echo "clang/LLVM row without an identity"; bad=1; }
echo "environment rows: size, compiler and clang identities checked"

# every named lemma exists (and is a theorem of the audited namespace)
{ echo "import Clever.Flow.LegalizeProofs"
  grep -o 'some "Legalize.Proofs\.[A-Za-z0-9_]*"' Clever/Trust/Legalize.lean | sort -u \
    | sed -E 's/some "(.*)"/#check @Clever.Flow.\1/'; } > "$OUT/lemmas.lean"
lake env lean "$OUT/lemmas.lean" > "$OUT/lemmas.log" 2>&1 \
  || { echo "a lemma named by Clever/Trust/Legalize.lean does not exist:"; cat "$OUT/lemmas.log"; bad=1; }
echo "legalization lemmas: $(grep -c '^#check' "$OUT/lemmas.lean") names resolved"

# @budget (SPEC-v3 §6.7): over budget fails, within budget passes, on c and wasm; the
# measured wasm size is the code section tests/trust/wasm_code_size.py reads
for t in c wasm; do
  ext=$t; [[ $t == wasm ]] && ext=wasm
  set +e
  "$CLEVER" $t tests/trust/budget/small.clvr -o "$OUT/budget_small.$ext" > /dev/null 2> "$OUT/budget_small.$t.log"
  c1=$?
  "$CLEVER" $t tests/trust/budget/ample.clvr -o "$OUT/budget_ample.$ext" > /dev/null 2> "$OUT/budget_ample.$t.log"
  c2=$?
  set -e
  [[ $c1 == 1 ]] && grep -q "exceeds the budget of 16 B" "$OUT/budget_small.$t.log" \
    || { echo "@budget on $t: an over-budget build must fail (exit $c1)"; cat "$OUT/budget_small.$t.log"; bad=1; }
  [[ $c2 == 0 ]] || { echo "@budget on $t: a build within budget must pass (exit $c2)"; cat "$OUT/budget_ample.$t.log"; bad=1; }
done
want_size=$(python3 tests/trust/wasm_code_size.py "$OUT/budget_ample.wasm")
grep -q "^code size $want_size B (wasm code section)" "$OUT/budget_ample.wasm.log" \
  || { echo "@budget: measured wasm size differs from $want_size B"; bad=1; }
echo "budget: enforced on c and wasm"

tests/trust/hash/check.sh || bad=1
exit $bad
