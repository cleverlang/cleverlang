#!/usr/bin/env bash
# `--use-proofs M` proves M again before it believes it (SPEC-v1 §11.4): a manifest somebody
# edited removes no check and proves nothing, on every command that takes one. `--no-verify`
# is the explicit way out, and a trust report then says `claimed`, never `proven`.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/proof-manifest
rm -rf "$OUT"; mkdir -p "$OUT"
bad=0
ok() { echo "ok   $*"; }
no() { echo "FAIL $*"; bad=1; }
F=tests/proof/forged_manifest.clvr
H=tests/proof/honest_manifest.clvr

rc=0; "$CLEVER" prove "$F" -o "$OUT/true.json" --cache "$OUT/cache" > "$OUT/prove.log" 2>&1 || rc=$?
[[ $rc == 4 ]] && grep -q '^FAILED  *pick\.ensures\.0' "$OUT/prove.log" || { no "the false law was not refused"; cat "$OUT/prove.log"; }
sed -E 's/"status": "failed"/"status": "proven (clever kernel)"/; s/"message": "[^"]*"/"message": ""/' "$OUT/true.json" > "$OUT/forged.json"
sed -E 's/"status": "failed"/"status": "proven"/' "$OUT/true.json" > "$OUT/forged2.json"
cmp -s "$OUT/true.json" "$OUT/forged.json" && no "forged.json was not edited"
"$CLEVER" prove "$H" -o "$OUT/honest.json" --cache "$OUT/cache" > "$OUT/honest.log" 2>&1 || { no "the honest law"; cat "$OUT/honest.log"; }

# every command refuses the forged manifest, says why, and writes no output
refuse() {  # refuse NAME CMD.. : CMD must fail and name the manifest
  local n=$1 rc=0; shift
  rm -f "$OUT/refused.out"
  "$CLEVER" "$@" > "$OUT/$n.log" 2>&1 || rc=$?
  if [[ $rc == 0 || -e "$OUT/refused.out" ]] || ! grep -q "the manifest does not match" "$OUT/$n.log"; then
    no "[$n] exit $rc:"; head -5 "$OUT/$n.log"
  else ok "[$n] forged manifest refused (exit $rc)"; fi
}
O=(-o "$OUT/refused.out")
for m in forged forged2; do
  U=(--use-proofs "$OUT/$m.json")
  refuse "$m-c" c "$F" "${U[@]}" "${O[@]}"
  refuse "$m-trust" trust "$F" "${U[@]}" --no-env
done
U=(--use-proofs "$OUT/forged.json")
refuse c-exe c "$F" --exe "${U[@]}" "${O[@]}"
refuse c-via-c c "$F" --exe --via-c "${U[@]}" "${O[@]}"
refuse c-llvm c "$F" --llvm "${U[@]}" "${O[@]}"
refuse c-natir c "$F" --natir "${U[@]}" "${O[@]}"
refuse wasm wasm "$F" "${U[@]}" "${O[@]}"
refuse wasm-direct wasm "$F" --direct "${U[@]}" "${O[@]}"
refuse wasm-c wasm-c "$F" "${U[@]}" "${O[@]}"
refuse js js "$F" "${U[@]}" "${O[@]}"
refuse wgsl wgsl "$F" "${U[@]}" "${O[@]}"
refuse metal metal "$F" --msl-source "${U[@]}" "${O[@]}"
refuse cuda cuda "$F" "${U[@]}" "${O[@]}"
refuse run run "$F" at 1 --target c "${U[@]}"
echo "at 1" > "$OUT/calls"
refuse run-calls run "$F" --calls "$OUT/calls" --target c "${U[@]}"
refuse report c "$F" "${U[@]}" "${O[@]}" --trust-report "$OUT/report.txt"

# an honest manifest passes the check and removes the bounds check; the later flag wins
sites() { grep -c '__builtin_trap()' "$1" || true; }
"$CLEVER" c "$H" -o "$OUT/h0.c"
"$CLEVER" c "$H" --use-proofs "$OUT/honest.json" -o "$OUT/h1.c"
[[ $(sites "$OUT/h1.c") -lt $(sites "$OUT/h0.c") ]] && ok "an honest manifest removes checks ($(sites "$OUT/h0.c") -> $(sites "$OUT/h1.c"))" \
  || no "an honest manifest removed no check"
"$CLEVER" trust "$H" --use-proofs "$OUT/honest.json" --no-env > "$OUT/honest.trust"
grep -Eq '^proven +laws' "$OUT/honest.trust" && grep -q '(re-verified)' "$OUT/honest.trust" \
  && ok "its laws are reported proven" || { no "honest trust report"; cat "$OUT/honest.trust"; }
refuse no-then-yes c "$F" "${U[@]}" --no-verify --verify "${O[@]}"

# --no-verify: believed, and the report does not call it proven
"$CLEVER" trust "$F" "${U[@]}" --no-verify --no-env > "$OUT/claimed.trust"
"$CLEVER" trust "$F" "${U[@]}" --no-verify --no-env --json > "$OUT/claimed.json"
if grep -Eq '^proven +(laws|removed)|checks every proof|\bproven laws' "$OUT/claimed.trust" \
   || ! grep -q 'claimed, not verified 1' "$OUT/claimed.trust" \
   || grep -q '"status": *"proven' "$OUT/claimed.json"; then
  no "--no-verify: the report calls a claimed law proven"; cat "$OUT/claimed.trust"
else ok "--no-verify: the law is reported as claimed, not verified"; fi

# `clever test` tests a law whatever the manifest beside the file says; --skip-proven believes it
printf 'law lie(x: U64): x < 5u64\n  proof by bv\n' > "$OUT/lie.clvr"
"$CLEVER" prove "$OUT/lie.clvr" -o "$OUT/lie.proofs.json" --cache "$OUT/cache" > /dev/null 2>&1 || true
sed -i.bak 's/"status": "failed"/"status": "proven"/' "$OUT/lie.proofs.json"
grep -q '"status": "proven"' "$OUT/lie.proofs.json" || no "lie.proofs.json was not edited"
rc=0; "$CLEVER" test "$OUT/lie.clvr" > "$OUT/lie.log" 2>&1 || rc=$?
[[ $rc == 4 ]] && ok "clever test finds the counterexample of a law forged as proven" || { no "clever test: exit $rc"; cat "$OUT/lie.log"; }
"$CLEVER" test "$OUT/lie.clvr" --skip-proven 2>&1 | grep -q '^skipped law lie' && ok "--skip-proven skips it, and says so" || no "--skip-proven"

# the program the forgery broke: an index out of bounds still traps
cat > "$OUT/main.c" <<'C'
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
uint64_t at(uint64_t);
int main(int argc, char **argv) { (void)argc; printf("%llu\n", (unsigned long long)at(strtoull(argv[1], 0, 10))); return 0; }
C
"$CLEVER" c "$F" -o "$OUT/plain.c"
${CC:-clang} -std=c11 -O2 -w "$OUT/plain.c" "$OUT/main.c" -o "$OUT/plain"
[[ $("$OUT/plain" 3) == 13 ]] || no "at(3)"
if ("$OUT/plain" 9) > /dev/null 2>&1; then no "at(9) did not trap"; else ok "at(9) traps"; fi

[[ $bad == 0 ]] && echo "PROOF MANIFESTS OK"
exit $bad
