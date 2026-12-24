#!/usr/bin/env bash
# ac_rfl, tauto, by_contra, the built-in simp rules and counterexample shrinking
# (Clever/Kernel/AC.lean, Tauto.lean, Simp.lean; Clever/Proof/Tactic/Shrink.lean):
#
#  1. the soundness theorems of the four rules, and the kernel's, use only propext,
#     Classical.choice and Quot.sound;
#  2. hand-built proof objects: the kernel accepts the right ones and refuses every wrong one
#     (tests/kernel/ac_tauto_rules.lean);
#  3. `clever prove` proves every law of tests/kernel/ac_tauto.clvr with the new tactics, and
#     refuses every planted false law and wrong proof (vs ac_tauto.expect);
#  4. `clever laws --cex` shrinks counterexamples to the least inputs (each one checked by
#     evaluation) and shows the solver's beside them; `--no-shrink` keeps the solver's.
set -euo pipefail
export PATH="/usr/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/kernel_ac_tauto
rm -rf "$OUT"; mkdir -p "$OUT"
fail=0

echo "== axioms of the ac / tauto / contra / simp rules"
cat >"$OUT/audit.lean" <<'LEAN'
import Clever.Kernel.Kernel
#print axioms Clever.Kernel.checkAC_sound
#print axioms Clever.Kernel.val_canon
#print axioms Clever.Kernel.checkTauto_sound
#print axioms Clever.Kernel.tautAll_sound
#print axioms Clever.Kernel.contra_valid
#print axioms Clever.Kernel.simp_valid
#print axioms Clever.Kernel.den_simpNorm
#print axioms Clever.Kernel.inferP_sound
#print axioms Clever.Kernel.derives_valid
#print axioms Clever.Kernel.checkLaw_sound
#print axioms Clever.Kernel.checkLaws_sound
#print axioms Clever.Kernel.consistent_kernel
LEAN
aout=$(lake env lean "$OUT/audit.lean" 2>&1)
n=$(grep -c "depends on axioms" <<<"$aout" || true)
bad=$(grep "depends on axioms" <<<"$aout" | sed 's/.*axioms: \[//; s/\]//' | tr ',' '\n' | tr -d ' ' |
  grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [[ $n == 12 && -z "$bad" ]] && ! grep -qE "sorryAx|error" <<<"$aout"; then
  echo "ok ($n theorems, only propext, Classical.choice, Quot.sound)"
else echo "FAIL: axiom audit"; echo "$aout"; fail=1; fi

echo "== hand-built proof objects (tests/kernel/ac_tauto_rules.lean)"
if rout=$(lake env lean tests/kernel/ac_tauto_rules.lean 2>&1) && [[ -z "$rout" ]]; then
  echo "ok ($(grep -c '^#guard' tests/kernel/ac_tauto_rules.lean) guards)"
else echo "FAIL: tests/kernel/ac_tauto_rules.lean"; echo "$rout"; fail=1; fi

echo "== clever prove: ac_rfl, tauto, by_contra, simp, planted false laws"
pout=$("$CLEVER" prove tests/kernel/ac_tauto.clvr -o "$OUT/ac_tauto.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
if ! diff <(echo "$got") tests/kernel/ac_tauto.expect; then echo "FAIL: ac_tauto.clvr"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== clever laws --cex: shrunk counterexamples are the least, and genuine"
cout=$("$CLEVER" laws tests/laws/shrink.clvr --cex -n 200 --seed 1 || true)
want='bv FAIL law below: the claim is false at x = 1000 (
bv FAIL law le_pair: the claim is false at a = 1, b = 0 (
bv FAIL law mask: the claim is false at x = 256, y = 0 (
bv FAIL law triple: the claim traps at x = 6148914691236517206 (
bv FAIL law wrap: the claim is false at x = 21846 (
bv ok law fine: no counterexample ('
if diff <(echo "$want") <(grep '^bv' <<<"$cout" | sed 's/(.*/(/'); then
  echo "ok (5 counterexamples at their least inputs)"
else echo "FAIL: shrinking"; echo "$cout"; fail=1; fi
# genuine and least: each shrunk input fails, and the input just below it does not
# (the solver on a one-law file that pins the input, or excludes every input from it up)
check_at() {  # law-text expected(0 = holds, 1 = fails)
  printf '%s\n' "$1" >"$OUT/at.clvr"
  local o
  o=$("$CLEVER" laws "$OUT/at.clvr" --cex -n 1 --seed 1 --no-shrink 2>&1 || true)
  if grep -q '^bv FAIL' <<<"$o"; then r=1; else r=0; fi
  [[ $r == "$2" ]] || { echo "FAIL: \`$1\` expected $2"; fail=1; }
}
check_at 'law l(x: U64): x != 1000 || x < 1000' 1
check_at 'law l(x: U64): x >= 1000 || x < 1000' 0
check_at 'law l(x: U64): x != 6148914691236517206 || x * 3 >= x' 1
check_at 'law l(x: U64): x >= 6148914691236517206 || x * 3 >= x' 0
check_at 'law l(x: U16): x != 21846 || x == 0 || x *% 3 >= 3' 1
check_at 'law l(x: U16): x >= 21846 || x == 0 || x *% 3 >= 3' 0
check_at 'law l(x: U64, y: U64): x != 256 || y != 0 || (x & 0xFF00) == 0 || y > 7' 1
check_at 'law l(x: U64, y: U64): x >= 256 || (x & 0xFF00) == 0 || y > 7' 0
if [[ $fail == 0 ]]; then echo "ok (each least input fails, every smaller one holds)"; fi
nout=$("$CLEVER" laws tests/laws/shrink.clvr --cex -n 200 --seed 1 --no-shrink || true)
if grep '^bv FAIL' <<<"$nout" | grep -q 'shrunk'; then echo "FAIL: --no-shrink shrank"; fail=1
else echo "ok (--no-shrink reports the solver's inputs)"; fi

if [[ $fail == 0 ]]; then echo "KERNEL AC/TAUTO/CEX OK"; else echo "KERNEL AC/TAUTO/CEX FAILED"; exit 1; fi
