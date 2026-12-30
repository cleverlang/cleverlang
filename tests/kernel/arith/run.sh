#!/usr/bin/env bash
# The verified arithmetic rules (ARITH_KERNEL_RECEIPTS.md). Run by tests/kernel/run.sh.
#
#  1. axioms: the `nlinarith` checker, the extended `linear` translation and the Flow fact
#     lemmas use only propext, Classical.choice and Quot.sound (audit.lean);
#  2. laws: div/mod with variable divisors, products (`nlinarith`, also tried by `linear`)
#     and the `bv <-> linear` bridge are proven, and the planted false laws are refused
#     (laws.clvr vs laws.expect);
#  3. strict no-abort: the 2D tensor, ring buffer, page split, alignment and mask fixtures
#     compile with `--require-noabort` and no check left (strict_arith.clvr);
#  4. every mutant with one guard dropped keeps a check (strict_arith_neg.clvr);
#  5. the removed guards hold at run time: C built with `--check-elisions` under ASan + UBSan,
#     swept over edge-case inputs against a reference (driver.c).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../../.."
CLEVER=.lake/build/bin/clever
D=tests/kernel/arith
OUT=${1:-out/kernel-arith}
rm -rf "$OUT"; mkdir -p "$OUT"
fail=0

echo "== arithmetic rules: axioms"
aout=$(lake env lean "$D/audit.lean" 2>&1)
n=$(grep -c "axioms" <<<"$aout" || true)
bad=$(grep "depends on axioms" <<<"$aout" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [[ "$n" -lt 32 || -n "$bad" ]] || grep -q "error" <<<"$aout"; then
  echo "$aout"; echo "FAIL: arithmetic axioms"; fail=1
else echo "ok ($n declarations)"; fi

echo "== arithmetic laws (laws.clvr)"
pout=$("$CLEVER" prove "$D/laws.clvr" -o "$OUT/laws.json" --cache "$OUT/cache" 2>&1 || true)
got=$(awk '/^proven/{print "proven", $4} /^FAILED/{print "FAILED", $2}' <<<"$pout")
if diff <(echo "$got") "$D/laws.expect"; then
  echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"
else echo "$pout"; echo "FAIL: arithmetic laws"; fail=1; fi

echo "== strict no-abort (strict_arith.clvr)"
if "$CLEVER" c "$D/strict_arith.clvr" --require-noabort -o "$OUT/strict.c" &&
    cout=$("$CLEVER" checks "$D/strict_arith.clvr" 2>&1) && grep -q '^total: 0 sites' <<<"$cout"; then
  echo "ok (0 check sites)"
else echo "${cout:-}"; echo "FAIL: strict arithmetic fixtures"; fail=1; fi

echo "== mutants keep their checks (strict_arith_neg.clvr)"
nout=$("$CLEVER" c "$D/strict_arith_neg.clvr" --require-noabort -o "$OUT/neg.c" 2>&1 || true)
nfn=$(grep -c '^export fun' "$D/strict_arith_neg.clvr")
nfail=$(grep -c ': FAILED (sites' <<<"$nout" || true)
if [[ "$nfail" -eq "$nfn" ]]; then echo "ok ($nfail of $nfn mutants keep a check)"
else echo "$nout"; echo "FAIL: $nfail of $nfn mutants keep a check"; fail=1; fi

echo "== removed guards checked at run time (ASan + UBSan, --check-elisions)"
"$CLEVER" c "$D/strict_arith.clvr" --check-elisions -o "$OUT/strict_eli.c"
if ${CC:-clang} -std=c11 -O1 -w -DCLEVER_CHECK_ASSUMES -fsanitize=address,undefined \
    -fno-sanitize-recover=all "$OUT/strict_eli.c" "$D/driver.c" -o "$OUT/strict_san" &&
    sout=$("$OUT/strict_san" 2>&1); then
  echo "ok ($sout; $(grep -c 'elided' "$OUT/strict_eli.c") elided guards checked)"
else echo "${sout:-}"; echo "FAIL: run-time sweep"; fail=1; fi

exit $fail
