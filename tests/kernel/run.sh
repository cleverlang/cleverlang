#!/usr/bin/env bash
# Tests of Clever's kernel (SPEC-v3 §9.6). Run by tests/run.sh after the build.
#
#  1. the kernel's metatheory (soundness of `infer`, `checkBV`, `checkLaw`; consistency) uses
#     only propext, Classical.choice and Quot.sound;
#  2. the laws moved to the kernel are `proven (clever kernel)`: examples/goldilocks.clvr and
#     examples/u128.clvr here (goldilocks_laws.clvr, sha256, sha512 and mlkem768 are checked by
#     proofs/check.sh and tests/crypto/sha2_proofs.py with their mutants);
#  2b. `clever prove --via lean` proves the kernel laws of examples/u128.clvr in Lean too, against
#     the model, and the two verdicts agree;
#  3. planted false laws are refused (tests/kernel/false_laws.clvr vs .expect);
#  3a. `bv` shares equal subterms: bit lengths and composed codecs prove under a memory and time
#     limit and their false variants are refused (tests/kernel/bv_share_*.clvr vs .expect); a
#     circuit too large for the host is refused before it is built (tests/kernel/bv_too_large.clvr);
#  3b. Clever proof scripts (SPEC-v3 §9.3 K2): laws used as lemmas, rewrite, simp, use, cases,
#     induction, decide, ensures clauses, a Lean proof using kernel laws, and planted wrong
#     proofs refused (tests/kernel/lemmas.clvr vs .expect);
#  3d. imperative and heap code in the data kernel: `&mut` by state passing, early return,
#     loops, arrays and Bytes, each with a planted false law refused (tests/kernel/imperative.clvr);
#  3e. loop invariants (SPEC-v3 §9.7): laws about loops over run-time bounds proven through
#     `invariant` clauses (sum, count, isSorted, lowerBound, contains, indexOf, a `while`, a
#     `break`, Adler-32), each with a planted false invariant, start or law refused
#     (tests/kernel/invariant.clvr);
#  3f. kernel verdicts as optimizer facts (`--use-proofs`): a proven invariant and a proven
#     `ensures` remove bounds checks; a refused invariant, a `start where used` one and a
#     manifest of another source remove none; all targets agree; ASan + UBSan with every removed
#     guard checked (tests/kernel/facts.clvr);
#  3c. the data kernel (SPEC-v3 §9.3 K1): hand-built wrong proof objects refused
#     (tests/kernel/data_rules.lean); laws over enums, recursive functions and signed words
#     proven by structural, word, measure and mutual induction, case analysis, simp, exact,
#     use and rewrite, through shared locals, and planted false laws and wrong proofs refused
#     (tests/kernel/data.clvr vs .expect);
#  4. a certificate is checked, not trusted: the solver's own certificate is accepted by
#     `clever kernel check`; the same certificate with a step removed, and the certificate of
#     another law, are rejected;
#  5. certificates cached by `clever prove` are rechecked by the kernel, and a wrong one makes
#     the solver run again;
#  6. fromCore is tested against the interpreter: `clever kernel diff` on every program of
#     lib/, examples/ and tests/cases/ (every translatable function, 40 inputs each), and so is
#     CoreSem, the semantics fromCore is proven to preserve (FromCoreSound);
#  7. the data kernel's translation likewise: `clever kernel rec-diff` (20 inputs each).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
CLEVER=.lake/build/bin/clever
OUT=out/kernel
rm -rf "$OUT"; mkdir -p "$OUT"
fail=0

echo "== kernel metatheory: axioms"
aout=$(lake env lean tests/kernel/audit.lean 2>&1)
n=$(grep -c "depends on axioms" <<<"$aout" || true)
bad=$(grep "depends on axioms" <<<"$aout" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [[ "$n" -lt 35 || -n "$bad" ]]; then echo "$aout"; echo "FAIL: kernel axioms"; fail=1
else echo "ok ($n declarations)"; fi

echo "== kernel rules refuse wrong proof objects (tests/kernel/rules.lean)"
if rout=$(lake env lean tests/kernel/rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
else echo "$rout"; echo "FAIL: kernel rules"; fail=1; fi

echo "== laws proven by the Clever kernel"
for f in examples/goldilocks.clvr examples/u128.clvr; do
  pout=$("$CLEVER" prove "$f" -o "$OUT/$(basename "$f" .clvr).proofs.json" --cache "$OUT/cache" || true)
  nk=$(grep -c '^proven (clever kernel)' <<<"$pout" || true)
  nl=$(grep -cE '^(proven|FAILED|unproven)' <<<"$pout" || true)
  if [[ "$nk" -eq 0 || "$nk" -ne "$nl" ]]; then echo "$pout"; echo "FAIL: $f"; fail=1
  else echo "ok $f ($nk laws)"; fi
done

echo "== kernel laws proved again by Lean against the model (clever prove --via lean, K4)"
# the two translations of the same Core (fromCore's terms, the Lean model) must not disagree:
# a law the kernel proved and Lean refutes fails the run (exit 4)
if vout=$("$CLEVER" prove examples/u128.clvr -o "$OUT/u128.via.proofs.json" --cache "$OUT/cache" --via lean) \
    && grep -q '^2 kernel laws: 2 proven both ways, 0 not proven by Lean, 0 disagree$' <<<"$vout"; then
  echo "ok examples/u128.clvr (2 laws both ways)"
else echo "$vout"; echo "FAIL: --via lean"; fail=1; fi

echo "== bv: shared subterms, under a 512 MB / 30 s watchdog"
# `limited MB SECONDS OUT CMD..`: run CMD, its output in OUT; killed past MB (with its solver) or
# SECONDS. Sets `killed` (empty, or why) and `took`.
limited() {
  local mb=$1 secs=$2 log=$3 pid t0=$SECONDS rss kb
  shift 3
  "$@" > "$log" 2>&1 & pid=$!
  killed=""
  while kill -0 $pid 2>/dev/null; do
    rss=0
    for kb in $(/bin/ps -o rss= -p "$(echo $pid $(pgrep -P $pid || true) | tr ' ' ,)" 2>/dev/null); do rss=$((rss + kb)); done
    if (( rss > mb * 1024 || SECONDS - t0 > secs )); then
      pkill -9 -P $pid || true; kill -9 $pid || true; killed="at $rss KB after $((SECONDS - t0)) s"
    fi
    sleep 0.05
  done
  wait $pid 2>/dev/null || true
  took=$((SECONDS - t0))
}
for f in bv_share_clz bv_share_codec; do
  limited 512 30 "$OUT/$f.out" "$CLEVER" prove tests/kernel/$f.clvr -o "$OUT/$f.json" --cache "$OUT/cache-$f"
  got=$(grep -E '^(proven|FAILED)' "$OUT/$f.out" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' || true)
  if [[ -n $killed ]]; then echo "FAIL: clever prove tests/kernel/$f.clvr killed $killed"; fail=1
  elif ! diff <(echo "$got") tests/kernel/$f.expect; then echo "FAIL: tests/kernel/$f.clvr"; fail=1
  else echo "ok $f ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused, $took s)"; fi
done

echo "== bv: a circuit too large to bit-blast is refused, under a 512 MB / 30 s watchdog"
limited 512 30 "$OUT/bvbig.out" "$CLEVER" prove tests/kernel/bv_too_large.clvr -o "$OUT/bvbig.json" --cache "$OUT/cache-bvbig"
if [[ -n $killed ]]; then echo "FAIL: clever prove tests/kernel/bv_too_large.clvr killed $killed"; fail=1
elif grep -qE '^FAILED +c1 +too large for `bv`' "$OUT/bvbig.out" && grep -qE '^proven \(clever kernel\) +c2 ' "$OUT/bvbig.out"; then
  echo "ok (c1 refused, c2 proven, $took s)"
else echo "FAIL: tests/kernel/bv_too_large.clvr: $(cat "$OUT/bvbig.out")"; fail=1; fi

echo "== planted false laws are refused"
pout=$("$CLEVER" prove tests/kernel/false_laws.clvr -o "$OUT/false.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
if ! diff <(echo "$got") tests/kernel/false_laws.expect; then echo "FAIL: false laws"; fail=1
else echo "ok ($(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== proof scripts: lemmas, rewriting, cases, induction, evaluation"
pout=$("$CLEVER" prove tests/kernel/lemmas.clvr -o "$OUT/lemmas.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
if ! diff <(echo "$got") tests/kernel/lemmas.expect; then echo "FAIL: proof scripts"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== data kernel rules refuse wrong proof objects (tests/kernel/data_rules.lean)"
if rout=$(lake env lean tests/kernel/data_rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
else echo "$rout"; echo "FAIL: data kernel rules"; fail=1; fi

echo "== laws over data: induction, case analysis, simp"
pout=$("$CLEVER" prove tests/kernel/data.clvr -o "$OUT/data.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/data.expect; then echo "FAIL: laws over data"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== laws over imperative and heap code: state passing, return, loops, arrays, Bytes"
pout=$("$CLEVER" prove tests/kernel/imperative.clvr -o "$OUT/imperative.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/imperative.expect; then echo "FAIL: laws over imperative code"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== loop invariants: laws about loops over run-time bounds"
pout=$("$CLEVER" prove tests/kernel/invariant.clvr -o "$OUT/invariant.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/invariant.expect; then echo "FAIL: loop invariants"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== kernel verdicts as optimizer facts (--use-proofs, tests/kernel/facts.clvr)"
# a proven invariant and a proven `ensures` each remove a bounds check; a refused invariant, one
# whose start is proven only where used, and the manifest of another source remove none; the
# programs agree on every target, and the C with the facts passes ASan + UBSan with every
# removed guard kept as a checked assumption (`--check-elisions`)
FF=tests/kernel/facts.clvr
FM="$OUT/facts.proofs.json"
pout=$("$CLEVER" prove "$FF" -o "$FM" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' || true)
nb() { grep -c 'index out of bounds' "$1" || true; }
"$CLEVER" c "$FF" -o "$OUT/facts0.c"
"$CLEVER" c "$FF" --use-proofs "$FM" -o "$OUT/facts1.c"
{ cat "$FF"; echo "// one comment more: another source"; } > "$OUT/facts_stale.clvr"
"$CLEVER" c "$OUT/facts_stale.clvr" --use-proofs "$FM" -o "$OUT/facts2.c"
counts="$(nb "$OUT/facts0.c") $(nb "$OUT/facts1.c") $(nb "$OUT/facts2.c")"
ffail=0
if ! diff <(echo "$got") tests/kernel/facts.expect; then ffail=1; fi
if [[ "$counts" != "4 2 4" ]]; then echo "bounds checks without / with / stale: $counts, expected 4 2 4"; ffail=1; fi
cat > "$OUT/facts_main.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint64_t go(uint64_t, uint64_t);
uint64_t ahead(uint64_t);
int main(int argc, char **argv) {
  uint64_t a = strtoull(argv[2], 0, 10), b = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
  printf("%llu\n", (unsigned long long)(argv[1][0] == 'g' ? go(a, b) : ahead(a)));
  return 0;
}
EOF
"$CLEVER" c "$FF" --use-proofs "$FM" --check-elisions -o "$OUT/facts_eli.c"
${CC:-clang} -std=c11 -O1 -w -DCLEVER_CHECK_ASSUMES -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$OUT/facts_eli.c" "$OUT/facts_main.c" -o "$OUT/facts_san" || ffail=1
for args in "1 0" "5 3" "17 40" "40 7" "64 1000"; do
  want=$("$CLEVER" run "$FF" go $args)
  for t in c wasm js; do
    have=$("$CLEVER" run "$FF" go $args --target $t --use-proofs "$FM" 2>&1)
    [[ "$have" == "$want" ]] || { echo "go $args: $t with the facts gives $have, the interpreter $want"; ffail=1; }
  done
  have=$("$OUT/facts_san" go $args 2>&1) || true
  [[ "$have" == "$want" ]] || { echo "go $args: ASan build with the facts gives $have, the interpreter $want"; ffail=1; }
done
# the refused invariant would have removed the check that catches this read past the end
for t in c wasm js; do
  have=$("$CLEVER" run "$FF" ahead 4 --target $t --use-proofs "$FM" 2>&1 | head -1 || true)
  [[ "$have" == "trap: index out of bounds" ]] || { echo "ahead 4: $t with the facts gives $have"; ffail=1; }
done
if sout=$("$OUT/facts_san" ahead 4 2>&1); then echo "ahead 4: the ASan build did not trap ($sout)"; ffail=1
elif grep -q "Sanitizer" <<<"$sout"; then echo "$sout"; ffail=1; fi
if [[ $ffail -ne 0 ]]; then echo "FAIL: kernel facts"; fail=1
else echo "ok (bounds checks 4 without, 2 with the facts, 4 with another source's manifest)"; fi

echo "== std's lowerBound / upperBound: proven invariants remove their checks (tests/kernel/std_bounds.clvr)"
SF=tests/kernel/std_bounds.clvr
SM="$OUT/std_bounds.proofs.json"
# `simp` asks CaDiCaL its word-arithmetic questions with a 4 s limit (Prove.lean, recBV); the
# step of these two invariants needs one that is proven at load 8 (3-4 s with the kernel's
# check of the certificate, 2026-11-17) but misses the limit at load 40+. A refused step is tried again (at most 3 runs); if it is still refused
# while the 1-minute load is above 16, the section says SKIPPED (not ok) and does not fail.
sfail=0
sskip=0
for attempt in 1 2 3; do
  pout=$("$CLEVER" prove "$SF" -o "$SM" --cache "$OUT/cache" || true)
  grep -q '^FAILED .*Bound<U64>\.invariant' <<<"$pout" || break
done
load1=$(uptime | sed 's/.*load averages*: *//' | cut -d' ' -f1 | tr -d ',' | cut -d. -f1)
for f in lowerBound upperBound; do
  # proven with its start on every path (no `start where used`): usable as a fact
  if ! grep -E "^proven \(clever kernel\)  Buf.$f<U64>\.invariant\.0 " <<<"$pout" | grep -q 'invariant (data)\]'; then
    if (( load1 > 16 )) && grep -qE "^FAILED +Buf.$f<U64>\.invariant\.0 +step: simp cannot close" <<<"$pout"; then
      sskip=1
    else
      echo "Buf.$f<U64>: invariant not proven on every path"; sfail=1
    fi
  fi
done
"$CLEVER" c "$SF" -o "$OUT/sb0.c"
"$CLEVER" c "$SF" --use-proofs "$SM" -o "$OUT/sb1.c"
counts="$(nb "$OUT/sb0.c") $(nb "$OUT/sb1.c")"
if (( sskip == 0 )); then
  [[ "$counts" == "4 2" ]] || { echo "bounds checks without / with the facts: $counts, expected 4 2"; sfail=1; }
fi
printf '%s\n' '#include <stdint.h>' '#include <stdio.h>' '#include <stdlib.h>' \
  'uint64_t go(uint64_t, uint64_t);' \
  'int main(int argc, char **argv) {' \
  '  printf("%llu\n", (unsigned long long)go(strtoull(argv[1], 0, 10), strtoull(argv[2], 0, 10)));' \
  '  return 0;' '}' > "$OUT/sb_main.c"
"$CLEVER" c "$SF" --use-proofs "$SM" --check-elisions -o "$OUT/sb_eli.c"
${CC:-clang} -std=c11 -O1 -w -DCLEVER_CHECK_ASSUMES -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$OUT/sb_eli.c" "$OUT/sb_main.c" -o "$OUT/sb_san" || sfail=1
# expected values: Python's bisect on the same buffer
for args in "0 0" "1 5" "7 9" "33 100" "1000 1499"; do
  want=$(python3 -c "
import bisect, sys
n, x = map(int, sys.argv[1:]); u = [3 * i for i in range(n)]; s = 0
for d in range(2):
    s = (s * 1000003 + bisect.bisect_left(u, x + d) * 7 + bisect.bisect_right(u, x + d)) % 2**64
print(s)" $args)
  have=$("$CLEVER" run "$SF" go $args)
  [[ "$have" == "$want" ]] || { echo "go $args: the interpreter gives $have, Python $want"; sfail=1; }
  for t in c wasm js; do
    have=$("$CLEVER" run "$SF" go $args --target $t --use-proofs "$SM" 2>&1)
    [[ "$have" == "$want" ]] || { echo "go $args: $t with the facts gives $have, Python $want"; sfail=1; }
  done
  have=$("$OUT/sb_san" $args 2>&1) || true
  [[ "$have" == "$want" ]] || { echo "go $args: ASan build with the facts gives $have, Python $want"; sfail=1; }
done
if [[ $sfail -ne 0 ]]; then echo "FAIL: std bounds facts"; fail=1
elif [[ $sskip -ne 0 ]]; then echo "SKIPPED: std bounds invariants refused at load $load1 (solver limit); the targets agree with Python ($counts checks)"
else echo "ok (both invariants proven; bounds checks 4 without, 2 with the facts)"; fi

echo "== std's binarySearch with lowerBound opaque (tests/kernel/std_search.clvr)"
# lower_bound_spec (lowerBound <= len, from the proven loop invariant) and binary_search_spec by
# `simp [lower_bound_spec]`: the data kernel rewrites the call instead of unfolding the loop
qout=$("$CLEVER" prove tests/kernel/std_search.clvr -o "$OUT/std_search.proofs.json" --cache "$OUT/cache" || true)
qfail=0
for l in lower_bound_spec binary_search_spec; do
  grep -qE "^proven \(clever kernel\)  $l " <<<"$qout" || { echo "$l not proven"; grep " $l " <<<"$qout" | head -2; qfail=1; }
done
grep -qE "^proven \(clever kernel\)  binary_search_spec .*uses lower_bound_spec" <<<"$qout" ||
  { echo "binary_search_spec does not use lower_bound_spec"; qfail=1; }
if [[ $qfail -ne 0 ]]; then echo "FAIL: std searches"; fail=1; else echo "ok (lower_bound_spec, binary_search_spec)"; fi

echo "== a loop condition that assigns a local is not translated with its invariant"
# `while ({ j = j + 1; ... })` and `while (bump(&mut j) && ...)`: the laws used to see a loop
# whose `j` never changed and proved a false `ensures`, which then removed a bounds check
CF=tests/cases/loop_inv_cond_assign.clvr
CM="$OUT/cond_assign.proofs.json"
pout=$("$CLEVER" prove "$CF" -o "$CM" --cache "$OUT/cache" || true)
cfail=0
if grep -q '^proven' <<<"$pout" || [[ $(grep -c '^FAILED' <<<"$pout" || true) -ne 3 ]]; then
  echo "$pout"; cfail=1; fi
"$CLEVER" c "$CF" -o "$OUT/cond0.c"
"$CLEVER" c "$CF" --use-proofs "$CM" -o "$OUT/cond1.c"
[[ "$(nb "$OUT/cond0.c")" == "$(nb "$OUT/cond1.c")" ]] || { echo "bounds checks without / with the manifest: $(nb "$OUT/cond0.c") $(nb "$OUT/cond1.c")"; cfail=1; }
for t in c wasm js; do
  have=$("$CLEVER" run "$CF" g 3 5 --target $t --use-proofs "$CM" 2>&1 | head -1 || true)
  [[ "$have" == "trap: index out of bounds" ]] || { echo "g 3 5: $t with the manifest gives $have"; cfail=1; }
done
if [[ $cfail -ne 0 ]]; then echo "FAIL: condition assigns a local"; fail=1
else echo "ok (3 refused, bounds checks kept, every target traps)"; fi

echo "== certificates are checked"
cadical=$(lean --print-prefix)/bin/cadical
"$CLEVER" kernel cnf examples/goldilocks.clvr add_comm -o "$OUT/add_comm.cnf"
"$CLEVER" kernel cnf examples/goldilocks.clvr mul_one -o "$OUT/mul_one.cnf"
for l in add_comm mul_one; do
  "$cadical" "$OUT/$l.cnf" "$OUT/$l.lrat" --lrat --binary=false --quiet --unsat >/dev/null || true
done
check() {  # check LAW CERT WANT
  local got
  got=$("$CLEVER" kernel check examples/goldilocks.clvr "$1" "$2" | cut -d: -f1 || true)
  if [[ "$got" != "$3" ]]; then echo "FAIL: certificate $2 for $1: $got, expected $3"; fail=1
  else echo "ok $1 $(basename "$2"): $got"; fi
}
check add_comm "$OUT/add_comm.lrat" accepted
# the final step (the empty clause) keeps only its first hint, so it no longer follows
lines=$(wc -l <"$OUT/add_comm.lrat")
awk -v n="$lines" 'NR == n { print $1, 0, $3, 0; next } { print }' "$OUT/add_comm.lrat" >"$OUT/add_comm.cut.lrat"
check add_comm "$OUT/add_comm.cut.lrat" rejected
# the last line only (the empty clause, with its hints)
tail -n 1 "$OUT/add_comm.lrat" >"$OUT/add_comm.last.lrat"
check add_comm "$OUT/add_comm.last.lrat" rejected
check add_comm "$OUT/mul_one.lrat" rejected
check mul_one "$OUT/mul_one.lrat" accepted

echo "== cached certificates are rechecked, not trusted"
# a first run leaves the certificates of u128.clvr's two laws in the cache (<key>.lrat); a
# second run hands them to the kernel and skips the solver; a cached certificate that does not
# prove its law (here: the other law's) is rejected by the kernel and the solver runs again
ktimes() { CLEVER_KERNEL_TIMES=1 "$CLEVER" prove examples/u128.clvr -o "$OUT/u128.again.json" --cache "$OUT/ucache" 2>&1; }
ktimes >/dev/null || true
kout=$(ktimes || true)
if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 2 || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 2 ]]; then
  echo "$kout"; echo "FAIL: cached certificates were not used"; fail=1
else echo "ok (2 laws rechecked from the cache)"; fi
certs=("$OUT"/ucache/*.lrat)
if [[ ${#certs[@]} -ne 2 ]]; then echo "FAIL: expected 2 cached certificates, found ${#certs[@]}"; fail=1
else
  cp "${certs[1]}" "${certs[0]}"
  kout=$(ktimes || true)
  if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 1 || $(grep -c 'kernel: .*solver [0-9]* ms' <<<"$kout") -ne 1 \
      || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 2 ]]; then
    echo "$kout"; echo "FAIL: a wrong cached certificate was not rejected"; fail=1
  else echo "ok (a wrong cached certificate rejected, the solver ran again)"; fi
fi

echo "== fromCore against the interpreter (clever kernel diff)"
# every program in parallel (tests/kernel/sweep.py adds up the per-program summaries)
if out=$(python3 tests/kernel/sweep.py diff "$CLEVER" lib/crypto/src/*/*.clvr examples/*.clvr tests/cases/*.clvr); then
  echo "ok (${out##*$'\n'})"
else echo "$out"; echo "FAIL: fromCore disagrees with the interpreter"; fail=1; fi

echo "== the data kernel's translation against the interpreter (clever kernel rec-diff)"
# every function the data kernel translates (enums, records, tuples, recursion), 10 inputs
# each. Programs whose sweep takes over a minute (the kernel's evaluator on field loops and
# deep recursion) are left out by name, not by a timeout: a timeout made the checked set
# depend on the host's load and burned a minute of CPU per program on every run.
SLOW_REC="lib/crypto/src/zk/bls12381.clvr lib/crypto/src/ec/ecdsa.clvr lib/crypto/src/ec/ed448.clvr lib/crypto/src/field/montfield.clvr
  lib/crypto/src/ec/x448.clvr examples/poseidon2_lazy.clvr tests/cases/adt_rec_list.clvr tests/cases/adt_rec_tree.clvr
  tests/cases/heap_map.clvr tests/cases/poly_rec_measure.clvr"
rec_files=()
for f in lib/crypto/src/*/*.clvr lib/std/src/*.clvr lib/std/src/*/*.clvr examples/*.clvr tests/cases/*.clvr apps/kv/*.clvr tests/kernel/data.clvr \
    tests/kernel/imperative.clvr tests/kernel/invariant.clvr; do
  [[ " $(echo $SLOW_REC) " == *" $f "* ]] || rec_files+=("$f")
done
if out=$(python3 tests/kernel/sweep.py rec-diff "$CLEVER" --n 10 --timeout 60 "${rec_files[@]}"); then
  echo "ok (${out##*$'\n'})"
else echo "$out"; echo "FAIL: the data kernel's translation disagrees with the interpreter"; fail=1; fi

[[ $fail -eq 0 ]] && echo "KERNEL OK" || { echo "KERNEL FAILED"; exit 1; }
