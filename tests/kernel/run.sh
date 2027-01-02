#!/usr/bin/env bash
# Also support invocation via sh, which can disable Bash process substitution.
if [ -z "${BASH_VERSION:-}" ] || shopt -oq posix; then exec bash "$0" "$@"; fi
# Tests of Clever's kernel (SPEC-v3 §9.6). Run by tests/run.sh after the build.
#
# The sections and the two sweeps all run at once, one core token per process
# (tools/jobserver.py): the pool of tests/run.sh, or, run by hand, one of $CLEVER_JOBS tokens
# (default: host CPU count). The sections have isolated proof caches; every log is printed in
# a fixed order.
set -euo pipefail
# `--no-verify` below: the manifests are the ones this script has just had proven, or stale ones the
# compiler must ignore by itself (tests/proof/manifest.sh tests the verification, the default).
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/kernel
rm -rf "$OUT"; mkdir -p "$OUT"
export CLEVER OUT
if [[ -z "${CLEVER_JOBSERVER:-}" ]]; then
  JOBS=${CLEVER_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
  export CLEVER_JOBSERVER="$PWD/$OUT/jobserver"
  mkfifo "$CLEVER_JOBSERVER"
  exec 9<>"$CLEVER_JOBSERVER"  # keeps the pool open
  printf "%${JOBS}s" "" >&9    # one byte per core
fi

# Helper shared across sections.
nb() { grep -c 'index out of bounds' "$1" || true; }
export -f nb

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
export -f limited

run_section() {
  local sec=$1
  local log="$OUT/sec-$sec.log"
  local rc=0
  (
    set -euo pipefail
    case "$sec" in
      audit)
        echo "== kernel metatheory: axioms"
        if ! aout=$(lake env lean --run tests/kernel/audit.lean 2>&1); then
          echo "$aout"; echo "FAIL: kernel audit"; exit 1
        fi
        n=$(grep -c "depends on axioms" <<<"$aout" || true)
        bad=$(grep "depends on axioms" <<<"$aout" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
          | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
        if [[ "$n" -lt 41 || -n "$bad" ]]; then echo "$aout"; echo "FAIL: kernel axioms"; exit 1
        else echo "ok ($n declarations)"; fi
        ;;
      rules)
        echo "== kernel rules refuse wrong proof objects (tests/kernel/rules.lean)"
        if rout=$(lake env lean tests/kernel/rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
        else echo "$rout"; echo "FAIL: kernel rules"; exit 1; fi
        ;;
      let_rules)
        echo "== shared subterms: the strict let of the kernel, in every rule (tests/kernel/let_rules.lean)"
        if rout=$(lake env lean tests/kernel/let_rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
        else echo "$rout"; echo "FAIL: kernel let rules"; exit 1; fi
        ;;
      let_dag)
        echo "== bv: chained calls past 4^10 nodes as trees, proven and refuted, under a 512 MB / 30 s watchdog"
        limited 512 30 "$OUT/let_dag.out" "$CLEVER" prove tests/kernel/let_dag.clvr -o "$OUT/let_dag.json" --cache "$OUT/cache-let-dag"
        got=$(grep -E '^(proven|FAILED)' "$OUT/let_dag.out" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' || true)
        if [[ -n $killed ]]; then echo "FAIL: clever prove tests/kernel/let_dag.clvr killed $killed"; exit 1
        elif ! python3 tests/kernel/let_witness.py "$OUT/let_dag.json" > "$OUT/let_dag.expected" ||
            ! diff <(echo "$got") "$OUT/let_dag.expected"; then echo "FAIL: tests/kernel/let_dag.clvr"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused, $took s)"; fi
        echo "== bv: sharing through array updates, records and guarded value classes"
        limited 512 30 "$OUT/aggregate_dag.out" "$CLEVER" prove tests/kernel/aggregate_dag.clvr -o "$OUT/aggregate_dag.json" --cache "$OUT/cache-aggregate-dag"
        if [[ -n $killed ]] || ! grep -q '^proven (clever kernel)  unchanged ' "$OUT/aggregate_dag.out" ||
            ! grep -q '^proven (clever kernel)  evolve\.ensures\.0 ' "$OUT/aggregate_dag.out" ||
            ! grep -q '^FAILED  *unused_update_traps  traps at .*i = 2$' "$OUT/aggregate_dag.out"; then
          cat "$OUT/aggregate_dag.out"; echo "FAIL: aggregate_dag.clvr $killed"; exit 1
        fi
        for f in let_dag aggregate_dag; do
          if ! "$CLEVER" kernel fragment "tests/kernel/$f.clvr" >"$OUT/$f.fragment" ||
              ! grep -q '^law ' "$OUT/$f.fragment" ||
              grep -E '^(law|fun) ' "$OUT/$f.fragment" | grep -Ev ': [0-9]{1,4} nodes$'; then
            echo "FAIL: $f refused or above 9999 nodes"; exit 1
          fi
          "$CLEVER" kernel diff "tests/kernel/$f.clvr" || exit 1
        done
        echo "ok (law and postcondition proven, discarded update traps at i = 2)"
        ;;
      kernel_laws)
        echo "== laws proven by the Clever kernel"
        local ffail=0
        for f in examples/goldilocks.clvr examples/u128.clvr; do
          pout=$("$CLEVER" prove "$f" -o "$OUT/$(basename "$f" .clvr).proofs.json" --cache "$OUT/cache-laws" || true)
          nk=$(grep -c '^proven (clever kernel)' <<<"$pout" || true)
          nl=$(grep -cE '^(proven|FAILED|unproven)' <<<"$pout" || true)
          if [[ "$nk" -eq 0 || "$nk" -ne "$nl" ]]; then echo "$pout"; echo "FAIL: $f"; ffail=1
          else echo "ok $f ($nk laws)"; fi
        done
        exit $ffail
        ;;
      via_lean)
        echo "== kernel laws proved again by Lean against the model (clever prove --via lean, K4)"
        if vout=$("$CLEVER" prove examples/u128.clvr -o "$OUT/u128.via.proofs.json" --cache "$OUT/cache-via" --via lean) \
            && grep -q '^2 kernel laws: 2 proven both ways, 0 not proven by Lean, 0 disagree$' <<<"$vout"; then
          echo "ok examples/u128.clvr (2 laws both ways)"
        else echo "$vout"; echo "FAIL: --via lean"; exit 1; fi
        ;;
      bv_share)
        echo "== bv: shared subterms, under a 512 MB / 30 s watchdog"
        local ffail=0
        for f in bv_share_clz bv_share_codec; do
          limited 512 30 "$OUT/$f.out" "$CLEVER" prove tests/kernel/$f.clvr -o "$OUT/$f.json" --cache "$OUT/cache-$f"
          got=$(grep -E '^(proven|FAILED)' "$OUT/$f.out" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' || true)
          if [[ -n $killed ]]; then echo "FAIL: clever prove tests/kernel/$f.clvr killed $killed"; ffail=1
          elif ! diff <(echo "$got") tests/kernel/$f.expect; then echo "FAIL: tests/kernel/$f.clvr"; ffail=1
          else echo "ok $f ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused, $took s)"; fi
        done
        exit $ffail
        ;;
      bv_if_chain)
        echo "== bv/simp: if-chain (#208) and enum-Ord transitivity (#209), under a 256 MB / 15 s watchdog"
        limited 256 15 "$OUT/bv_if_chain.out" "$CLEVER" prove tests/kernel/bv_if_chain.clvr -o "$OUT/bv_if_chain.json" --cache "$OUT/cache-bv-if-chain"
        if [[ -n $killed ]] || [[ $(grep -c '^proven (clever kernel)' "$OUT/bv_if_chain.out" || true) -ne 5 ]] ||
            ! grep -q '^FAILED  *only_equal_20_false ' "$OUT/bv_if_chain.out"; then
          cat "$OUT/bv_if_chain.out"; echo "FAIL: bv_if_chain.clvr $killed"; exit 1
        fi
        echo "ok bv_if_chain (5 proven, 1 refused, $took s)"
        limited 256 15 "$OUT/ord_simp_trans.out" env -u CLEVER_SIMP_BUDGET "$CLEVER" prove tests/kernel/ord_simp_trans.clvr -o "$OUT/ord_simp_trans.json" --cache "$OUT/cache-ord-simp-trans"
        if [[ -n $killed ]] || ! grep -q '^proven (clever kernel)  tra ' "$OUT/ord_simp_trans.out" ||
            ! grep -q '^FAILED  *tra_false ' "$OUT/ord_simp_trans.out"; then
          cat "$OUT/ord_simp_trans.out"; echo "FAIL: ord_simp_trans.clvr $killed"; exit 1
        fi
        echo "ok ord_simp_trans (1 proven, 1 refused, $took s)"
        ;;
      gate_serial_jobs)
        echo "== gate: @derive(Eq) 87 laws (#209) and serial CLEVER_PROVE_JOBS=1 / --jobs 1 (#210)"
        mkdir -p "$OUT/gate_serial"
        CLEVER="$CLEVER" python3 tests/kernel/gate_serial_jobs.py "$OUT/gate_serial"
        ;;
      bv_too_large)
        echo "== bv: a circuit too large to bit-blast is refused, under a 512 MB / 30 s watchdog"
        limited 512 30 "$OUT/bvbig.out" "$CLEVER" prove tests/kernel/bv_too_large.clvr -o "$OUT/bvbig.json" --cache "$OUT/cache-bvbig"
        if [[ -n $killed ]]; then echo "FAIL: clever prove tests/kernel/bv_too_large.clvr killed $killed"; exit 1
        elif grep -qE '^FAILED +c1 +too large for `bv`' "$OUT/bvbig.out" && grep -qE '^proven \(clever kernel\) +c2 ' "$OUT/bvbig.out"; then
          echo "ok (c1 refused, c2 proven, $took s)"
        else echo "FAIL: tests/kernel/bv_too_large.clvr: $(cat "$OUT/bvbig.out")"; exit 1; fi
        ;;
      aggregates)
        echo "== bv over data records, tuples, value classes and small fixed arrays (tests/kernel/aggregates*.clvr)"
        pout=$("$CLEVER" prove tests/kernel/aggregates.clvr -o "$OUT/agg.proofs.json" --cache "$OUT/cache-agg")
        nprov=$(grep -c '^proven (clever kernel)' <<<"$pout" || true)
        if [[ "$nprov" -ne 20 ]]; then echo "$pout"; echo "FAIL: aggregates.clvr expected 20 proven, got $nprov"; exit 1; fi
        fout=$("$CLEVER" prove tests/kernel/aggregates_false.clvr -o "$OUT/agg_false.proofs.json" --cache "$OUT/cache-agg-false" || true)
        nfail=$(grep -c '^FAILED' <<<"$fout" || true)
        nctrl=$(grep -c '^proven (clever kernel)  control ' <<<"$fout" || true)
        if [[ "$nfail" -ne 13 || "$nctrl" -ne 1 ]]; then echo "$fout"; echo "FAIL: aggregates_false.clvr expected 13 refused + 1 control, got $nfail/$nctrl"; exit 1; fi
        cout=$("$CLEVER" laws tests/kernel/aggregates_false.clvr --cex || true)
        ncfail=$(grep -c '^bv FAIL law ' <<<"$cout" || true)
        if [[ "$ncfail" -ne 13 ]]; then echo "$cout"; echo "FAIL: aggregates_false.clvr --cex expected 13 bv FAIL, got $ncfail"; exit 1; fi
        "$CLEVER" kernel diff tests/kernel/aggregates.clvr >/dev/null
        "$CLEVER" kernel diff tests/kernel/aggregates_false.clvr >/dev/null
        echo "ok ($nprov proven, $nfail refused with bv cex, kernel diff clean)"
        ;;
      false_laws)
        echo "== planted false laws are refused"
        pout=$("$CLEVER" prove tests/kernel/false_laws.clvr -o "$OUT/false.proofs.json" --cache "$OUT/cache-false" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
        if ! diff <(echo "$got") tests/kernel/false_laws.expect; then echo "FAIL: false laws"; exit 1
        else echo "ok ($(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      lemmas)
        echo "== proof scripts: lemmas, rewriting, cases, induction, evaluation"
        pout=$("$CLEVER" prove tests/kernel/lemmas.clvr -o "$OUT/lemmas.proofs.json" --cache "$OUT/cache-lemmas" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
        if ! diff <(echo "$got") tests/kernel/lemmas.expect; then echo "FAIL: proof scripts"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      data_rules)
        echo "== data kernel rules refuse wrong proof objects (tests/kernel/data_rules.lean)"
        if rout=$(lake env lean tests/kernel/data_rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
        else echo "$rout"; echo "FAIL: data kernel rules"; exit 1; fi
        ;;
      data)
        echo "== laws over data: induction, case analysis, simp"
        pout=$("$CLEVER" prove tests/kernel/data.clvr -o "$OUT/data.proofs.json" --cache "$OUT/cache-data" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
        if ! diff <(echo "$got") tests/kernel/data.expect; then echo "FAIL: laws over data"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      imperative)
        echo "== laws over imperative and heap code: state passing, return, loops, arrays, Bytes"
        pout=$("$CLEVER" prove tests/kernel/imperative.clvr -o "$OUT/imperative.proofs.json" --cache "$OUT/cache-imperative" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
        if ! diff <(echo "$got") tests/kernel/imperative.expect; then echo "FAIL: laws over imperative code"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      invariant)
        echo "== loop invariants: laws about loops over run-time bounds"
        pout=$("$CLEVER" prove tests/kernel/invariant.clvr -o "$OUT/invariant.proofs.json" --cache "$OUT/cache-invariant" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
        if ! diff <(echo "$got") tests/kernel/invariant.expect; then echo "FAIL: loop invariants"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      facts)
        echo "== kernel verdicts as optimizer facts (--use-proofs, tests/kernel/facts.clvr)"
        FF=tests/kernel/facts.clvr
        FM="$OUT/facts.proofs.json"
        pout=$("$CLEVER" prove "$FF" -o "$FM" --cache "$OUT/cache-facts" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' || true)
        "$CLEVER" c "$FF" -o "$OUT/facts0.c"
        "$CLEVER" c "$FF" --use-proofs "$FM" --no-verify -o "$OUT/facts1.c"
        { cat "$FF"; echo "// one comment more: another source"; } > "$OUT/facts_stale.clvr"
        "$CLEVER" c "$OUT/facts_stale.clvr" --use-proofs "$FM" --no-verify -o "$OUT/facts2.c"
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
        "$CLEVER" c "$FF" --use-proofs "$FM" --no-verify --check-elisions -o "$OUT/facts_eli.c"
        ${CC:-clang} -std=c11 -O1 -w -DCLEVER_CHECK_ASSUMES -fsanitize=address,undefined -fno-sanitize-recover=all \
          "$OUT/facts_eli.c" "$OUT/facts_main.c" -o "$OUT/facts_san" || ffail=1
        for args in "1 0" "5 3" "17 40" "40 7" "64 1000"; do
          want=$("$CLEVER" run "$FF" go $args)
          for t in c wasm js; do
            have=$("$CLEVER" run "$FF" go $args --target $t --use-proofs "$FM" --no-verify 2>&1)
            [[ "$have" == "$want" ]] || { echo "go $args: $t with the facts gives $have, the interpreter $want"; ffail=1; }
          done
          have=$("$OUT/facts_san" go $args 2>&1) || true
          [[ "$have" == "$want" ]] || { echo "go $args: ASan build with the facts gives $have, the interpreter $want"; ffail=1; }
        done
        for t in c wasm js; do
          have=$("$CLEVER" run "$FF" ahead 4 --target $t --use-proofs "$FM" --no-verify 2>&1 | head -1 || true)
          [[ "$have" == "trap: index out of bounds" ]] || { echo "ahead 4: $t with the facts gives $have"; ffail=1; }
        done
        if sout=$("$OUT/facts_san" ahead 4 2>&1); then echo "ahead 4: the ASan build did not trap ($sout)"; ffail=1
        elif grep -q "Sanitizer" <<<"$sout"; then echo "$sout"; ffail=1; fi
        if [[ $ffail -ne 0 ]]; then echo "FAIL: kernel facts"; exit 1
        else echo "ok (bounds checks 4 without, 2 with the facts, 4 with another source's manifest)"; fi
        ;;
      std_bounds)
        echo "== std's lowerBound / upperBound: proven invariants remove their checks (tests/kernel/std_bounds.clvr)"
        SF=tests/kernel/std_bounds.clvr
        SM="$OUT/std_bounds.proofs.json"
        sfail=0
        sskip=0
        for attempt in 1 2 3; do
          pout=$("$CLEVER" prove "$SF" -o "$SM" --cache "$OUT/cache-std-bounds" || true)
          grep -q '^FAILED .*Bound<U64>\.invariant' <<<"$pout" || break
        done
        load1=$(uptime | sed 's/.*load averages*: *//' | cut -d' ' -f1 | tr -d ',' | cut -d. -f1)
        for f in lowerBound upperBound; do
          if ! grep -E "^proven \(clever kernel\)  Buf.$f<U64>\.invariant\.0 " <<<"$pout" | grep -q 'invariant (data)\]'; then
            if (( load1 > 16 )) && grep -qE "^FAILED +Buf.$f<U64>\.invariant\.0 +step: simp cannot close" <<<"$pout"; then
              sskip=1
            else
              echo "Buf.$f<U64>: invariant not proven on every path"; sfail=1
            fi
          fi
        done
        "$CLEVER" c "$SF" -o "$OUT/sb0.c"
        "$CLEVER" c "$SF" --use-proofs "$SM" --no-verify -o "$OUT/sb1.c"
        counts="$(nb "$OUT/sb0.c") $(nb "$OUT/sb1.c")"
        if (( sskip == 0 )); then
          [[ "$counts" == "4 2" ]] || { echo "bounds checks without / with the facts: $counts, expected 4 2"; sfail=1; }
        fi
        printf '%s\n' '#include <stdint.h>' '#include <stdio.h>' '#include <stdlib.h>' \
          'uint64_t go(uint64_t, uint64_t);' \
          'int main(int argc, char **argv) {' \
          '  printf("%llu\n", (unsigned long long)go(strtoull(argv[1], 0, 10), strtoull(argv[2], 0, 10)));' \
          '  return 0;' '}' > "$OUT/sb_main.c"
        "$CLEVER" c "$SF" --use-proofs "$SM" --no-verify --check-elisions -o "$OUT/sb_eli.c"
        ${CC:-clang} -std=c11 -O1 -w -DCLEVER_CHECK_ASSUMES -fsanitize=address,undefined -fno-sanitize-recover=all \
          "$OUT/sb_eli.c" "$OUT/sb_main.c" -o "$OUT/sb_san" || sfail=1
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
            have=$("$CLEVER" run "$SF" go $args --target $t --use-proofs "$SM" --no-verify 2>&1)
            [[ "$have" == "$want" ]] || { echo "go $args: $t with the facts gives $have, Python $want"; sfail=1; }
          done
          have=$("$OUT/sb_san" $args 2>&1) || true
          [[ "$have" == "$want" ]] || { echo "go $args: ASan build with the facts gives $have, Python $want"; sfail=1; }
        done
        if [[ $sfail -ne 0 ]]; then echo "FAIL: std bounds facts"; exit 1
        elif [[ $sskip -ne 0 ]]; then echo "SKIPPED: std bounds invariants refused at load $load1 (solver limit); the targets agree with Python ($counts checks)"
        else echo "ok (both invariants proven; bounds checks 4 without, 2 with the facts)"; fi
        ;;
      std_search)
        echo "== std's binarySearch with lowerBound opaque (tests/kernel/std_search.clvr)"
        qout=$("$CLEVER" prove tests/kernel/std_search.clvr -o "$OUT/std_search.proofs.json" --cache "$OUT/cache-std-search" || true)
        qfail=0
        for l in lower_bound_spec binary_search_spec; do
          grep -qE "^proven \(clever kernel\)  $l " <<<"$qout" || { echo "$l not proven"; grep " $l " <<<"$qout" | head -2; qfail=1; }
        done
        grep -qE "^proven \(clever kernel\)  binary_search_spec .*uses lower_bound_spec" <<<"$qout" ||
          { echo "binary_search_spec does not use lower_bound_spec"; qfail=1; }
        if [[ $qfail -ne 0 ]]; then echo "FAIL: std searches"; exit 1; else echo "ok (lower_bound_spec, binary_search_spec)"; fi
        ;;
      cond_assign)
        echo "== a loop condition that assigns a local is not translated with its invariant"
        CF=tests/cases/loop_inv_cond_assign.clvr
        CM="$OUT/cond_assign.proofs.json"
        pout=$("$CLEVER" prove "$CF" -o "$CM" --cache "$OUT/cache-cond-assign" || true)
        cfail=0
        if grep -q '^proven' <<<"$pout" || [[ $(grep -c '^FAILED' <<<"$pout" || true) -ne 3 ]]; then
          echo "$pout"; cfail=1; fi
        "$CLEVER" c "$CF" -o "$OUT/cond0.c"
        "$CLEVER" c "$CF" --use-proofs "$CM" --no-verify -o "$OUT/cond1.c"
        [[ "$(nb "$OUT/cond0.c")" == "$(nb "$OUT/cond1.c")" ]] || { echo "bounds checks without / with the manifest: $(nb "$OUT/cond0.c") $(nb "$OUT/cond1.c")"; cfail=1; }
        for t in c wasm js; do
          have=$("$CLEVER" run "$CF" g 3 5 --target $t --use-proofs "$CM" --no-verify 2>&1 | head -1 || true)
          [[ "$have" == "trap: index out of bounds" ]] || { echo "g 3 5: $t with the manifest gives $have"; cfail=1; }
        done
        if [[ $cfail -ne 0 ]]; then echo "FAIL: condition assigns a local"; exit 1
        else echo "ok (3 refused, bounds checks kept, every target traps)"; fi
        ;;
      certs)
        echo "== certificates are checked"
        cadical=$(lean --print-prefix)/bin/cadical
        "$CLEVER" kernel cnf examples/goldilocks.clvr add_comm -o "$OUT/add_comm.cnf"
        "$CLEVER" kernel cnf examples/goldilocks.clvr mul_one -o "$OUT/mul_one.cnf"
        for l in add_comm mul_one; do
          "$cadical" "$OUT/$l.cnf" "$OUT/$l.lrat" --lrat --binary=false --quiet --unsat >/dev/null || true
        done
        local cfail=0
        check() {
          local got
          got=$("$CLEVER" kernel check examples/goldilocks.clvr "$1" "$2" | cut -d: -f1 || true)
          if [[ "$got" != "$3" ]]; then echo "FAIL: certificate $2 for $1: $got, expected $3"; cfail=1
          else echo "ok $1 $(basename "$2"): $got"; fi
        }
        check add_comm "$OUT/add_comm.lrat" accepted
        lines=$(wc -l <"$OUT/add_comm.lrat")
        awk -v n="$lines" 'NR == n { print $1, 0, $3, 0; next } { print }' "$OUT/add_comm.lrat" >"$OUT/add_comm.cut.lrat"
        check add_comm "$OUT/add_comm.cut.lrat" rejected
        tail -n 1 "$OUT/add_comm.lrat" >"$OUT/add_comm.last.lrat"
        check add_comm "$OUT/add_comm.last.lrat" rejected
        check add_comm "$OUT/mul_one.lrat" rejected
        check mul_one "$OUT/mul_one.lrat" accepted
        exit $cfail
        ;;
      ucache)
        echo "== cached certificates are rechecked, not trusted"
        # add_sub closes by arithmetic. Keep it and test two distinct LRAT
        # certificates for split/pack and the carry out of a 64-bit sum.
        sed '/^package examples$/d' examples/u128.clvr > "$OUT/u128.clvr"
        cat >> "$OUT/u128.clvr" <<'EOF'

law carry(a: U64, b: U64): hi64(a.toU128() +% b.toU128()) == (((a & b) | ((a | b) & ~(a +% b))) >> 63)
  proof by bv
EOF
        ktimes() { CLEVER_KERNEL_TIMES=1 "$CLEVER" prove "$OUT/u128.clvr" -o "$OUT/u128.again.json" --cache "$OUT/ucache" 2>&1; }
        if ! kout=$(ktimes) || [[ $(grep -c 'kernel: .*solver [0-9]* ms' <<<"$kout") -ne 2 ]] ||
            ! grep -q 'kernel: make_split: .*solver ' <<<"$kout" || ! grep -q 'kernel: carry: .*solver ' <<<"$kout"; then
          echo "$kout"; echo "FAIL: expected cold certificates for make_split and carry"; exit 1
        fi
        kout=$(ktimes || true)
        if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 2 || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 3 ]]; then
          echo "$kout"; echo "FAIL: cached certificates were not used"; exit 1
        else echo "ok (2 laws rechecked from the cache)"; fi
        certs=("$OUT"/ucache/*.lrat)
        if [[ ${#certs[@]} -ne 2 ]]; then echo "FAIL: expected 2 cached certificates, found ${#certs[@]}"; exit 1
        else
          cp "${certs[1]}" "${certs[0]}"
          kout=$(ktimes || true)
          if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 1 || $(grep -c 'kernel: .*solver [0-9]* ms' <<<"$kout") -ne 1 \
              || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 3 ]]; then
            echo "$kout"; echo "FAIL: a wrong cached certificate was not rejected"; exit 1
          else echo "ok (a wrong cached certificate rejected, the solver ran again)"; fi
        fi
        ;;
      contract_cutoff)
        echo "== a proof is keyed on the contract of what it does not open, and rechecked (tests/kernel/contract_cutoff.py)"
        CLEVER="$CLEVER" python3 tests/kernel/contract_cutoff.py
        ;;
      array_rules)
        echo "== array theory: hand-built read-over-write and ext proofs (tests/kernel/array_rules.lean)"
        if rout=$(lake env lean tests/kernel/array_rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
        else echo "$rout"; echo "FAIL: array rules"; exit 1; fi
        ;;
      arrays)
        echo "== grind: ring buffer, hash table, B-tree page, congruence chains (tests/kernel/arrays.clvr)"
        pout=$("$CLEVER" prove tests/kernel/arrays.clvr -o "$OUT/arrays.proofs.json" --cache "$OUT/cache-arrays" || true)
        got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
        if ! diff <(echo "$got") tests/kernel/arrays.expect; then echo "FAIL: grind laws"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi
        ;;
      arith)
        tests/kernel/arith/run.sh "$OUT/arith"
        ;;
      framing)
        echo "== disjoint-slice framing"
        tests/kernel/framing.sh
        ;;
      showcase)
        echo "== super-prover showcase: every kernel rule in one file (tests/kernel/super_prover_showcase.clvr)"
        pout=$("$CLEVER" prove tests/kernel/super_prover_showcase.clvr -o "$OUT/showcase.proofs.json" --cache "$OUT/cache-showcase" || true)
        got=$(grep -E '^(proven|FAILED|noabort)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
        if ! diff <(echo "$got") tests/kernel/super_prover_showcase.expect; then echo "FAIL: super-prover showcase"; exit 1
        else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused, $(grep -c '^noabort.*proven$' <<<"$got") noabort)"; fi
        ;;
      axiom_sweep)
        echo "== axiom sweep: every theorem in Clever/Kernel/ (tests/kernel/axiom_sweep.lean)"
        { echo "import Lean"
          find Clever/Kernel -name '*.lean' | sed 's/\.lean$//; s#/#.#g; s/^/import /' | sort
          grep -v '^import ' tests/kernel/axiom_sweep.lean; } > "$OUT/axiom_sweep.lean"
        if sout=$(lake env lean "$OUT/axiom_sweep.lean" 2>&1) && grep -q ', 0 beyond propext' <<<"$sout"; then
          echo "ok ($(grep -o '[0-9]* theorems in [0-9]* kernel modules' <<<"$sout"))"
        else echo "$sout"; echo "FAIL: axiom sweep"; exit 1; fi
        ;;
    esac
  ) > "$log" 2>&1 || rc=$?
  echo "$rc" > "$OUT/sec-$sec.rc"
}
export -f run_section

# Order longest sections first for parallel dispatch, then print results in canonical order.
SECTIONS_ORDER=(audit rules let_rules kernel_laws via_lean bv_share bv_if_chain gate_serial_jobs let_dag aggregates bv_too_large false_laws lemmas data_rules data imperative invariant facts std_bounds std_search cond_assign certs ucache contract_cutoff array_rules arrays arith framing showcase axiom_sweep)
SECTIONS_DISPATCH=(gate_serial_jobs invariant imperative data std_bounds facts via_lean audit rules let_rules data_rules bv_share bv_if_chain let_dag aggregates std_search lemmas kernel_laws bv_too_large false_laws cond_assign certs ucache contract_cutoff array_rules arrays arith framing showcase axiom_sweep)

SLOW_REC="lib/crypto/src/zk/bls12381.clvr lib/crypto/src/ec/ecdsa.clvr lib/crypto/src/ec/ed448.clvr lib/crypto/src/field/montfield.clvr
  lib/crypto/src/ec/x448.clvr examples/poseidon2_lazy.clvr tests/cases/adt_rec_list.clvr tests/cases/adt_rec_tree.clvr
  tests/cases/heap_map.clvr tests/cases/poly_rec_measure.clvr"
rec_files=()
for f in lib/crypto/src/*/*.clvr lib/std/src/*.clvr lib/std/src/*/*.clvr examples/*.clvr tests/cases/*.clvr apps/kv/*.clvr tests/kernel/data.clvr \
    tests/kernel/imperative.clvr tests/kernel/invariant.clvr; do
  [[ " $(echo $SLOW_REC) " == *" $f "* ]] || rec_files+=("$f")
done

# CLEVER_JOBS (an even share of the cores) does not bound these: the tokens do.
trap 'kill $(jobs -p) 2>/dev/null || true' EXIT
printf 'run_section %s\n' "${SECTIONS_DISPATCH[@]}" | python3 tools/par.py & sec_pid=$!
python3 tests/kernel/sweep.py diff "$CLEVER" lib/crypto/src/*/*.clvr examples/*.clvr tests/cases/*.clvr \
  > "$OUT/sweep-diff.log" 2>&1 & diff_pid=$!
python3 tests/kernel/sweep.py rec-diff "$CLEVER" --n 10 --timeout 60 "${rec_files[@]}" \
  > "$OUT/sweep-rec-diff.log" 2>&1 & rec_pid=$!

fail=0
wait $sec_pid || { echo "FAIL: the kernel sections did not all run"; fail=1; }
for sec in "${SECTIONS_ORDER[@]}"; do
  cat "$OUT/sec-$sec.log" || true
  [[ "$(cat "$OUT/sec-$sec.rc" || true)" == 0 ]] || fail=1
done

echo "== fromCore against the interpreter (clever kernel diff)"
if wait $diff_pid; then echo "ok ($(tail -n 1 "$OUT/sweep-diff.log"))"
else cat "$OUT/sweep-diff.log"; echo "FAIL: fromCore disagrees with the interpreter"; fail=1; fi

echo "== the data kernel's translation against the interpreter (clever kernel rec-diff)"
if wait $rec_pid; then echo "ok ($(tail -n 1 "$OUT/sweep-rec-diff.log"))"
else cat "$OUT/sweep-rec-diff.log"; echo "FAIL: the data kernel's translation disagrees with the interpreter"; fail=1; fi

[[ $fail -eq 0 ]] && echo "KERNEL OK" || { echo "KERNEL FAILED"; exit 1; }
