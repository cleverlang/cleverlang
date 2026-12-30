#!/bin/sh
# clever-sat (/Users/betterclever/projects/clever-sat, read-only) built by cleverc and by the
# Lean `clever`, into $OUT (default /tmp/cleverc-apps/sat); both run on every CNF of its
# benchmark sets (and a sample of out/bvcnf) with and without a binary LRAT proof; stdout,
# exit code and the proof file are compared byte for byte.
#   scripts/app_sat.sh [BVCNF_SAMPLE]       (default 300)
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
SAT=${SAT:-/Users/betterclever/projects/clever-sat}
OUT=${OUT:-/tmp/cleverc-apps/sat}
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
N=${1:-300}
mkdir -p "$OUT/run"
CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core} "$here/bin/cleverc" exe "$SAT/sat/main.clvr" -o "$OUT/clever-sat"
[ -x "$OUT/lean-sat" ] || (cd "$OUT" && "$CLEVER" c "$SAT/sat/main.clvr" --exe -o "$OUT/lean-sat")
list=$( (ls "$SAT"/out/cnf/*.cnf "$SAT"/out/cnf2/*.cnf "$SAT"/out/suite/*.cnf "$SAT"/out/suite-extra/*.cnf "$SAT"/out/emacnf/*.cnf "$SAT"/out/bench/*.cnf 2>/dev/null; ls "$SAT"/out/bvcnf/*.cnf | head -n "$N") )
same=0; diff=0; sat=0; unsat=0; to=0
for f in $list; do
  for mode in plain lrat; do
    if [ $mode = lrat ]; then a1="$OUT/run/a.lrat"; a2="$OUT/run/b.lrat"; else a1=""; a2=""; fi
    rm -f "$OUT/run/a.lrat" "$OUT/run/b.lrat"
    set +e
    (cd / && CLEVER_ROOT=/ timeout 120 "$OUT/clever-sat" "$f" $a1 > "$OUT/run/a.out" 2>&1); ea=$?
    (cd / && CLEVER_ROOT=/ timeout 120 "$OUT/lean-sat" "$f" $a2 > "$OUT/run/b.out" 2>&1); eb=$?
    set -e
    if [ $ea = 124 ] || [ $eb = 124 ]; then to=$((to + 1)); echo "TIMEOUT $mode $f"; continue; fi
    if [ $ea = $eb ] && cmp -s "$OUT/run/a.out" "$OUT/run/b.out" && { [ $mode = plain ] || cmp -s "$OUT/run/a.lrat" "$OUT/run/b.lrat"; }; then
      same=$((same + 1))
      [ $mode = plain ] && { [ $ea = 10 ] && sat=$((sat + 1)); [ $ea = 20 ] && unsat=$((unsat + 1)); }
    else
      diff=$((diff + 1)); echo "DIFF $mode $f (exit $ea vs $eb)"
    fi
  done
done
echo "clever-sat: $(echo "$list" | wc -w | tr -d ' ') CNFs x {plain, binary LRAT}: $same identical runs, $diff differ, $to timeouts; verdicts: $sat SAT, $unsat UNSAT"
