#!/bin/sh
# Weave Stage 2 over the final bytes of every function clever-nat emits (the runtime's included) for
# every case of tests/cases it compiles and every benchmark kernel, on arm64 and x86-64.
#   CLEVER=path/to/clever scripts/weave_cases.sh [--regalloc=linear]  -> receipts/weave_cases.txt; exit 1 on any failure
here=$(cd "$(dirname "$0")/.." && pwd -P)
CLEVER=${CLEVER:-$here/../../.lake/build/bin/clever}
W=$here/out/weave_cases; rm -rf "$W"; mkdir -p "$W/n"
(cd "$here/tests/weave_cases" && "$CLEVER" c main.clvr --exe -o "$W/check" </dev/null) || exit 1
for f in "$here"/../../tests/cases/*.clvr; do
  n=$(basename "$f" .clvr); case $n in err_*) continue;; esac
  [ -f "${f%.clvr}.expect" ] && echo "$n"
done | xargs -P4 -I{} sh -c '"$1/bin/clever-nat" emit-ir "$1/../../tests/cases/$2.clvr" -o "$1/out/weave_cases/n/$2.natir" --harness >/dev/null 2>&1' _ "$here" {}
for f in "$here"/bench/kernels/*.clvr; do
  n=$(basename "$f" .clvr); "$here/bin/clever-nat" emit-ir "$f" -o "$W/n/kernel_$n.natir" >/dev/null 2>&1
done
cd "$W/n" || exit 1
R=$here/receipts/weave_cases.txt
case "${1:-}" in
  --regalloc=linear) R=$W/linear.txt ;;
  "") ;;
  *) echo 'expected --regalloc=linear or no arguments' >&2; exit 2 ;;
esac
: > "$R"; st=0
for t in a64 x64; do
  for i in 0 1 2 3; do "$W/check" $t "$@" $(ls | awk "NR%4==$i") > "$W/$t.$i" & done; wait
  cat "$W/$t".[0-3] | awk -v t=$t -v want="$(ls | wc -l)" '$1=="ok"||$1=="WEAVEFAIL"{n++;f+=$2;b+=$3} $1!="ok"{print}
    END{printf "%s: %d of %d modules checked, %d functions, %d Weave failures\n",t,n,want,f,b; exit !(n==want && b==0)}' >> "$R" || st=1
done
cat "$R"; exit $st
