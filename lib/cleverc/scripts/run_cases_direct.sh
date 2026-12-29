#!/bin/sh
# Differential sweep of a direct backend over cleverlang tests/cases/*.clvr with a .expect
# file (the Lean reference compiler's `clever run` output):
#   scripts/run_cases_direct.sh js|wasm [CASES_DIR] [OUTDIR]    results in OUTDIR/results.txt
here=$(cd "$(dirname "$0")/.." && pwd)
target=${1:-js}
cases=${2:-/Users/betterclever/projects/cleverlang/tests/cases}
out=${3:-$here/out/cases_$target}
rm -rf "$out"; mkdir -p "$out"
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
ls "$cases"/*.expect | grep -v '\.native\.expect$' | sed 's/\.expect$/.clvr/' |
  xargs -P "$(sysctl -n hw.ncpu)" -I{} python3 -I "$here/scripts/direct_case.py" "$target" {} "$out" | sort > "$out/results.txt"
echo "$target PASS:  $(grep -c '^PASS' "$out/results.txt")"
echo "$target FAIL:  $(grep -c '^FAIL' "$out/results.txt")"
echo "$target CFAIL: $(grep -c '^CFAIL' "$out/results.txt")"
