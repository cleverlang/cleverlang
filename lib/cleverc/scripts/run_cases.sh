#!/bin/sh
# Differential test sweep over cleverlang tests/cases/*.clvr that have a .expect file.
#   scripts/run_cases.sh [CASES_DIR] [OUTDIR]     results in OUTDIR/results.txt
here=$(cd "$(dirname "$0")/.." && pwd)
cases=${1:-/Users/betterclever/projects/cleverlang/tests/cases}
out=${2:-$here/out/cases}
rm -rf "$out"; mkdir -p "$out"
for exp in "$cases"/*.expect; do
  case "$exp" in *.native.expect) continue;; esac
  [ -f "$exp" ] || exit 1
  printf '%s\n' "${exp%.expect}.clvr"
done > "$out/cases.txt"
tr '\n' '\0' < "$out/cases.txt" |
  xargs -0 -P "${JOBS:-$(sysctl -n hw.ncpu)}" -I{} "$here/scripts/case.sh" {} "$out" | sort > "$out/results.txt"
echo "PASS:  $(grep -c '^PASS' "$out/results.txt")"
echo "FAIL:  $(grep -c '^FAIL' "$out/results.txt")"
echo "CFAIL: $(grep -c '^CFAIL' "$out/results.txt")"
[ -s "$out/cases.txt" ] && [ "$(grep -c '^PASS ' "$out/results.txt")" -eq "$(wc -l < "$out/cases.txt")" ]
