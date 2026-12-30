#!/bin/sh
# Negative cases: every tests/cases/err_*.clvr must be rejected (`cleverc check` fails).
#   scripts/run_errs.sh [CASES_DIR] [OUT]     results in OUT (default out/errs.txt)
#   REJECT name: first message     ACCEPT name   (an err case cleverc wrongly accepts)
here=$(cd "$(dirname "$0")/.." && pwd)
cases=${1:-/Users/betterclever/projects/cleverlang/tests/cases}
out=${2:-$here/out/errs.txt}
set -- "$cases"/err_*.clvr
[ -f "$1" ] || exit 1
printf '%s\n' "$@" | xargs -n1 -P "$(sysctl -n hw.ncpu)" "$here/scripts/err_one.sh" | sort > "$out"
echo "REJECT: $(grep -c '^REJECT' "$out") / $(wc -l < "$out" | tr -d ' ')"
[ "$(grep -c '^REJECT ' "$out")" -eq "$#" ]
