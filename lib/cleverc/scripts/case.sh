#!/bin/sh
# One differential case: compile CASE.clvr with cleverc's test harness and run every
# `>>> fn args` call of CASE.expect (the Lean reference compiler's `clever run` output),
# comparing stdout (traps print `trap: <reason>`). Prints "PASS name", "FAIL name ..." or
# "CFAIL name: <first compile error>".
#   scripts/case.sh /path/to/tests/cases/NAME.clvr OUTDIR
src=$1; outdir=$2
here=$(cd "$(dirname "$0")/.." && pwd)
name=$(basename "$src" .clvr)
exp="${src%.clvr}.expect"
work="$outdir/$name"
mkdir -p "$work"
if ! "$here/bin/cleverc" harness "$src" -o "$work/prog" > "$work/compile.log" 2>&1; then
  echo "CFAIL $name: $(grep -v '^$' "$work/compile.log" | head -1 | sed 's|.*/tests/cases/||')"
  exit 0
fi
# split the expect file (and NAME.native.expect: calls only compiled targets run, as the
# reference's tools/difftest.py does) into calls and expected outputs
nexp="${src%.clvr}.native.expect"
[ -f "$nexp" ] || nexp=""
awk -v dir="$work" '
  FNR == 1 { body = 0 }
  /^>>> / { body = 1; n++; sub(/^>>> /, ""); print > (dir "/call" n); close(dir "/call" n); printf "" > (dir "/exp" n); next }
  # the text before a file'"'"'s first call (native.expect starts with a comment) is no output
  body { print >> (dir "/exp" n) }
' "$exp" $nexp
total=0; bad=0
for c in "$work"/call*; do
  [ -f "$c" ] || continue
  k=${c##*/call}
  total=$((total + 1))
  set -- $(cat "$c")
  CLEVERC_HEAP_REPORT=1 timeout 60 "$work/prog" "$@" > "$work/got$k" 2>"$work/err$k"
  if [ -n "$CHECK_HEAP" ]; then
    # sanitizer reports, and memory still allocated after a call that returned
    if grep -q "runtime error\|AddressSanitizer\|LeakSanitizer" "$work/err$k"; then
      bad=$((bad + 1)); [ $bad -eq 1 ] && first="$(cat "$c") => SANITIZER $(grep -m1 "runtime error\|ERROR" "$work/err$k")"; continue
    fi
    if ! grep -q '^trap:' "$work/got$k" && ! grep -q '^clv_heap_used=0$' "$work/err$k"; then
      bad=$((bad + 1)); [ $bad -eq 1 ] && first="$(cat "$c") => LEAK $(grep clv_heap_used "$work/err$k")"; continue
    fi
  fi
  if cmp -s "$work/got$k" "$work/exp$k"; then :
  elif head -c 5 "$work/exp$k" | grep -q '^~ulp' && python3 -I "$here/scripts/ulpcmp.py" "$work/got$k" "$work/exp$k"; then :
  else
    bad=$((bad + 1))
    [ $bad -eq 1 ] && first="$(cat "$c") => got [$(head -c 80 "$work/got$k" | tr '\n' '|')] want [$(head -c 80 "$work/exp$k" | tr '\n' '|')]"
  fi
done
if [ $bad -eq 0 ]; then echo "PASS $name ($total calls)"; rm -rf "$work"; else echo "FAIL $name ($bad/$total wrong) $first"; fi
