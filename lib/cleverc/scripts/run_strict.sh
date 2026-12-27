#!/bin/sh
# Strictness cases (tests/strict): text between declarations that starts none, characters
# outside the language, duplicate declarations, errors at the end of a file, and a program
# with such characters in comments and strings that must still pass. NAME.expect is the first
# line `cleverc check NAME.clvr` prints; for the err_ cases it is the Lean reference's
# message (`clever check`), word for word.
#   scripts/run_strict.sh           PASS/FAIL per case, exit 1 on a failure
#   scripts/run_strict.sh --lean    also check the err_ expectations against $CLEVER
here=$(cd "$(dirname "$0")/.." && pwd)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
dir=$here/tests/strict
pass=0; fail=0
for f in "$dir"/*.clvr; do
  n=$(basename "$f" .clvr)
  exp=$(cat "$dir/$n.expect")
  got=$("$here/bin/cleverc" check "$f" 2>&1 | grep -v '^$' | head -1 | sed 's|.*/tests/strict/||')
  if [ "$got" = "$exp" ]; then pass=$((pass + 1)); else
    fail=$((fail + 1)); echo "FAIL $n"; echo "  expected: $exp"; echo "  got:      $got"; fi
  if [ "$1" = --lean ] && [ "${n#err_}" != "$n" ]; then
    ref=$(cd "$dir" && "$CLEVER" check "$n.clvr" 2>&1 | grep -v '^$' | head -1)
    if [ "$ref" != "$exp" ]; then fail=$((fail + 1)); echo "FAIL $n (reference)"; echo "  reference: $ref"; fi
  fi
done
echo "strict: $pass of $((pass + fail)) pass"
[ $fail -eq 0 ]
