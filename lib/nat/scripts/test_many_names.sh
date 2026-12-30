#!/bin/bash
# A module with more distinct names than the lexer's first symbol table has slots (8192; a table
# that did not grow was searched forever once full) compiles, and its functions are the right ones.
#   scripts/test_many_names.sh     (NAT_CORE: the native core; built here from src/ when not set)
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export CLEVER=${CLEVER:-$here/../../.lake/build/bin/clever}
if [ -z "${NAT_CORE:-}" ]; then
  (cd "$here" && "$CLEVER" c src/main.clvr --exe -o "$W/nat-core" </dev/null)
  export NAT_CORE=$W/nat-core
fi
n=9000
awk -v n=$n 'BEGIN {
  for (i = 0; i < n; i++) printf "fun name%d(x: U64): U64 = x +%% %du64\n", i, i
  printf "export fun ends(x: U64): U64 = name0(x) +%% name%d(x)\n", n - 1 }' > "$W/many.clvr"
"$here/bin/clever-nat" build "$W/many.clvr" -o "$W/many" --harness & pid=$!
( sleep 60; kill $pid; pkill -P $pid ) 2>/dev/null & dog=$!
wait $pid || { echo "FAIL $n names: not compiled within 60 s"; exit 1; }
pkill -P $dog 2>/dev/null || true; kill $dog 2>/dev/null || true
got=$("$W/many" ends 5)
[ "$got" = $((10 + n - 1)) ] || { echo "FAIL $n names: ends 5 = $got"; exit 1; }
echo "ok $n names"
