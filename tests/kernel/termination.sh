#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
clever=.lake/build/bin/clever
pos=tests/cases/termination_lex.clvr
neg=tests/kernel/termination_negative.clvr
out=${1:-out/termination}
mkdir -p "$out"

export CLEVER_TV=strict
"$clever" c "$pos" --require-noabort -o "$out/termination.c"
"$clever" wasm "$pos" --require-noabort -o "$out/termination.wasm"
if "$clever" c "$neg" --require-noabort -o "$out/rejected.c" >"$out/rejected.log" 2>&1; then
  echo "expected strict compilation to reject the negative cases" >&2
  exit 1
fi
cat "$out/rejected.log"
grep -q 'stalledSearch: FAILED .*loop measure did not decrease' "$out/rejected.log"
grep -q 'badGrid: FAILED .*index out of bounds' "$out/rejected.log"
grep -q 'stalledTuple: FAILED .*loop measure did not decrease' "$out/rejected.log"

"$clever" prove tests/kernel/termination_laws.clvr -o "$out/laws.json" \
  --cache "$out/cache" | tee "$out/laws.log"
grep -q '^proven (clever kernel)  group_decoder_defined ' "$out/laws.log"
grep -q '^proven (clever kernel)  stream_decoder_defined ' "$out/laws.log"
grep -q '^proven (clever kernel)  nested_frame ' "$out/laws.log"
grep -q '^noabort     nestedFrame: noabort: proven$' "$out/laws.log"
