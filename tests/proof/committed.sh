#!/usr/bin/env bash
# Every manifest committed to the repository is what `clever prove` says today (SPEC-v1 §11.4).
# A change of the prover or of the Lean model text makes them stale: write each one again with
# `clever prove F.clvr -o F.proofs.json` after checking that no law fails.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
export CLEVER=${CLEVER:-.lake/build/bin/clever}
JOBS=${CLEVER_JOBS:-6}
export OUT=out/proof-committed; rm -rf "$OUT"; mkdir -p "$OUT"
one() {
  local m=$1 log; log=$OUT/$(basename "$m").log
  if "$CLEVER" prove "${m%.proofs.json}.clvr" --verify "$m" > "$log" 2>&1; then echo "ok   $m"
  else echo "FAIL $m: $(tail -n 1 "$log")"; return 1; fi
}
export -f one
git ls-files '*.proofs.json' | xargs -P "$JOBS" -n 1 bash -c 'one "$0"' || { echo "stale manifests"; exit 1; }
echo "COMMITTED MANIFESTS OK"
