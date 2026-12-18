#!/bin/sh
# Prove the encoder laws and @noabort(strict) receipts of the encoders clever-nat emits through:
# the shared isa package (lib/isa/src/*.clvr), with Clever's kernel. lib/isa is only read.
#   scripts/prove_enc.sh [arm64|x64|bits ...]   -> out/<name>.prove.txt, out/<name>.proofs.json
set -e
here=$(cd "$(dirname "$0")/.." && pwd -P)
isa=$(cd "$here/../isa/src" && pwd -P)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$here/out"
names=${*:-arm64 x64 bits}
for n in $names; do
  (cd "$isa" && "$CLEVER" prove "$n.clvr" -o "$here/out/$n.proofs.json" </dev/null) > "$here/out/$n.prove.txt" 2>&1 || true
  laws=$(grep -c '^proven' "$here/out/$n.prove.txt" || true)
  noab=$(grep -c 'noabort: proven' "$here/out/$n.prove.txt" || true)
  bad=$(grep -v '^proven\|noabort: proven\|laws; Lean\|^wrote' "$here/out/$n.prove.txt" | head -5)
  echo "isa/$n: $laws laws proven (clever kernel), $noab @noabort(strict) functions proven"
  if [ -n "$bad" ]; then echo "$bad"; fi
done
