#!/bin/sh
# Regenerate from the actual compiler modules, never a copied model.
set -eu
cd "$(dirname "$0")/.."
ref=${CLEVER_ROOT:-../clvr-04-release}
export LEAN_PATH="out/proofs:$ref/.lake/build/lib/lean"
export LC_ALL=C
mkdir -p out/proofs
sed '/^package cleverc$/d' src/flow/*.clvr >out/proofs/Backend.clvr
"${CLEVER:-$ref/.lake/build/bin/clever}" lean out/proofs/Backend.clvr -o out/proofs/Backend.lean
lean -o out/proofs/Backend.olean out/proofs/Backend.lean
lean proofs/Equivalence.lean
