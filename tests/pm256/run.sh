#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
export CLEVER_TV=strict
lake build Clever.Prim.PseudoMersenneProofs
exec python3 tests/pm256/verify.py
