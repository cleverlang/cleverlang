#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
export CLEVER_TV=strict
lake env lean Clever/Prim/LimbProofs.lean
exec python3 tests/limbs/check.py
