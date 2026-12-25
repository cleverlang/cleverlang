#!/usr/bin/env bash
# The law tools (SPEC-v1 §11.6): clever test, spec-mutate, mutate, gate, equiv.
#
#   tests/tools/run.sh              every section (needs lake build; Lean on PATH for equiv
#                                   and prove; about a minute)
#   tests/tools/run.sh test mutate  only the named sections: test, heap, arbitrary, mutate, equiv, prove-mutate, gate
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
exec python3 tests/tools/run.py "$@"
