#!/bin/sh
# cleverc's own proofs, checked by the Lean 4 trust root:
#  1. the `law`s of src/laws.clvr (about the lexer / parser / type-table helpers), proven by
#     `clever prove` (Clever's kernel: bit-blasting + LRAT, checked in Lean);
#  2. every `@noabort(strict)` function of src/ free of trap sites after optimization:
#     `clever c --require-noabort`;
#  3. the whole package type-, ownership-, secrecy- and effect-checked: `clever check`.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p out
echo "== clever check (package cleverc)"
"$CLEVER" check src/main.clvr
echo "== clever prove src/laws.clvr"
"$CLEVER" prove src/laws.clvr -o out/cleverc.proofs.json
echo "== clever c --require-noabort ($(grep -rn '^@noabort(strict)' src/ | wc -l | tr -d ' ') @noabort(strict) functions)"
"$CLEVER" c src/main.clvr --require-noabort -o out/noabort-check.c
echo "ok: no trap site survives in any @noabort(strict) function"
