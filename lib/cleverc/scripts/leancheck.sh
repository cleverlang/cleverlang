#!/bin/sh
# `clever check` of cleverc's sources by the Lean 4 compiler (stage 0 must accept them)
cd "$(dirname "$0")/.." && PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin" exec "${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}" check src/main.clvr
