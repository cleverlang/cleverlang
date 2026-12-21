#!/bin/sh
# Stage 0: the Lean reference compiler builds cleverc (src/*.clvr) into out/stage1/cleverc-core.
set -e
cd "$(dirname "$0")"
CLEVER=${CLEVER:-${CLEVER_ROOT:-../clvr-04-release}/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p out/stage1
"$CLEVER" runtime out/runtime >/dev/null
"$CLEVER" c src/main.clvr --exe -o out/stage1/cleverc-core "$@"
