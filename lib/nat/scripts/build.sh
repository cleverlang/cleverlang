#!/bin/sh
# Build the clever-nat core (pure CleverLang) with the Lean reference compiler: out/nat-core.
set -e
here=$(cd "$(dirname "$0")/.." && pwd -P)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$here/out"
cd "$here" && "$CLEVER" c src/main.clvr --exe -o out/nat-core </dev/null
