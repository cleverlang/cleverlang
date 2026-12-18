#!/bin/sh
# Build the clever-nat core (pure CleverLang) with the Lean reference compiler: out/nat-core.
# The runtime is embedded first (src/rt_embed.clvr, for the in-memory entry of src/api.clvr).
set -e
here=$(cd "$(dirname "$0")/.." && pwd -P)
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$here/out"
python3 "$here/scripts/embed_rt.py"
cd "$here" && "$CLEVER" c src/main.clvr --exe -o out/nat-core </dev/null
