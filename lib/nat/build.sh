#!/bin/sh
cd "$(dirname "$0")"
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
/Users/betterclever/projects/cleverlang/.lake/build/bin/clever c src/main.clvr --exe -o out/nat-core </dev/null
