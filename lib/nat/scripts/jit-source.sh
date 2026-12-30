#!/bin/sh
# Build a library from the same package, replacing only its CLI entry.
set -eu
cd "$(dirname "$0")/.."
mkdir -p out/jit
dir=$(mktemp -d "$PWD/out/jit/package.XXXXXX")
trap 'rm -rf "$dir"' EXIT
cp -R src/. "$dir/"
# The staged package sits two levels deeper than src/.
sed 's|path = "../../|path = "../../../../|g' src/clever.toml > "$dir/clever.toml"
rm "$dir/main.clvr"
cp host/jit.clvr "$dir/"
"${CLEVER:-clever}" c "$dir/jit.clvr" -o out/jit/compiler.c.inc
