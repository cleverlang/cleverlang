#!/bin/sh
# Run from the checkout. Pass the same source-relative toolchain as the CLI.
set -eu
ref=$(cd "${1:-../clvr-04-release}" && pwd)
root=$(pwd)
common=$root
while [ "${ref#"$common"/}" = "$ref" ]; do common=$(dirname "$common"); done
checkout=${root#"$common"/}
ref=${ref#"$common"/}
dir=$(mktemp -d out/bootstrap-XXXXXXXX)
echo "Bootstrap artifacts in $dir"
compiler=${COMPILER:-out/cleverc-mirror}
for stage in 2 3; do
  (cd "$common" && "$checkout/$compiler" bundle "$checkout/src/mirror/main.clvr" --platform darwin-arm64 --no-opt \
    --toolchain "$ref" -o "$checkout/$dir/compiler")
  sh tests/mirror/link-darwin.sh "$dir/compiler"
  compiler="$dir/stage$stage"
  for ext in '' .flow .ll; do mv "$dir/compiler$ext" "$compiler$ext"; done
  shasum -a 256 "$compiler" "$compiler.ll" "$compiler.flow"
done
for ext in .flow .ll ''; do cmp "$dir/stage2$ext" "$dir/stage3$ext"; done
