#!/bin/sh
# cleverc in WebAssembly: build out/wasm/cleverc.wasm (wasm/build.sh), then in node compile
# cleverc's own sources (and a few test programs) to C and compare with the native core.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
CORE=${CLEVERC_CORE:-$here/out/stage2/cleverc-core}
CASES=${CASES:-/Users/betterclever/projects/cleverlang/tests/cases}
STD=${CLEVER_STD:-/Users/betterclever/projects/cleverlang/lib/std}
PRE=${CLEVER_PRELUDE:-/Users/betterclever/projects/cleverlang/Clever/Prelude}
W=out/wasm
wasm/build.sh
T=$W/selftest; rm -rf "$T"; mkdir -p "$T/w" "$T/n"
echo "node $(node --version), $(wc -c < $W/cleverc.wasm | tr -d ' ') bytes of wasm"
CLEVERC_WASM_TIME=1 node wasm/run.mjs c src/main.clvr -o "$T/w/cleverc.c"
cmp "$T/w/cleverc.c" "$W/cleverc.c"
echo "self: wasm C == native C ($(wc -c < "$W/cleverc.c" | tr -d ' ') bytes, sha256 $(shasum -a 256 "$W/cleverc.c" | cut -d' ' -f1))"
n=0; same=0
for t in vec_ops std_strings poly_stored gen_functor conc_parlet adt_rec_tree heap_map_tree sec_agg; do
  cp "$CASES/$t.clvr" "$T/"
  (cd "$T" && node "$here/wasm/run.mjs" harness --std "$STD" --prelude "$PRE" "$t.clvr" -o "w/$t.c" > /dev/null 2>&1)
  (cd / && "$CORE" harness --std $(printf '%s' "$STD" | sed 's|^/||') --prelude $(printf '%s' "$PRE" | sed 's|^/||') $(printf '%s' "$here/$T/$t.clvr" | sed 's|^/||') -o $(printf '%s' "$here/$T/n/$t.c" | sed 's|^/||') > /dev/null 2>&1)
  n=$((n + 1))
  if [ -f "$T/w/$t.c" ] && cmp -s "$T/w/$t.c" "$T/n/$t.c"; then same=$((same + 1)); else echo "DIFF $t"; fi
done
echo "test programs: $same / $n identical C (wasm vs native)"
[ "$same" -eq "$n" ]
