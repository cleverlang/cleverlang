#!/bin/sh
# cleverc vs the Lean 4 `clever` on this machine. Wall-clock seconds, best of N runs.
#   scripts/bench.sh [N]        (default 3)   results also in out/bench.txt
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
N=${1:-3}
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
CORE=$here/out/stage2/cleverc-core
B=$here/out/bench; rm -rf "$B"; mkdir -p "$B"
now() { perl -MTime::HiRes=time -e 'printf "%.4f\n", time'; }
best() { # best wall time of N runs of "$@"
  b=999999
  i=0
  while [ $i -lt $N ]; do
    t0=$(now); "$@" > /dev/null 2>&1 || { echo "FAILED: $*" >&2; return 1; }; t1=$(now)
    b=$(perl -e "printf '%.4f', ($t1 - $t0) < $b ? ($t1 - $t0) : $b")
    i=$((i + 1))
  done
  echo "$b"
}
rel() { printf '%s' "$1" | sed 's|^/||'; }
srcs=$(rel "$here/src/main.clvr")
lines=$(find src -name '*.clvr' -exec cat {} + | wc -l | tr -d ' ')
cfront() { (cd / && "$CORE" c "$srcs" -o "$(rel "$B/self.c")"); }
csplit() { (cd / && "$CORE" split "$srcs" -o "$(rel "$B/split")/"); }
mkdir -p "$B/split"
lfront() { "$CLEVER" c src/main.clvr -o "$B/lean.c"; }
lexe() { "$CLEVER" c src/main.clvr --exe -o "$B/lean-exe"; }
ledit() { t=$(now); perl -pi -e "s/unterminated block comment[^\"]*\"/unterminated block comment $t\"/" src/parse/lex.clvr; lexe; }
cbuild() { CLEVERC_CORE=$CORE "$here/bin/cleverc" build src/main.clvr -o "$B/cleverc-exe"; }
cbuild_cold() { rm -rf "$B/cache"; CLEVERC_CACHE=$B/cache cbuild; }
cbuild_warm() { CLEVERC_CACHE=$B/cache cbuild; }
echo "load average at start: $(sysctl -n vm.loadavg)"
echo "machine: $(sysctl -n machdep.cpu.brand_string), $(sysctl -n hw.ncpu) cores; cleverc source: $lines lines in $(find src -name '*.clvr' | wc -l | tr -d ' ') files"
echo
echo "## 1. cleverc compiling itself"
a=$(best cfront); b=$(best lfront)
echo "  .clvr -> C (one unit)        cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.0f', $b / $a")x"
a=$(best csplit)
echo "  .clvr -> C (split units)     cleverc ${a}s"
a=$(best cbuild_cold); b=$(best lexe)
echo "  native exe, cold             cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
cbuild_warm >/dev/null 2>&1
a=$(best cbuild_warm)
echo "  native exe, no-op rebuild    cleverc ${a}s   (every unit's .o from the content cache)"
# a one-line code edit in one file (an error message of the lexer): its unit recompiles
cp src/parse/lex.clvr "$B/lex.bak"
edit() { t=$(now); perl -pi -e "s/unterminated block comment[^\"]*\"/unterminated block comment $t\"/" src/parse/lex.clvr; cbuild_warm; }
a=$(best edit)
b=$(best ledit)
cp "$B/lex.bak" src/parse/lex.clvr
echo "  native exe, 1-line edit      cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
echo
echo "## 2. the differential test programs that pass (receipts/cases_stage2.txt)"
cases=/Users/betterclever/projects/cleverlang/tests/cases
list=$(grep "^PASS" receipts/cases_stage2.txt | awk "{print \$2}")
n=$(echo "$list" | wc -w | tr -d ' ')
cfiles=""; for t in $list; do cfiles="$cfiles $t"; done
STDREL=$(rel /Users/betterclever/projects/cleverlang/lib/std); PREREL=$(rel /Users/betterclever/projects/cleverlang/Clever/Prelude)
call_c() { for t in $cfiles; do (cd / && "$CORE" harness --std "$STDREL" --prelude "$PREREL" "$(rel "$cases/$t.clvr")" -o "$(rel "$B/t.c")") || return 1; done; }
call_l() { for t in $cfiles; do "$CLEVER" c "$cases/$t.clvr" -o "$B/t.c" || return 1; done; }
a=$(best call_c); b=$(best call_l)
echo "  $n programs .clvr -> C       cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.0f', $b / $a")x"

echo
echo "## 3. real applications (read-only checkouts; copies edited under $B)"
SATSRC=${SATSRC:-/Users/betterclever/projects/clever-sat/sat}
JSONSRC=${JSONSRC:-/Users/betterclever/projects/clever-json/json}
RT=/Users/betterclever/projects/cleverlang/runtime
rm -rf "$B/sat" "$B/json"; cp -R "$SATSRC" "$B/sat"; cp -R "$JSONSRC" "$B/json"
satfiles=""; for f in "$B"/sat/*.clvr; do satfiles="$satfiles $(rel "$f")"; done
satlines=$(cat "$B"/sat/*.clvr | wc -l | tr -d ' ')
jsonlines=$(cat "$B"/json/*.clvr | wc -l | tr -d ' ')
s_cfront() { (cd / && "$CORE" c $satfiles -o "$(rel "$B/sat-c.c")"); }
s_lfront() { (cd "$B/sat" && "$CLEVER" c main.clvr -o "$B/sat-l.c"); }
s_cbuild() { CLEVERC_CORE=$CORE CLEVERC_CACHE=$B/satcache "$here/bin/cleverc" build "$B"/sat/*.clvr -o "$B/sat-cexe"; }
s_ccold() { rm -rf "$B/satcache"; s_cbuild; }
s_lexe() { (cd "$B/sat" && "$CLEVER" c main.clvr --exe -o "$B/sat-lexe"); }
a=$(best s_cfront); b=$(best s_lfront)
echo "  clever-sat ($satlines lines) .clvr -> C   cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.0f', $b / $a")x"
a=$(best s_ccold); b=$(best s_lexe)
echo "  clever-sat native exe, cold       cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
s_cbuild >/dev/null 2>&1
s_edit() { t=$(now); perl -pi -e "s/clever-sat 1.0 \(pure CleverLang[^\\\\]*/clever-sat 1.0 (pure CleverLang $t/" "$B/sat/main.clvr"; s_cbuild; }
s_ledit() { t=$(now); perl -pi -e "s/clever-sat 1.0 \(pure CleverLang[^\\\\]*/clever-sat 1.0 (pure CleverLang $t/" "$B/sat/main.clvr"; s_lexe; }
a=$(best s_edit); b=$(best s_ledit)
echo "  clever-sat native exe, 1-line edit cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
j_cfront() { CLEVERC_CORE=$CORE "$here/bin/cleverc" lib "$B/json/json.clvr" -o "$B/json-c.c"; }
j_lfront() { (cd "$B/json" && "$CLEVER" c json.clvr -o "$B/json-l.c"); }
a=$(best j_cfront); b=$(best j_lfront)
echo "  clever-json ($jsonlines lines) .clvr -> C  cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.0f', $b / $a")x"
j_cobj() { j_cfront && clang -O2 -w -c "$B/json-c.c" -o "$B/json-c.o"; }
j_lobj() { j_lfront && clang -O2 -w -c "$B/json-l.c" -o "$B/json-l.o"; }
a=$(best j_cobj); b=$(best j_lobj)
echo "  clever-json .clvr -> .o (clang -O2) cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
if [ -f out/wasm/cleverc.wasm ] && command -v node >/dev/null; then
  w_self() { node "$here/wasm/run.mjs" c src/main.clvr -o "$B/wasm-self.c"; }
  a=$(best w_self)
  echo
  echo "## 4. cleverc as WebAssembly (node $(node --version)): cleverc itself, .clvr -> C   ${a}s (node start included)"
fi
