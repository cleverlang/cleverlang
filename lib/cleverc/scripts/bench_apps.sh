#!/usr/bin/env bash
# Build times of clever-redis and clever-sqlite: cleverc vs the Lean `clever`, wall clock, best
# of N. Each app is copied (with the std its clever.toml reaches) under /tmp/cleverc-apps/bench.
#   .clvr -> C:          cleverc `c` (one unit)       vs  `clever c $MAIN -o F.c`
#   cold native build:   `cleverc build` (empty cache) vs `clever c --exe --release` (empty cache)
#   1-line edit rebuild: a string literal of $MAIN changed, then the same builds with
#                        their caches warm from the previous build
# The Lean build caches live in CLEVER_BUILD_CACHE (its default is ~/.clever/build), set per
# measurement here; cleverc's in CLEVERC_CACHE.
#   scripts/bench_apps.sh redis|sqlite [N]
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
app=$1
N=${2:-3}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
B=/tmp/cleverc-apps/bench
case $app in
  redis)
    SRC=/Users/betterclever/projects/clever-redis
    LEAN=/Users/betterclever/projects/cleverlang-buildsys-v2/.lake/build/bin/clever
    STDFROM=/Users/betterclever/projects/cleverlang-buildsys-v2/lib/std; STDTO=$B/cleverlang-buildsys-v2/lib
    EDIT='s/clever-redis: Ready to accept connections[^"]*"/clever-redis: Ready to accept connections TAG tcp on port "/' ;;
  sqlite)
    SRC=/Users/betterclever/projects/clever-sqlite
    LEAN=/Users/betterclever/projects/cleverlang/.lake/build/bin/clever
    STDFROM=/Users/betterclever/projects/cleverlang/lib/std; STDTO=$B/cleverlang/lib
    EDIT='s/m.append\(b"Error: [^"]*"\)/m.append(b"Error: TAG")/' ;;
  zeclever)
    # the repository root is the package; std and crypto through its vendor/cleverlang link
    SRC=/Users/betterclever/projects/zeclever
    LEAN=/Users/betterclever/projects/cleverlang-buildsys-v2/.lake/build/bin/clever
    STDFROM=/Users/betterclever/projects/cleverlang/lib/std; STDTO=$B/unused/lib
    MAIN=main.clvr; LINES="main.clvr src"
    EDIT='s/usage: zeclever replay-forks JOURNAL/usage: zeclever replay-forks TAG/' ;;
  browser)
    # its sibling packages (../../clever-*) and the TLS package's store are copied next to it
    SRC=/Users/betterclever/projects/clever-browser
    LEAN=/Users/betterclever/projects/cleverlang-buildsys-v2/.lake/build/bin/clever
    STDFROM=/Users/betterclever/projects/cleverlang/lib/std; STDTO=$B/cleverlang/lib
    for sib in clever-png clever-jpeg clever-http clever-tui; do rsync -a --exclude out --exclude .git "/Users/betterclever/projects/$sib" "$B/"; done
    mkdir -p "$B/clever-tls13"; rsync -a --exclude out --exclude .git /Users/betterclever/projects/clever-tls13/src "$B/clever-tls13/"
    mkdir -p "$B/store-cache"; [ -d "$B/store-cache/store" ] || cp -R /Users/betterclever/projects/clever-tls13/vendor/store "$B/store-cache/store"
    export CLEVER_CACHE=$B/store-cache
    EDIT='s/usage: clever-browser render/usage: clever-browser TAG render/' ;;
  *) echo "usage: scripts/bench_apps.sh redis|sqlite|zeclever|browser [N]"; exit 2 ;;
esac
MAIN=${MAIN:-src/main.clvr}
LINES=${LINES:-src}
mkdir -p "$STDTO"
[ -d "$STDTO/std" ] || cp -R "$STDFROM" "$STDTO/"
A=$B/$(basename "$SRC")
rm -rf "$A"; rsync -a --exclude out "$SRC" "$B/"
mkdir -p "$A/out"
cd "$A"
now() { perl -MTime::HiRes=time -e 'printf "%.4f\n", time'; }
best() { # best wall time of N runs of "$@"
  local b=999999 i=0 t0 t1
  while [ $i -lt $N ]; do
    t0=$(now); "$@" > /dev/null 2>&1 || { echo "FAILED: $*" >&2; return 1; }; t1=$(now)
    b=$(perl -e "printf '%.3f', ($t1 - $t0) < $b ? ($t1 - $t0) : $b")
    i=$((i + 1))
  done
  echo "$b"
}
lines=$(cat $(find $LINES -name '*.clvr') | wc -l | tr -d ' ')
c_front() { "$here/bin/cleverc" c $MAIN -o out/cc.c; }
l_front() { rm -rf "$B/lcache"; CLEVER_BUILD_CACHE=$B/lcache "$LEAN" c $MAIN -o out/lean.c; }
c_cold() { rm -rf "$B/ccache"; CLEVERC_CACHE=$B/ccache "$here/bin/cleverc" build $MAIN -o out/cc-exe; }
l_cold() { rm -rf "$B/lcache"; CLEVER_BUILD_CACHE=$B/lcache "$LEAN" c $MAIN --exe --release -o out/lean-exe; }
edit() { perl -pi -e "\$t = '$(now)'; $(printf '%s' "$EDIT" | sed 's/TAG/$t/')" $MAIN; }
c_edit() { edit; CLEVERC_CACHE=$B/ccache "$here/bin/cleverc" build $MAIN -o out/cc-exe; }
l_edit() { edit; CLEVER_BUILD_CACHE=$B/lcache "$LEAN" c $MAIN --exe --release -o out/lean-exe; }
echo "$app: $lines lines of .clvr in $LINES ($(find $LINES -name '*.clvr' | wc -l | tr -d ' ') files) + deps; best of $N, wall clock"
echo "machine: $(sysctl -n machdep.cpu.brand_string), $(sysctl -n hw.ncpu) cores; load average at start: $(sysctl -n vm.loadavg)"
a=$(best c_front); b=$(best l_front)
echo "  .clvr -> C             cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
a=$(best c_cold); b=$(best l_cold)
echo "  native exe, cold       cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
c_cold > /dev/null 2>&1; l_cold > /dev/null 2>&1
a=$(best c_edit); b=$(best l_edit)
grep -q 'TAG\|[0-9]\{10\}\.[0-9]' $MAIN || { echo "the edit did not apply"; exit 1; }
echo "  native exe, 1-line edit cleverc ${a}s   Lean clever ${b}s   speedup $(perl -e "printf '%.1f', $b / $a")x"
echo "  (Lean: \`$LEAN c $MAIN --exe --release\`, its build cache emptied for the cold build, warm for the edit;"
echo "   cleverc: \`bin/cleverc build $MAIN\` (split units, clang -O2 in parallel, .o cache by content))"
