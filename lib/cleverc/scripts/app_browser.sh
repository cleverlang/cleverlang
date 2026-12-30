#!/bin/sh
# clever-browser (/Users/betterclever/projects/clever-browser, read-only; its TLS package's
# crypto dependency from the store of clever-tls13/vendor) built by cleverc and by the Lean
# `clever`, then both render the repository's local test pages in a mirror under $OUT
# (assets/ and tests/ copied; the renders write out/): PNG bytes, the `--dump` text and the
# render log (without its `ms` timing lines) are compared; also `tui --snapshot` of each page.
#   scripts/app_browser.sh             (default OUT=/tmp/cleverc-apps/browser)
here=$(cd "$(dirname "$0")/.." && pwd)
BR=${BROWSER:-/Users/betterclever/projects/clever-browser}
OUT=${OUT:-/tmp/cleverc-apps/browser}
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$OUT"
STORE=$OUT/leancache
[ -d "$STORE/store" ] || { mkdir -p "$STORE"; cp -R /Users/betterclever/projects/clever-tls13/vendor/store "$STORE/store"; }
(cd "$BR" && CLEVER_CACHE=$STORE CLEVERC_CACHE=$OUT/cache CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core} \
  "$here/bin/cleverc" build src/main.clvr -o "$OUT/clever-browser") || exit 1
[ -x "$OUT/lean-browser" ] || (cd "$BR" && CLEVER_CACHE=$STORE "$CLEVER" c src/main.clvr --exe -o "$OUT/lean-browser") || exit 1
same=0; n=0
for w in a b; do rm -rf "$OUT/m$w"; mkdir -p "$OUT/m$w/out"; cp -R "$BR/assets" "$BR/tests" "$OUT/m$w/"; done
for page in tests/acid_test.html tests/hostile_loop.html; do
  for mode in render dump tui; do
    for w in a b; do
      bin=$OUT/clever-browser; [ $w = b ] && bin=$OUT/lean-browser
      case $mode in
        render) (cd "$OUT/m$w" && timeout 600 "$bin" render "$page" out/p.png > out/stdout.txt 2>&1; echo "exit $?" >> out/stdout.txt);;
        dump) (cd "$OUT/m$w" && timeout 600 "$bin" render "$page" out/d.png --dump > out/dump.txt 2>&1; echo "exit $?" >> out/dump.txt);;
        tui) (cd "$OUT/m$w" && timeout 600 "$bin" tui "$page" --snapshot out/t.txt --cols 120 --rows 30 < /dev/null > out/tui.txt 2>&1; echo "exit $?" >> out/tui.txt);;
      esac
    done
    n=$((n + 1))
    ok=1
    # what differs between any two runs of one build is left out: the `ms ..` timing lines
    # and the nonce of an opaque origin (`(opaque, N, 0)`, fresh per document)
    for w in a b; do for f in "$OUT/m$w/out"/*.txt "$OUT/m$w/out"/*.ansi; do [ -f "$f" ] || continue
      grep -v '^ms ' "$f" | sed 's/opaque, [0-9]*/opaque, N/g' > "$f.t"; mv "$f.t" "$f"; done; done
    for f in $(cd "$OUT/mb/out" && ls); do cmp -s "$OUT/ma/out/$f" "$OUT/mb/out/$f" || ok=0; done
    [ "$(cd "$OUT/ma/out" && ls | tr '\n' ' ')" = "$(cd "$OUT/mb/out" && ls | tr '\n' ' ')" ] || ok=0
    if [ $ok = 1 ]; then same=$((same + 1)); echo "SAME $mode $page ($(cd "$OUT/ma/out" && ls | tr '\n' ' '))"; else echo "DIFF $mode $page"; fi
    for w in a b; do rm -rf "$OUT/m$w/out"; mkdir -p "$OUT/m$w/out"; done
  done
done
echo "clever-browser: $same / $n runs with identical outputs (PNG bytes, dumps, logs, snapshots)"
