#!/bin/sh
# zeclever (/Users/betterclever/projects/zeclever, read-only): its test entry point
# (tests/tests.clvr) built by cleverc and by the Lean `clever`, run on every fixture command of
# its README (except `live-peer`, which needs the network, and inputs the README produces
# first under out/). Each command runs in a fresh copy of fixtures/ for each build; stdout and
# the exit code are compared. Also the CLI's usage text.
#   scripts/app_zeclever.sh           results in $OUT (default /tmp/cleverc-apps/zeclever)
here=$(cd "$(dirname "$0")/.." && pwd)
Z=${ZECLEVER:-/Users/betterclever/projects/zeclever}
OUT=${OUT:-/tmp/cleverc-apps/zeclever}
A=$OUT/tests; B=$OUT/lean/tests
[ -x "$A" ] && [ -x "$B" ] || { echo "build $A (cleverc) and $B (Lean) first"; exit 2; }
same=0; diff=0; n=0
# The groth16-fields example continues with a pipe to cmp on the next line.
# Strip the continuation before parsing its input path.
grep -o '^out/zeclever/tests.*' "$Z/README.md" | grep -Ev 'live-peer|< out/' |
  sed 's/[[:space:]]*\\$//' | sort -u > "$OUT/cmds.txt"
while IFS= read -r line; do
  args=$(printf '%s' "$line" | sed 's|^out/zeclever/tests||; s|<.*||')
  inp=$(printf '%s' "$line" | sed -n 's|.*< *||p')
  for w in a b; do
    rm -rf "$OUT/run$w"; mkdir -p "$OUT/run$w/out/zeclever"; cp -R "$Z/fixtures" "$OUT/run$w/fixtures"
  done
  if [ -n "$inp" ]; then
    (cd "$OUT/runa" && timeout 1200 "$A" $args < "$inp" > ../a.out 2>&1); ea=$?
    (cd "$OUT/runb" && timeout 1200 "$B" $args < "$inp" > ../b.out 2>&1); eb=$?
  else
    (cd "$OUT/runa" && timeout 1200 "$A" $args < /dev/null > ../a.out 2>&1); ea=$?
    (cd "$OUT/runb" && timeout 1200 "$B" $args < /dev/null > ../b.out 2>&1); eb=$?
  fi
  n=$((n + 1))
  if [ "$ea" = 0 ] && [ "$eb" = 0 ] && cmp -s "$OUT/a.out" "$OUT/b.out"; then
    same=$((same + 1)); echo "SAME (exit $ea, $(wc -l < "$OUT/a.out" | tr -d ' ') lines) $line"
  else
    diff=$((diff + 1)); echo "DIFF (exit $ea vs $eb) $line"; diff "$OUT/a.out" "$OUT/b.out" | head -5
  fi
done < "$OUT/cmds.txt"
echo "zeclever tests: $same / $n identical (stdout and exit code), $diff differ"
# the CLI (main.clvr) on the README's fixture commands, and its usage text
cs=0; cn=0
grep -o '^out/zeclever/zeclever [^|]*< fixtures/[^ ]*' "$Z/README.md" | sort -u > "$OUT/cli.txt"
echo "out/zeclever/zeclever" >> "$OUT/cli.txt"
while IFS= read -r line; do
  args=$(printf '%s' "$line" | sed 's|^out/zeclever/zeclever||; s|<.*||')
  inp=$(printf '%s' "$line" | sed -n 's|.*< *||p'); [ -n "$inp" ] || inp=/dev/null
  for w in a b; do rm -rf "$OUT/run$w"; mkdir -p "$OUT/run$w/out/zeclever"; cp -R "$Z/fixtures" "$OUT/run$w/fixtures"; done
  (cd "$OUT/runa" && timeout 1200 "$OUT/zeclever" $args < "$inp" > ../a.out 2>&1); ea=$?
  (cd "$OUT/runb" && timeout 1200 "$OUT/lean/zeclever" $args < "$inp" > ../b.out 2>&1); eb=$?
  cn=$((cn + 1))
  if [ "$ea" = "$eb" ] && [ "$ea" -lt 124 ] && cmp -s "$OUT/a.out" "$OUT/b.out"; then cs=$((cs + 1)); echo "SAME (exit $ea) $line"; else echo "DIFF (exit $ea vs $eb) $line"; fi
done < "$OUT/cli.txt"
echo "zeclever CLI: $cs / $cn identical"
[ "$n" -gt 0 ] && [ "$diff" = 0 ] && [ "$cn" -gt 0 ] && [ "$cs" = "$cn" ]
