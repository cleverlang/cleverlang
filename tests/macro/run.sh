#!/usr/bin/env bash
# Macros (SPEC-v3 §7.4):
#  * tests/macro/fields.clvr expands two `generate modAdd(..)` lines; the expansions equal the
#    checked-in fields.gen.clvr (`clever gen` prints them) and the program computes what the
#    Python model in tests/macro/model.py does, in the interpreter and through C;
#  * a stale fields.gen.clvr fails the build with a message naming `clever gen --update`,
#    which rewrites it;
#  * an expansion that declares a name not given in the arguments, or that contains
#    `generate`, is an error;
#  * `clever expand --derive tests/macro/derive.clvr` prints the impls `@derive` generates
#    (SPEC-v3 §3.6) as recorded in derive.expanded.txt.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$C" gen tests/macro/fields.clvr | diff -u tests/macro/fields.gen.clvr - \
  || { echo "macro: fields.gen.clvr differs from the expansions"; exit 1; }
"$C" fmt --check tests/macro/fields.gen.clvr
for call in "addP 1 2" "addP 18446744069414584320 1" "addP 18446744073709551615 18446744073709551615" \
            "addM 2305843009213693950 5" "addM 18446744073709551615 0"; do
  set -- $call
  want=$(python3 tests/macro/model.py "$@")
  got=$("$C" run tests/macro/fields.clvr "$@")
  [[ "$got" == "$want" ]] || { echo "macro: $call gave $got, the model says $want"; exit 1; }
done

cp tests/macro/fields.clvr "$tmp/fields.clvr"
sed 's/18446744069414584321u128/18446744069414584323u128/' tests/macro/fields.gen.clvr > "$tmp/fields.gen.clvr"
if "$C" check "$tmp/fields.clvr" 2> "$tmp/err"; then echo "macro: a stale .gen.clvr was accepted"; exit 1; fi
grep -q "fields.gen.clvr is out of date with the \`generate\` lines of .*fields.clvr; run \`clever gen --update" "$tmp/err" \
  || { echo "macro: unexpected error for a stale .gen.clvr:"; cat "$tmp/err"; exit 1; }
"$C" gen --update "$tmp/fields.clvr"
cmp -s "$tmp/fields.gen.clvr" tests/macro/fields.gen.clvr || { echo "macro: gen --update"; exit 1; }
"$C" check "$tmp/fields.clvr" >/dev/null

for bad in hidden_name recursive; do
  if "$C" gen "tests/macro/err_$bad.clvr" > /dev/null 2> "$tmp/err"; then echo "macro: err_$bad accepted"; exit 1; fi
  grep -qF "$(cat "tests/macro/err_$bad.err")" "$tmp/err" \
    || { echo "macro: err_$bad: got"; cat "$tmp/err"; exit 1; }
done
echo "macro: fields.gen.clvr is current; 5 calls as modelled; stale and bad expansions refused"

# `clever expand --derive` (SPEC-v3 §3.6): the derived impls as Clever text, as recorded
"$C" expand --derive tests/macro/derive.clvr | diff -u tests/macro/derive.expanded.txt - \
  || { echo "macro: expand --derive differs from derive.expanded.txt"; exit 1; }
"$C" expand tests/macro/derive.clvr --derive | cmp -s tests/macro/derive.expanded.txt - \
  || { echo "macro: expand F --derive"; exit 1; }
echo "macro: expand --derive prints the recorded impls"
