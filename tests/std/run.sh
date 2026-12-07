#!/usr/bin/env bash
# The standard library's own laws (SPEC-v3 §17): `clever test` of every `law` written in a
# module of lib/std, each on generated inputs; the math module's accuracy bounds. The modules' behaviour on every target is in
# tests/cases/std_* (the differential run, with the same laws on chosen inputs).
#
#   tests/std/run.sh [N]        (N generated inputs per law, default 60; needs lake build)
#   tests/std/run.sh --proofs   only `clever prove` of the modules with proofs (minutes; the
#                               full tier's section)
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=.lake/build/bin/clever
fail=0
if [[ ${1:-} == --proofs ]]; then
  # every law of lib/std with a proof is proven, by Clever's kernel or by Lean (`clever prove`;
  # docs/guides/PROOF_STATUS.md lists them): hash.clvr and hashmap.clvr (SPEC-v3 §17.11), the
  # searches of collections.clvr (§17.4), UTF-8 in strings.clvr (§17.2), unix_roundtrip in time.clvr
  # (§17.6); the others are tested
  for f in lib/std/src/hash/hash.clvr lib/std/src/collections/hashmap.clvr lib/std/src/collections/collections.clvr lib/std/src/strings/strings.clvr lib/std/src/time/time.clvr; do
    out=$("$CLEVER" prove "$f" 2>&1) || true
    rm -f "${f%.clvr}.proofs.json"
    for l in $(awk '/^law /{n=$2; sub(/\(.*/, "", n)} /^  proof by/{if (n != "") print n; n=""}' "$f"); do
      if grep -q "^proven.* $l " <<<"$out"; then echo "ok   $f: $l proven"; else
        echo "FAIL $f: $l not proven"; grep " $l " <<<"$out" | head -2; fail=1; fi
    done
  done
  [[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
  exit 0
fi
N=${1:-60}
# one `clever test` per law, in parallel under the suite's core pool (tools/par.py)
law() {  # law FILE NAME: the line of one law
  local out
  if out=$("$CLEVER" test "$1" --law "$2" --n "$N" 2>&1) && grep -qF "ok law $2 " <<<"$out"; then
    echo "ok   $1: $2"
  else
    echo "FAIL $1: $2"
    echo "$out" | tail -5
    return 1
  fi
}
export -f law
export CLEVER N
{
  for f in lib/std/src/*.clvr lib/std/src/*/*.clvr; do
    for l in $(sed -n 's/^law \([A-Za-z0-9_]*\).*/\1/p' "$f"); do echo "law $f $l"; done
  done
  # @derive(Codec<Json>) (SPEC-v3 §17.5): the Codec laws of the derived impls of std_json's records
  for l in 'Codec<Json>.roundtrip<Point>' 'Codec<Json>.canonical<Point>' 'Codec<Json>.roundtrip<User>' \
    'Codec<Json>.canonical<User>'; do echo "law tests/cases/std_json.clvr '$l'"; done
  # the Eq and Ord laws of String and Bytes (Clever/Prelude/ord_text.clvr, SPEC-v3 §2.13): proven
  # in the Lean model (`clever_text_laws`, docs/guides/PROOF_STATUS.md), and tested here too, on a
  # program that sorts strings
  for T in String Bytes; do
    for l in "Eq.reflexive<$T>" "Eq.symmetric<$T>" "Eq.transitive<$T>" "Ord.consistent<$T>" \
      "Ord.antisymmetric<$T>" "Ord.leTransitive<$T>"; do echo "law tests/cases/std_collections.clvr '$l'"; done
  done
  # the same laws on strings of up to 3 letters of "ab", which are equal about 1 time in 9, so
  # transitivity and antisymmetry are exercised (on random strings they hold vacuously)
  for l in tiny_text_eq_ord tiny_bytes_eq_ord; do echo "law tests/cases/std_collections.clvr $l"; done
  # lib/crypto's laws with no proof (docs/guides/PROOF_STATUS.md calls them tested; the proven
  # ones are checked by tests/kernel and proofs/: rot8_is_rotl since 2026-11-22, by
  # tests/crypto/sha2_proofs.py); none at present
  for f in lib/crypto/src/*/*.clvr; do
    for l in $(awk '/^law /{if (n != "") print n; n=$2; sub(/\(.*/, "", n); next}
        /^  proof by/{n=""} END{if (n != "") print n}' "$f"); do echo "law $f $l"; done
  done
  # HashMap's whole-table laws (SPEC-v3 §17.11), stated in tests/cases/std_hashmap.clvr
  for l in hm_model hm_get_after_set hm_get_after_remove hm_len_new_key hm_iter_once; do
    echo "law tests/cases/std_hashmap.clvr $l"
  done
} | python3 tools/par.py || fail=1
# strings.clvr / floattext.clvr (SPEC-v3 §17.2): the power-of-ten tables and the prelude's UTF-8
# state machine match their generators, and the fast paths (Schubfach, Eisel-Lemire, the
# eight-digit blocks, the validator, the parsers) agree with their references on many inputs,
# compiled natively (tests/std/textcheck; `textcheck all` adds the exhaustive sweeps)
python3 tests/models/floattext_tables.py check || fail=1
python3 tests/models/utf8_dfa.py check || fail=1
mkdir -p out/textcheck
if "$CLEVER" c tests/std/textcheck.clvr -o out/textcheck/textcheck.c && \
   ${CC:-clang} -O2 -w out/textcheck/textcheck.c tests/std/textcheck.c -o out/textcheck/textcheck && \
   out/textcheck/textcheck quick; then echo "ok   tests/std/textcheck"; else echo "FAIL tests/std/textcheck"; fail=1; fi
# math.clvr: the 2/pi table, and every function within its documented bound on random inputs
python3 tests/models/mathref.py check || fail=1
python3 tests/models/mathref.py bound 300 || fail=1
[[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
