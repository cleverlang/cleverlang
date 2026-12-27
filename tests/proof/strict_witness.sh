#!/usr/bin/env bash
# `clever prove --strict`, and the counterexamples of refuted laws in the output and the manifest
# (SPEC-v1 §11.4; Clever/Proof/Prove.lean `cmdProve`, `findWitness`):
#   1. an unproven law: exit 0 by default, 4 with --strict, which names it; the manifest is the same;
#   2. every law proven: exit 0 with --strict, also with --verify and --incremental;
#   3. refuted laws: the least inputs in the message, and in the manifest as JSON; false and trap;
#   4. without a solver that runs, a law refuted by evaluation still fails as before;
#   5. a manifest with witnesses verifies, as does one without them (written before they existed).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
D=tests/proof/strict
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
# prove WANT-EXIT LOG ARGS..
prove() {
  local want=$1 log=$OUT/$2 code=0; shift 2
  "$CLEVER" prove "$@" --cache "$OUT/cache" >"$log" 2>&1 || code=$?
  [[ $code == "$want" ]] || { bad "clever prove $*: exit $code, want $want"; cat "$log"; }
}

prove 0 u.log "$D/unproven.clvr" -o "$OUT/u.json"
prove 4 us.log "$D/unproven.clvr" -o "$OUT/us.json" --strict
grep -qF 'clever prove --strict: 1 of 2 laws are not proven: open_law (unproven)' "$OUT/us.log" \
  || { bad "--strict does not say why"; cat "$OUT/us.log"; }
if grep -q -- --strict "$OUT/u.log"; then bad "the default run speaks of --strict"; fi
cmp "$OUT/u.json" "$OUT/us.json" || bad "--strict changes the manifest"
prove 0 uv.log "$D/unproven.clvr" --verify "$OUT/u.json"
prove 4 usv.log "$D/unproven.clvr" --verify "$OUT/u.json" --strict

prove 0 p.log --strict "$D/proven.clvr" -o "$OUT/p.json"
prove 0 pv.log "$D/proven.clvr" --verify "$OUT/p.json" --strict
prove 0 pi.log "$D/proven.clvr" --incremental --strict

prove 4 r.log "$D/refuted.clvr" -o "$OUT/r.json"
grep -E '^FAILED' "$OUT/r.log" | diff - "$D/refuted.expect" || bad "the counterexamples printed"
prove 4 rv.log "$D/refuted.clvr" --verify "$OUT/r.json"
grep -q '^manifest verified' "$OUT/rv.log" || { bad "a manifest with witnesses"; cat "$OUT/rv.log"; }
python3 - "$OUT/r.json" "$OUT/old.json" <<'PY' || bad "the witnesses in the manifest"
import json, sys
m = json.load(open(sys.argv[1]))
got = {e["name"]: (e["witness"], e["witness_kind"]) for e in m["laws"] if "witness" in e}
want = {
    "min_width": ({"vw": 383}, "false"),
    "div_self": ({"x": 0}, "trap"),
    "flag": ({"b": True, "x": 7}, "false"),
    "big": ({"x": 2**64 - 1}, "false"),
    "wide": ({"x": str(2**64 + 5)}, "false"),
    "dec.ensures.0": ({"x": 10}, "false"),
    "scripted": ({"a": 1, "b": 0}, "false"),
    "none_": ({}, "false"),
}
if repr(got) != repr({n: want[n] for n in got}) or got.keys() != want.keys():
    sys.exit(f"got  {got}\nwant {want}")
if any("witness" in e or "witness_kind" in e for e in m["laws"] if e["status"] != "failed"):
    sys.exit("a law that did not fail has a witness")
for e in m["laws"]:
    if e.pop("witness", None) is not None:
        e.pop("witness_kind")
        e["message"] = "false: the SAT solver found inputs for which the claim is false or traps"
json.dump(m, open(sys.argv[2], "w"))
PY
prove 4 ro.log "$D/refuted.clvr" --verify "$OUT/old.json"
grep -q '^manifest verified' "$OUT/ro.log" || { bad "a manifest without witnesses"; cat "$OUT/ro.log"; }

sed -n '/^law div_self/,/proof by bv/p' "$D/refuted.clvr" >"$OUT/one.clvr"
code=0
CLEVER_CADICAL=$OUT/no-such-solver "$CLEVER" prove "$OUT/one.clvr" -o "$OUT/one.json" --cache "$OUT/cache1" >"$OUT/one.log" 2>&1 || code=$?
[[ $code == 4 ]] && grep -Eq '^FAILED +div_self ' "$OUT/one.log" || { bad "no solver: exit $code"; cat "$OUT/one.log"; }

[[ $fail == 0 ]] || exit 1
echo "ok clever prove --strict; $(wc -l <"$D/refuted.expect" | tr -d ' ') refuted laws with their least inputs, printed and in the manifest"
