#!/usr/bin/env bash
# Regression checks for honest `clever trust` and `clever.lock` (Item 5):
# - `unsafe_buf.clvr` and `hashmap.clvr` report `assumed  unsafe code` in `clever trust`
# - `monoProven` does not claim `.mono` theorems were proven on failed/unproven/kernel-only manifests
# - `Report.lawStatuses` checks `source_sha256` for Clever kernel verdicts
# - every `declassify` the build uses is an `assumed` row, in the text and in the JSON report
# - `clever.lock` records `unsafe fun`, `unsafe { .. }` blocks, `RawPtr` ops, and `resizeUninit`
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/trust-unsafe
rm -rf "$OUT"
mkdir -p "$OUT"
bad=0

# 1. `tests/cases/unsafe_buf.clvr` reports unsafe fun, unsafe block, and RawPtr ops
"$CLEVER" trust tests/cases/unsafe_buf.clvr --no-env > "$OUT/unsafe_buf.txt"
"$CLEVER" trust tests/cases/unsafe_buf.clvr --no-env --json > "$OUT/unsafe_buf.json"
if ! grep -q "unsafe code" "$OUT/unsafe_buf.txt" \
   || ! grep -q "unsafe fun" "$OUT/unsafe_buf.txt" \
   || ! grep -q "unsafe block" "$OUT/unsafe_buf.txt" \
   || ! grep -q "RawPtr ops" "$OUT/unsafe_buf.txt"; then
  echo "FAIL [unsafe_buf]: missing unsafe code details in trust report:"
  cat "$OUT/unsafe_buf.txt"
  bad=1
else
  echo "ok   [unsafe_buf]: clever trust reports unsafe fun, unsafe block, RawPtr ops"
fi

# 2. `tests/cases/std_hashmap.clvr` (uses lib/std/hashmap.clvr) reports resizeUninit / unsafe block
"$CLEVER" trust tests/cases/std_hashmap.clvr --no-env > "$OUT/hashmap.txt"
if ! grep -q "unsafe code" "$OUT/hashmap.txt" \
   || ! grep -q "resizeUninit" "$OUT/hashmap.txt"; then
  echo "FAIL [std_hashmap]: missing unsafe code / resizeUninit in trust report:"
  cat "$OUT/hashmap.txt"
  bad=1
else
  echo "ok   [std_hashmap]: clever trust reports unsafe code and resizeUninit"
fi

# 3. `monoProven` must NOT claim `.mono` theorems were proven for kernel-only / unproven / failed manifests
cat > "$OUT/mono_kernel_only.clvr" <<'EOF'
fun <T> id_(x: T): T = x
export fun useId(x: U64): U64 = id_<U64>(x)
law id_ok(x: U64): useId(x) == x
  proof by bv
EOF
"$CLEVER" prove "$OUT/mono_kernel_only.clvr" -o "$OUT/mono_kernel_only.proofs.json" --cache "$OUT/cache" > "$OUT/mono.prove.log" 2>&1
"$CLEVER" trust "$OUT/mono_kernel_only.clvr" --use-proofs "$OUT/mono_kernel_only.proofs.json" --no-env > "$OUT/mono_kernel_only.trust.txt"
if grep -q "proven.*mono instances" "$OUT/mono_kernel_only.trust.txt" \
   || ! grep -q "mono instances.*not checked" "$OUT/mono_kernel_only.trust.txt"; then
  echo "FAIL [monoProven]: kernel-only manifest falsely claimed .mono theorems were proven:"
  cat "$OUT/mono_kernel_only.trust.txt"
  bad=1
else
  echo "ok   [monoProven]: kernel-only manifest keeps mono instances in assumed"
fi

# 4. `Report.lawStatuses` checks `source_sha256` for Clever kernel verdicts
sed 's/"source_sha256": "sha256:[0-9a-f]*"/"source_sha256": "sha256:0000000000000000000000000000000000000000000000000000000000000000"/' \
  "$OUT/mono_kernel_only.proofs.json" > "$OUT/mono_bad_hash.proofs.json"
"$CLEVER" trust "$OUT/mono_kernel_only.clvr" --use-proofs "$OUT/mono_bad_hash.proofs.json" --no-verify --no-env > "$OUT/mono_bad_hash.trust.txt"
if grep -q "proven     laws" "$OUT/mono_bad_hash.trust.txt" \
   || ! grep -q "stale 1" "$OUT/mono_bad_hash.trust.txt"; then
  echo "FAIL [source_sha256]: mismatched source_sha256 did not mark Clever kernel verdict stale:"
  cat "$OUT/mono_bad_hash.trust.txt"
  bad=1
else
  echo "ok   [source_sha256]: mismatched source_sha256 marks Clever kernel verdict stale"
fi

# 5. `clever.lock` records unsafe fun, unsafe block hash, RawPtr ops, and resizeUninit for deps
mkdir -p "$OUT/ws/dep" "$OUT/ws/app"
cat > "$OUT/ws/dep/clever.toml" <<'EOF'
[package]
name = "udep"
EOF
cat > "$OUT/ws/dep/lib.clvr" <<'EOF'
package udep

unsafe fun rawHelper(n: U64): U64 {
  val (p, p0) = alloc(8u64)
  var perm = p0
  store<U64>(p, 0u64, n, perm)
  val v = load<U64>(p, 0u64, perm)
  free(p, perm)
  v
}

fun depUse(n: U64): U64 {
  var b = Buf<U64>()
  unsafe { b.resizeUninit(1u64, 0u64) }
  b[0u64] = unsafe { rawHelper(n) }
  b[0u64]
}
EOF
cat > "$OUT/ws/app/clever.toml" <<'EOF'
[package]
name = "uapp"

[deps]
udep = { path = "../dep" }
EOF
cat > "$OUT/ws/app/main.clvr" <<'EOF'
package uapp
import udep.depUse

export fun run(n: U64): U64 = depUse(n)
EOF
"$CLEVER" lock "$OUT/ws/app" --accept > "$OUT/lock.out" 2>&1
if ! grep -q "  unsafe udep::rawHelper fun code=sha256:" "$OUT/ws/app/clever.lock" \
   || ! grep -q "  unsafe udep::depUse#block1 block hash=sha256:" "$OUT/ws/app/clever.lock" \
   || ! grep -q "  unsafe udep::rawHelper.rawAlloc rawptr" "$OUT/ws/app/clever.lock" \
   || ! grep -q "  unsafe udep::depUse.resizeUninit uninit" "$OUT/ws/app/clever.lock"; then
  echo "FAIL [clever.lock]: missing expected unsafe entries in clever.lock:"
  cat "$OUT/ws/app/clever.lock"
  bad=1
else
  echo "ok   [clever.lock]: records unsafe fun, unsafe block hash, RawPtr ops, and resizeUninit"
fi

# 6. `declassify` sites: own functions, generic ones included
cat > "$OUT/declass.clvr" <<'EOF'
export fun leak(k: Secret<U64>): U64 = declassify(k)
fun <T> open_(k: Secret<U64>, x: T): U64 {
  declassify(k)
}
export fun viaGeneric(k: Secret<U64>): U64 = open_<U32>(k, 1u32)
export fun quiet(k: Secret<U64>): Secret<U64> = k
EOF
"$CLEVER" trust "$OUT/declass.clvr" --no-env > "$OUT/declass.txt"
"$CLEVER" trust "$OUT/declass.clvr" --no-env --json > "$OUT/declass.json"
cat > "$OUT/declass.py" <<'EOF'
import json, sys
rows = [r for r in json.load(open(sys.argv[1]))["rows"] if r["label"] == "declassify"]
ok = len(rows) == 1 and rows[0]["section"] == "assumed" and \
    [(i["function"], i["line"]) for i in rows[0]["items"]] == [("leak", 1), ("open_<U32>", 2)]
sys.exit(0 if ok else 1)
EOF
if ! grep -Eq "declassify +2 " "$OUT/declass.txt" \
   || ! grep -Fq "leak ($OUT/declass.clvr:1:" "$OUT/declass.txt" \
   || ! grep -Fq "open_<U32> ($OUT/declass.clvr:2:" "$OUT/declass.txt" \
   || ! python3 "$OUT/declass.py" "$OUT/declass.json"; then
  echo "FAIL [declassify]: the trust report does not list the declassify sites:"
  cat "$OUT/declass.txt"
  bad=1
elif grep -q declassify "$OUT/unsafe_buf.txt"; then
  echo "FAIL [declassify]: listed for a program without one"; bad=1
else
  echo "ok   [declassify]: clever trust lists every site, text and JSON"
fi

exit $bad
