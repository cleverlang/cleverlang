#!/usr/bin/env bash
# Exercise the 0.3.0 host ABI against the same reference that exports its runtime.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
ref=${CLEVERLANG:?set CLEVERLANG to the reference checkout}
export CLEVER_REAL=${CLEVER:-$ref/.lake/build/bin/clever}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/stage2/cleverc-core}
export CLEVER_PRELUDE="$ref/Clever/Prelude"
work=$(mktemp -d)
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
export CLEVER_RUNTIME="$work/runtime"
"$CLEVER_REAL" runtime "$CLEVER_RUNTIME" >/dev/null
cc="$here/bin/cleverc"
std="$ref/lib/std"
"$cc" check "$std/src/io/scan.clvr" --std "$std"
"$cc" lib "$std/src/io/scan.clvr" --std "$std" -o "$work/scan.c"
"${CC:-clang}" -std=gnu11 -fblocks -w -I"$CLEVER_RUNTIME" -c "$work/scan.c" -o "$work/scan.o"

# Each failure must be a normal compiler diagnostic, including in a package named std.
reject() {
  local file=$1 expected=$2
  if "$cc" check "$file" --std "$std" > "$work/error" 2>&1; then
    echo "unexpected acceptance of $file" >&2
    exit 1
  else
    [ "$?" = 1 ] && grep -F -- "$expected" "$work/error" || { cat "$work/error" >&2; exit 1; }
  fi
}
for file in "$ref"/tests/cases/err_sys_*.clvr; do
  reject "$file" "$(cat "${file%.clvr}.err")"
done
pkg="$ref/tests/packages/errors/sys_std"
reject "$pkg/main.clvr" "$(cat "$pkg/expect.err")"
for imp in 'import std.sys.*' 'public import std.sys.*' 'import std.sys.{ioArgCount}'; do
  printf '%s\nfun ok(): U64 = 1u64\n' "$imp" > "$work/import.clvr"
  reject "$work/import.clvr" 'has no module `sys`'
done

# An ordinary package named std cannot opt into the private module either.
mkdir "$work/pretend"
printf '[package]\nname = "std"\n' > "$work/pretend/clever.toml"
printf 'package std\nimport std.sys.*\nfun ok(): U64 = 1u64\n' > "$work/pretend/main.clvr"
reject "$work/pretend/main.clvr" 'has no module `sys`'

# A shared name view and a mutable destination view both have nonzero offsets.
mkdir "$work/data"
printf excluded > "$work/data/other"
cat > "$work/subview.clvr" <<'CLVR'
fun cpus(a: &Args): U64 = a.cpus()
fun main(io: Io): U8 {
  val (out, err, inp, fs0, clock, rng, net, args) = io
  var fs = fs0
  val path = b"!other?"
  var dst = b"[....]"
  val h = fs.scanOpen(0u64, b"data")
  if (h >> 63 != 0u64) { return 1u8 }
  val n = fs.scanReadFile(h, path.sub(1u64, 5u64), dst.sub(1u64, 4u64))
  if (fs.scanClose(h) != 0u64 || n != 4u64 || dst != b"[excl]") { return 2u8 }
  out.println(dst)
  if (cpus(args) > 0u64) { 0u8 } else { 3u8 }
}
CLVR
"$cc" exe "$work/subview.clvr" -o "$work/subview"
CLEVER_ROOT="$work" "$work/subview"

# The reference builds a directory tree and compares scan-direct and scan-fused
# with its interpreter. Route native builds through cleverc, using only the export.
export SHIM_LOG="$work/builds"
CLEVER="$here/scripts/clever_cc_shim.sh" bash "$ref/tests/io/scan-fused.sh"
for test in scan-direct scan-fused; do
  grep -q "^cleverc: .*/$test.clvr " "$SHIM_LOG"
done
