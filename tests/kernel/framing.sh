#!/usr/bin/env bash
# Build with lake build clever before running this suite.
set -euo pipefail
export PATH="/usr/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."

clever=.lake/build/bin/clever
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env lean tests/kernel/frame_rules.lean

positive=tests/kernel/framing.clvr
negative=tests/kernel/framing_negative.clvr
"$clever" prove "$positive" -o "$out/positive.json" --cache "$out/cache" | tee "$out/positive.log"
for law in left_write_keeps_right left_writes_keep_right right_write_keeps_left framed_read \
    disjoint_write fillLeft.invariant.0 fillLeft.ensures.0 transformRight.invariant.0 \
    transformRight.ensures.0 ring_keeps_unread_tail empty_range_at_word_boundary \
    disjoint_no_endpoint_wrap adjacent_ranges_are_disjoint; do
  grep -Fq "proven (clever kernel)  $law " "$out/positive.log"
done

# Independently reproduce the proof manifest.
"$clever" prove "$positive" --verify "$out/positive.json" --cache "$out/cache" >"$out/verify.log"

if "$clever" prove "$negative" -o "$out/negative.json" --cache "$out/cache" >"$out/negative.log" 2>&1; then
  cat "$out/negative.log"
  echo "expected the overlapping and invalid claims to be refused" >&2
  exit 1
fi
cat "$out/negative.log"
grep -Fq 'proven (clever kernel)  overlap_changes_protected_byte ' "$out/negative.log"
for law in overlapping_write_refused invalid_range_reflexivity_refused overflowing_end_refused; do
  grep -Fq "FAILED         $law " "$out/negative.log"
done
grep -Fq 'FAILED         overlappingLoop.invariant.0  step:' "$out/negative.log"
