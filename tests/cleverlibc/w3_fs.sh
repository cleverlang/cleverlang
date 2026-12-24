#!/usr/bin/env bash
# w3_fs and w3_parse on both routes. On macOS also on an HFS+ image, whose timestamps are whole
# seconds: only the program's own count of its changes shows that a listing is old.
#   CLEVER=path tests/cleverlibc/w3_fs.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
clever=${CLEVER:-$PWD/.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'if [ -d "$tmp/hfs" ]; then hdiutil detach "$tmp/hfs" -quiet || true; fi; rm -rf "$tmp"' EXIT
cp tests/cleverlibc/w3_fs.clvr tests/cleverlibc/w3_parse.clvr "$tmp"
printf '[deps]\nstd = { path = "%s/lib/std" }\n' "$PWD" >"$tmp/clever.toml"
pids=()
for f in w3_fs w3_parse; do
  "$clever" c "$tmp/$f.clvr" --exe -o "$tmp/$f.native" & pids+=($!)
  "$clever" c "$tmp/$f.clvr" --exe --via-c -o "$tmp/$f.c" & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
roots=("$tmp") long=()
if [ "$(uname)" = Darwin ]; then
  long=(long)
  mkdir "$tmp/hfs"
  hdiutil create -size 20m -fs HFS+ -volname w3fs "$tmp/hfs.dmg" -quiet
  hdiutil attach "$tmp/hfs.dmg" -mountpoint "$tmp/hfs" -nobrowse -quiet
  roots+=("$tmp/hfs")
fi
for route in native c; do
  for root in "${roots[@]}"; do
    mkdir "$root/$route"
    CLEVER_ROOT=$root/$route "$tmp/w3_fs.$route" ${long[@]+"${long[@]}"} ||
      { echo "FAIL w3_fs $route in $root: check $?"; exit 1; }
  done
  # 40 numbers of 1,000,000 digits: 80 s when the time is quadratic
  timeout 10 "$tmp/w3_parse.$route" || { echo "FAIL w3_parse $route: $?"; exit 1; }
done
