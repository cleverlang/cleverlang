#!/bin/sh
# False-positive guard: `cleverc check` over every program that must be accepted: the
# non-err tests/cases, lib/std and lib/crypto files, clever-sat, clever-json, and cleverc's
# own src/. Writes "OK name" / "REJ name: msg" lines to OUT (default out/pos.txt).
#   scripts/run_pos.sh [OUT]
here=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$here/out/pos.txt}
CL=${CLEVERLANG:-/Users/betterclever/projects/cleverlang}
projects=${CLEVER_PROJECTS:-/Users/betterclever/projects}
export here
mkdir -p "$(dirname "$out")"
list=$(mktemp) || exit 1
trap 'rm -f "$list"' EXIT
{
  find "$CL/tests/cases" -name '*.clvr' ! -name 'err_*' || exit 1
  # A nested package (e.g. std/src/sys) is not a public library module.
  for lib in "$CL/lib/std" "$CL/lib/crypto"; do
    find "$lib" -type d ! -path "$lib" -exec test -f '{}/clever.toml' \; -prune -o -name '*.clvr' -print || exit 1
  done
  printf '%s\n' "$projects/clever-sat/sat/main.clvr" "$projects/clever-json/src/json.clvr" "$here/src/main.clvr"
} > "$list"
tr '\n' '\0' < "$list" | xargs -0 -n1 -P "${JOBS:-4}" sh -c '
  if msg=$("$here/bin/cleverc" check "$1" 2>&1 >/dev/null); then echo "OK $1"
  else echo "REJ $1: $(printf "%s" "$msg" | grep -v "^$" | head -1 | cut -c1-160)"; fi
' _ | sed "s|$CL/||; s|$projects/||" | sort > "$out"
echo "OK: $(grep -c '^OK' "$out")  REJ: $(grep -c '^REJ' "$out")"
[ "$(grep -c '^OK ' "$out")" -eq "$(wc -l < "$list")" ]
