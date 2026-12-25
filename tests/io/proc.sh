#!/usr/bin/env bash
# SPEC-v3 §4.4 "Processes": `Fs.spawn`, `Fs.procWait`, `Fs.procKill` natively
# (runtime/clever_io.c). tests/io/proc.clvr starts itself as a child (all streams piped), `sh`
# with environment changes and a working directory, a missing program and a missing
# directory (the `x` / `y` messages, status 255), and `sleep` (try-wait, kill, 128 + 9); its
# standard output must equal tests/io/proc.out. Then: without CLEVER_ROOT=/ (a confined
# root) every spawn answers fsFail, and the interpreter has no processes.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=$PWD/out/io/proc
rm -rf "$OUT"
mkdir -p "$OUT"
fail() { echo "io proc: $*"; exit 1; }
"$CLEVER" c tests/io/proc.clvr --exe ${ROUTE:---llvm} -o "$OUT/proc"
(cd /tmp && CLEVER_ROOT=/ "$OUT/proc" "$OUT/proc" > "$OUT/native.out") || fail "native run failed"
cmp "$OUT/native.out" tests/io/proc.out || { diff "$OUT/native.out" tests/io/proc.out; fail "native output differs"; }
# a confined root: nothing starts
(cd "$OUT" && "$OUT/proc" "$OUT/proc" > "$OUT/confined.out") || fail "confined run failed"
grep -q '^spawn failed$' "$OUT/confined.out" || fail "a confined root started a process"
[ "$(grep -c 'fsFail' "$OUT/confined.out")" -ge 8 ] || fail "confined: expected fsFail answers"
# the interpreter: no processes
"$CLEVER" run tests/io/proc.clvr main -- /bin/true > "$OUT/interp.out" 2>&1 || true
grep -q '^spawn failed$' "$OUT/interp.out" || { cat "$OUT/interp.out"; fail "the interpreter started a process"; }
echo "io proc: ok"
