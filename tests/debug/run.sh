#!/usr/bin/env bash
# Debug information (SPEC-v3 §6.6, docs/guides/DEBUGGING.md):
#   1. `clever c -g` puts a `#line` to sum.clvr before every line of a statement's C;
#   2. `clever c -g --exe` of sum.clvr prints what `clever run` prints; under lldb (when
#      installed) a breakpoint at sum.clvr:6 stops there, `next` steps to the loop header
#      (line 5) and back to line 6, the locals `acc` and `i` read 0 then 1, and the
#      backtrace names sum.clvr:12 in `main`; a breakpoint on the function stops at line 4;
#   3. the trap of trap.clvr (a division by zero at line 10) stops lldb at trap.clvr:10, and
#      `clever js -g` puts it in the stack trace under `node --enable-source-maps`;
#   4. `clever wasm -g`: the module has `.debug_line` and its function names;
#   5. the differential run with `-g` (C, wasm, JS) gives the answers of the normal one.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
fail() { echo "debug: $*"; exit 1; }

"$C" c -g tests/debug/sum.clvr -o "$out/sum.c"
grep -q "^#line 6 \".*sum.clvr\"$" "$out/sum.c" || fail "no #line 6 in the C of clever c -g"
echo "ok   clever c -g: #line directives"

# an expression body and a block's tail value have their own lines: the overflow checks of
# `sq`, of the `val` in `ratio` and of `narrow` are under `#line 5`, `8` and `12`, the
# division trap of `ratio`'s tail under `#line 9`
"$C" c -g tests/debug/expr.clvr -o "$out/expr.c"
traplines() { awk -v r="$1" '/^#line /{l=$2} index($0, r) && /__builtin_trap/{printf "%s ", l}' "$out/expr.c"; }
[[ $(traplines "/* overflow */") == "5 8 12 " ]] || fail "the overflow traps of expr.clvr are at '$(traplines "/* overflow */")', want '5 8 12 '"
[[ $(traplines "/* division by zero */") == "9 " ]] || fail "the division trap of expr.clvr is at '$(traplines "/* division by zero */")', want '9 '"
echo "ok   clever c -g: #line for expression bodies and tail values"

"$C" c -g tests/debug/sum.clvr --exe -o "$out/sum"
"$C" c -g tests/debug/trap.clvr --exe -o "$out/trap"
want=$("$C" run tests/debug/sum.clvr main </dev/null)
got=$("$out/sum" </dev/null)
[[ "$want" == "$got" ]] || fail "the -g executable prints '$got', clever run '$want'"
echo "ok   clever c -g --exe: same output as clever run"

lines() { grep -o "at $1:[0-9]*" | sed 's/.*://' | tr '\n' ' '; }
if command -v lldb >/dev/null 2>&1; then
  log=$(cd "$out" && timeout 120 lldb --batch -o "settings set target.input-path /dev/null" \
    -o "b sum.clvr:6" -o run -o "frame variable" -o next -o next -o "frame variable" -o bt \
    -o "breakpoint delete 1" -o c ./sum 2>&1 || true)
  # the breakpoint as set and the stop there (6, 6); `next` to the header (5) and back (6);
  # the backtrace (6, then 12)
  stops=$(printf '%s\n' "$log" | lines sum.clvr)
  [[ "$stops" == "6 6 5 6 6 12 " ]] || fail "lldb stopped at sum.clvr lines '$stops', want '6 6 5 6 6 12 '"
  printf '%s\n' "$log" | grep -q '_acc = 0$' || fail "lldb: no acc = 0 at the first stop"
  printf '%s\n' "$log" | grep -q '_i = 1$' || fail "lldb: no i = 1 after one iteration"
  # a breakpoint on the C function of `sumTo` stops at its first statement (line 4)
  fn=$(grep -o 'clv_f[0-9]*_sumTo' "$out/sum.c" | head -n 1)
  log=$(cd "$out" && timeout 120 lldb --batch -o "settings set target.input-path /dev/null" \
    -o "b $fn" -o run ./sum 2>&1 || true)
  printf '%s\n' "$log" | lines sum.clvr | grep -q '^4 4 $' \
    || fail "lldb: b $fn does not stop at sum.clvr:4: $(printf '%s\n' "$log" | lines sum.clvr)"
  log=$(cd "$out" && timeout 120 lldb --batch -o "settings set target.input-path /dev/null" \
    -o run -o bt ./trap 2>&1 || true)
  printf '%s\n' "$log" | lines trap.clvr | grep -q '^10 ' \
    || fail "lldb: the trap does not stop at trap.clvr:10: $(printf '%s\n' "$log" | lines trap.clvr)"
  echo "ok   lldb: break, step, locals, backtrace and trap at the .clvr lines"
else
  echo "skip lldb (not installed)"
fi

if command -v node >/dev/null 2>&1; then
  "$C" js -g tests/debug/trap.clvr -o "$out/trap.mjs"
  cat > "$out/run.mjs" <<'JS'
const m = (await import("./trap.mjs")).instantiate();
try { m.api.boom(45n); } catch (e) { console.log(e.stack); }
JS
  st=$(cd "$out" && node --enable-source-maps run.mjs)
  printf '%s\n' "$st" | grep -q 'trap.clvr:10:' || fail "the JS trap's stack does not name trap.clvr:10: $st"
  echo "ok   clever js -g: the trap's stack trace names trap.clvr:10"
fi

"$C" wasm -g tests/debug/trap.clvr -o "$out/trap.wasm" || fail "clever wasm -g failed"
grep -qa ".debug_line" "$out/trap.wasm" || fail "no .debug_line in the -g wasm"
grep -qa "boom" "$out/trap.wasm" || fail "no function names in the -g wasm"
echo "ok   clever wasm -g: DWARF lines and names"

# 5. every program of the differential run, built with `-g` (`tools/difftest.py
#    --debug-info`: C, wasm and JS), gives the same answers
python3 tools/difftest.py --debug-info --under tests/cases,examples --targets c,wasm,js --jobs "${DEBUG_JOBS:-8}" \
  | tail -n 1
