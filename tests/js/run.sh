#!/usr/bin/env bash
# The JS target (SPEC-v3 §11.1–§11.3). tools/difftest.py runs every program on the `js`
# target; this script checks what the table does not:
#  * runtime/clever_rt.mjs is a valid ES module, and every emitted module of this script
#    passes `node --check`;
#  * the module run as a script (`node f.mjs FN ARGS...`) prints what `clever run` prints,
#    10^4-deep recursion and stack overflow (tests/js/deep.clvr) included; `clever js`
#    refuses a program that is only `main(io: Io)`, and script mode explains `main`;
#  * the typed API (`instantiate(..).api`: number, bigint, Uint8Array) of tests/js/api.clvr
#    against BigInt arithmetic in tests/js/api_test.mjs, traps as `CleverTrap` with the
#    interpreter's reason;
#  * the w32 legalization in the reference semantics: `clever run --target js` (the
#    interpreter on the Flow `clever js` prints) on the programs that exercise limbs,
#    narrow widths, signed ops, the heap and floats (SPEC-v3 §5.7), compared with their
#    .expect files, trap reasons included (difftest target `interp-w32`);
#  * `clever flow --target w32` prints the legalized module, and `clever wgsl` fails as
#    SPEC-v3 §5.8 says.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
out=out/js
mkdir -p "$out"

"$NODE" --check runtime/clever_rt.mjs

"$C" js tests/js/api.clvr -o "$out/api.mjs"
"$NODE" --check "$out/api.mjs"
"$NODE" tests/js/api_test.mjs "$out/api.mjs"

# the module as a script: `node api.mjs FN ARGS...` prints what `clever run` prints, with
# the same exit code (0, or 3 after a trap)
while IFS='|' read -r fn args; do
  # `$args` is split into words on purpose; `set -f` keeps an argument like `[1,2,250]` from
  # being read as a glob (a file named `0` in the working directory turned it into `0`)
  # shellcheck disable=SC2086
  set +e -f
  want=$("$C" run tests/js/api.clvr "$fn" $args); wc=$?
  got=$("$NODE" "$out/api.mjs" "$fn" $args); gc=$?
  set -e +f
  if [[ "$want" != "$got" || $wc != "$gc" ]]; then
    echo "script $fn $args: node printed '$got' (exit $gc), clever run '$want' (exit $wc)"; exit 1
  fi
done <<'CALLS'
add8|200 100
neg32|-5
neg32|-2147483648
mul64|3 0xffffffffffffffff
sub64|-9223372036854775808 1
mul128|0xffffffffffffffffffffffffffffffff 0xffffffffffffffffffffffffffffffff
div128|340282366920938463463374607431768211455 7
div128|7 0
shr128|0x80000000000000000000000000000000 127
isOdd|1_000_001
not|true
addChecked|4294967295 1
sumBytes|[1,2,250]
reverse|[1,2,3,4,5]
extend|[10,11] 3
hyp64|3 4
hyp64|f64:0x7ff0000000000001 1
mad32|0.1 3 -0.3
floor32|-2147483648.5
floor32|2147483648
CALLS
echo "ok script entry"

# deep recursion in script mode (SPEC-v3 §11.7): 10^4 deep as `clever run`, and the engine's
# stack exhaustion is the trap `stack overflow` (exit 3), not an uncaught RangeError
"$C" js tests/js/deep.clvr -o "$out/deep.mjs"
for n in 10000 10000000; do
  set +e
  want=$("$C" run tests/js/deep.clvr deep "$n"); wc=$?
  got=$("$NODE" "$out/deep.mjs" deep "$n" 2>&1); gc=$?
  set -e
  if [[ "$want" != "$got" || $wc != "$gc" ]]; then
    echo "script deep $n: node printed '$got' (exit $gc), clever run '$want' (exit $wc)"; exit 1
  fi
done
echo "ok script entry: deep recursion and stack overflow"

# `main(io: Io)` (SPEC-v3 §4.5) does not run in a JS module: a program that is only that
# entry is refused; one with exports builds, and its script mode says so for `main`
if msg=$("$C" js tests/io/hello.clvr -o "$out/hello.mjs" 2>&1); then
  echo "clever js built main(io: Io) of tests/io/hello.clvr"; exit 1
fi
grep -q "cannot build \`main(io: Io)\`" <<<"$msg" || { echo "clever js main(io): unexpected message: $msg"; exit 1; }
"$C" js tests/debug/trap.clvr -o "$out/trap.mjs"
set +e; msg=$("$NODE" "$out/trap.mjs" main 2>&1); gc=$?; set -e
[[ $gc == 2 ]] && grep -q "main(io: Io) does not run in a JS module" <<<"$msg" \
  || { echo "node trap.mjs main: exit $gc, '$msg'"; exit 1; }
echo "ok clever js refuses main(io: Io)"

"$C" flow tests/js/api.clvr --target w32 | grep -q "target := some (Clever.Flow.Target.w32)" \
  || { echo "clever flow --target w32: module not legalized for w32"; exit 1; }

if msg=$("$C" wgsl tests/js/api.clvr 2>&1); then
  echo "clever wgsl succeeded on non-GPU file tests/js/api.clvr"; exit 1
fi
grep -q "no GPU kernels" <<<"$msg" \
  || { echo "clever wgsl: unexpected message: $msg"; exit 1; }

python3 tools/difftest.py --targets interp-w32 --clever "$C" \
  arith_ bitwise carry_ casts compare shifts sgn_ heap_ mem_limit_ par_ u128 sha512 \
  goldilocks mont blake2b flt_ | tail -n 1
