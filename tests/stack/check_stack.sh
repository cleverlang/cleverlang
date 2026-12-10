#!/usr/bin/env bash
# `clever c --check-stack` (SPEC-v3 §2.5): one line per stack check point with its frame and
# chain costs; exit 0 when every export's chain is within `@limits(stack = ..)`, 1 when one
# exceeds it (the report is still printed, while `clever check` fails), 2 outside `clever c`.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
mkdir -p out

expect_line() { # file, line
  if ! grep -qxF -- "$2" "$1"; then echo "check-stack: missing line: $2"; cat "$1"; exit 1; fi
}

# within the limit
set +e; "$C" c --check-stack tests/cases/stack_limit.clvr > out/check_stack_ok.txt; code=$?; set -e
[ "$code" = 0 ] || { echo "check-stack: stack_limit.clvr exited $code, want 0"; cat out/check_stack_ok.txt; exit 1; }
expect_line out/check_stack_ok.txt "stack limit: 1024 B (@limits(stack = ..))"
expect_line out/check_stack_ok.txt "recursive deep: frame 64 B, chain 64 B: deep  (checked at every call: stackUsed + chain ≤ limit)"
expect_line out/check_stack_ok.txt "recursive walk: frame 64 B, chain 160 B: walk -> big  (checked at every call: stackUsed + chain ≤ limit)"
expect_line out/check_stack_ok.txt "recursive export entry: frame 48 B, chain 48 B: entry  (checked at every call: stackUsed + chain ≤ limit)"
expect_line out/check_stack_ok.txt "export acyclic: frame 48 B, chain 224 B: acyclic -> mid -> leaf  ok"

# above the limit: the report names the chain and the command fails
set +e; "$C" c --check-stack tests/cases/err_stack_limit_chain.clvr > out/check_stack_bad.txt; code=$?; set -e
[ "$code" = 1 ] || { echo "check-stack: err_stack_limit_chain.clvr exited $code, want 1"; cat out/check_stack_bad.txt; exit 1; }
expect_line out/check_stack_bad.txt "export top: frame 48 B, chain 160 B: top -> mid -> leaf  EXCEEDS the limit by 32 B"

# no limit: costs only, success
set +e; "$C" c --check-stack tests/stack/stack.clvr > out/check_stack_none.txt; code=$?; set -e
[ "$code" = 0 ] || { echo "check-stack: stack.clvr exited $code, want 0"; exit 1; }
expect_line out/check_stack_none.txt "stack limit: none (no @limits(stack = ..); costs only)"

# a compile error is exit 1; the flag outside `clever c` is a usage error
set +e; "$C" c --check-stack tests/cases/err_stack_limit_zero.clvr > /dev/null 2>&1; code=$?; set -e
[ "$code" = 1 ] || { echo "check-stack: err_stack_limit_zero.clvr exited $code, want 1"; exit 1; }
set +e; "$C" wasm --check-stack tests/cases/stack_limit.clvr -o out/x.wasm > /dev/null 2>&1; code=$?; set -e
[ "$code" = 2 ] || { echo "check-stack: clever wasm --check-stack exited $code, want 2"; exit 1; }
# a shape that is not built yet fails the report as it fails `clever check`
set +e; "$C" c --check-stack tests/cases/err_stack_limit_par.clvr > /dev/null 2> out/check_stack_nyi.txt; code=$?; set -e
[ "$code" = 1 ] || { echo "check-stack: err_stack_limit_par.clvr exited $code, want 1"; exit 1; }
grep -q "not implemented yet" out/check_stack_nyi.txt || { echo "check-stack: no NYI message"; cat out/check_stack_nyi.txt; exit 1; }

# `test` bodies and laws are entries of their own
"$C" test tests/stack/limit_tests.clvr > out/check_stack_test.txt || { echo "clever test under @limits(stack) failed"; cat out/check_stack_test.txt; exit 1; }
grep -q '0 failed' out/check_stack_test.txt || { cat out/check_stack_test.txt; exit 1; }
# `main(io: Io)` is an entry and a check point
got=$(printf abc | "$C" run tests/stack/limit_main.clvr main)
[ "$got" = small ] || { echo "limit_main abc: got '$got', want small"; exit 1; }
set +e; got=$(printf abcdefghijklmnopqrst | "$C" run tests/stack/limit_main.clvr main 2>&1); code=$?; set -e
[ "$code" = 3 ] && [ "$got" = "trap: stack overflow" ] || { echo "limit_main 20 bytes: got '$got' ($code), want the trap"; exit 1; }
echo "check-stack: report, exit codes 0 / 1 / 2, NYI, tests, laws and main ok"
