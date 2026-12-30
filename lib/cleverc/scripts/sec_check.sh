#!/bin/sh
# Security hardening (src/sec_hardening.clvr), end to end on this machine:
#   1. secret erasure: tests/sec/zeroize.clvr + zeroize_driver.c at -O1 -O2 -O3 -Os: the
#      --no-zeroize-secrets control leaves words of the expanded key below the caller, the
#      default build none;
#   2. --dit: tests/sec/dit_driver.c (PSTATE.DIT around clv_dit_enter / clv_dit_leave and the
#      `seal` wrapper); x25519 --dit gives RFC 7748's 1000-iteration value and has
#      `msr dit, #1`;
#   3. --sandbox: tests/sandbox/{pure,fs,net,fsnet}.clvr linked with probe.c (the adversary,
#      run inside the sandbox by atexit): the reference's EPERM matrix; the controls without
#      --sandbox; fail-closed (exit 70); --print-sandbox capabilities;
#   4. secrets --verify-bin: PASS on lib/crypto/{x25519 (+safegcd), chacha20poly1305, aes} at
#      -O1 -O2 -O3 -Os, FAIL on tests/sec/verify_bin_div.clvr.
# Stage just the modules under test, retaining x25519's import of self.field.Safegcd.
# Exit status 1 on any failure.
here=$(cd "$(dirname "$0")/.." && pwd)
CL=${CLEVERLANG:-/Users/betterclever/projects/cleverlang}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
C="$here/bin/cleverc"
OUT=${OUT:-$here/out/sec}
rm -rf "$OUT"; mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd -P)
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }
T=$CL/tests/sec
echo "== secret erasure (default on; --no-zeroize-secrets is the control)"
"$C" lib $T/zeroize.clvr -o "$OUT/z.c" && "$C" lib $T/zeroize.clvr --no-zeroize-secrets -o "$OUT/zoff.c" || bad "cleverc lib zeroize.clvr"
grep -q 'clv_stack_scrub(4096u)' "$OUT/z.c" && ! grep -q clv_stack_scrub "$OUT/zoff.c" && ok "the default build wraps seal (clv_stack_scrub), the control does not" || bad "erasure wrapper"
for lv in -O1 -O2 -O3 -Os; do
  clang -std=gnu11 -fblocks -w $lv -c "$OUT/z.c" -o "$OUT/z.o" && clang -std=gnu11 -fblocks -w $lv -c "$OUT/zoff.c" -o "$OUT/zoff.o" &&
  clang -O1 $T/zeroize_driver.c "$OUT/z.o" -o "$OUT/zd" && clang -O1 $T/zeroize_driver.c "$OUT/zoff.o" -o "$OUT/zoffd" || { bad "$lv build"; continue; }
  a=$("$OUT/zoffd" residue) || { bad "$lv control: $a"; continue; }
  b=$("$OUT/zd" clean) || { bad "$lv: $b"; continue; }
  ok "$lv: ${a%% below*}; ${b%% below*}"
done
echo "== --dit"
"$C" lib $T/zeroize.clvr --dit -o "$OUT/zdit.c" && clang -std=gnu11 -fblocks -w -O2 -DCLV_GENERATED="\"$OUT/zdit.c\"" $T/dit_driver.c -o "$OUT/ditd" && "$OUT/ditd" > "$OUT/dit.txt" && sed 's/^/ok   /' "$OUT/dit.txt" || bad "dit_driver: $(cat "$OUT/dit.txt")"
L=$CL/lib/crypto
mkdir -p "$OUT/x25519/src/ec" "$OUT/x25519/src/field"
cp "$L/clever.toml" "$OUT/x25519/"
cp "$L/src/ec/x25519.clvr" "$OUT/x25519/src/ec/"
cp "$L/src/field/safegcd.clvr" "$OUT/x25519/src/field/"
X=$OUT/x25519/src/ec/x25519.clvr
"$C" lib $X --dit -o "$OUT/x.c" && clang -std=gnu11 -fblocks -w -O3 -c "$OUT/x.c" -o "$OUT/x.o" || bad "x25519 --dit build"
printf '#include <stdint.h>\n#include <stdio.h>\nvoid x25519_iter(uint8_t *, uint32_t);\nint main(void) { uint8_t o[32]; x25519_iter(o, 1000); for (int i = 0; i < 32; i++) printf("%%02x", o[i]); printf("\\n"); return 0; }\n' > "$OUT/xi.c"
clang -O2 "$OUT/xi.c" "$OUT/x.o" -o "$OUT/xi"
got=$("$OUT/xi"); nd=$(objdump -d --no-show-raw-insn "$OUT/x.o" | grep -ciE 'msr\s+dit, #(0x)?1')
[ "$got" = 684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51 ] && [ "$nd" -ge 1 ] && ok "x25519 --dit: RFC 7748 x25519_iter(1000) = ${got%%${got#????????}}...; $nd msr dit, #1 in the object" || bad "x25519 --dit: $got ($nd msr dit)"
echo "== --sandbox (macOS $(sw_vers -productVersion 2>/dev/null) Seatbelt; probe.c runs inside the sandbox via atexit)"
S=$CL/tests/sandbox
want_pure="probe open_outside=EPERM create_root=EPERM socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM"
want_fs="probe open_outside=EPERM create_root=ok socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM"
want_net="probe open_outside=EPERM create_root=EPERM socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
want_fsnet="probe open_outside=EPERM create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
work_pure="fib(90) = 2880067194370816120"; work_fs="read back: sandboxed hello"; work_net="echoed: ping over loopback"; work_fsnet="stored 22"
caps_pure="Out"; caps_fs="Fs, Out"; caps_net="Net, Out"; caps_fsnet="Fs, Net, Out"
for p in pure fs net fsnet; do
  "$C" exe $S/$p.clvr --sandbox --link $S/probe.c -o "$OUT/$p" && "$C" exe $S/$p.clvr --link $S/probe.c -o "$OUT/$p-open" || { bad "$p build"; continue; }
  caps=$("$C" c $S/$p.clvr --print-sandbox | head -1 | sed 's/.*: //')
  eval "wc=\$caps_$p; ww=\$want_$p; wk=\$work_$p"
  [ "$caps" = "$wc" ] || bad "$p: capabilities $caps, want $wc"
  mkdir -p "$OUT/root-$p" "$OUT/root-$p-open"
  got=$(cd "$OUT/root-$p" && CLEVER_ROOT="$OUT/root-$p" "$OUT/$p"); code=$?
  open=$(cd "$OUT/root-$p-open" && CLEVER_ROOT="$OUT/root-$p-open" "$OUT/$p-open")
  case "$got" in *"$wk"*"$ww"*) [ $code = 0 ] && ok "$p ($caps): $wk | ${ww#probe }" || bad "$p exit $code";; *) bad "$p (exit $code): $got / want $wk ... $ww";; esac
  case "$open" in *"probe open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok"*) ;; *) bad "$p without --sandbox: $open";; esac
done
ok "control: without --sandbox the probe succeeds in all four (open, create, bind, connect, fork, exec)"
msg=$(CLEVER_ROOT="$OUT/no-such-dir" "$OUT/fs" 2>&1); code=$?
case "$msg" in *"--sandbox: cannot resolve the Fs root"*) [ $code = 70 ] && ok "fail-closed: exit 70 before main" || bad "fail-closed exit $code";; *) bad "fail-closed: $msg";; esac
"$C" harness $S/pure.clvr --sandbox -o "$OUT/x" 2>/dev/null && bad "--sandbox accepted for a harness" || ok "--sandbox belongs to executables (rejected for harness)"
nm "$OUT/net" | grep -q _sandbox_init && ! nm "$OUT/net-open" | grep -q _sandbox_init && ok "sandbox_init linked only into --sandbox builds" || bad "sandbox_init symbol"
echo "== secrets --verify-bin"
mkdir -p "$OUT/solo"; cp "$L/src/aead/chacha20poly1305.clvr" "$L/src/aead/aes.clvr" "$OUT/solo/"
for spec in "x25519:$X" "chacha20poly1305:$OUT/solo/chacha20poly1305.clvr" "aes:$OUT/solo/aes.clvr"; do
  n=${spec%%:*}; fs=${spec#*:}
  "$C" secrets $fs --verify-bin --opt O1,O2,O3,Os --dit > "$OUT/vb_$n.txt" 2>&1; code=$?
  v=$(grep '^verdict' "$OUT/vb_$n.txt" | cut -c1-14)
  [ $code = 0 ] && ok "lib/crypto/$n.clvr --verify-bin -O1..-Os --dit: $v ($(grep -c 'PASS$' "$OUT/vb_$n.txt") function x level rows)" || bad "$n: $(grep FAIL "$OUT/vb_$n.txt" | head -3)"
done
"$C" secrets $T/verify_bin_div.clvr --verify-bin --opt O1,O2,O3,Os > "$OUT/vb_div.txt" 2>&1; code=$?
[ $code = 1 ] && grep -q 'division instruction' "$OUT/vb_div.txt" && ok "tests/sec/verify_bin_div.clvr: FAIL as expected ($(grep -m1 'FAIL:' "$OUT/vb_div.txt" | sed 's/^ *//'))" || bad "verify_bin_div: exit $code"
"$C" secrets $T/zeroize.clvr --verify-bin --json --dit --opt O2 | grep -q '"verdict": "PASS"}}' && ok "--json: one object, verdict PASS" || bad "--json"
[ $fail = 0 ] && echo "sec_check: all checks passed"
exit $fail
