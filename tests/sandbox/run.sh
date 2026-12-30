#!/usr/bin/env bash
# `--sandbox` (Clever/Backend/Sandbox.lean): the kernel enforces the capabilities a build can
# exercise. Four programs (pure.clvr: Out only; fs.clvr: Fs; net.clvr: Net; fsnet.clvr: Fs and
# Net) are built with `clever c --exe --sandbox --link probe.c`; each does its own work, then
# probe.c (run by atexit, so inside the sandbox) tries what the program has no capability for,
# straight through libc. Expected, per program (the kernel's answer):
#
#               open /etc/passwd  create in root  socket  bind   connect  fork   exec
#   pure        EPERM             EPERM           ok*     EPERM  EPERM    EPERM  EPERM
#   fs          EPERM             ok              ok*     EPERM  EPERM    EPERM  EPERM
#   net         EPERM             EPERM           ok      ok     ok       EPERM  EPERM
#   fsnet       EPERM             ok              ok      ok     ok       EPERM  EPERM
#
#   * Seatbelt (macOS) does not mediate socket(AF_INET) itself; bind/connect/sendto on it fail.
#     On Linux the seccomp filter makes socket() itself fail (tests/sandbox/linux.sh).
#
# ports.clvr: `@sandbox(connect = [47123], listen = [47123])`, built without --sandbox: TCP on
# 47123 only (bind EPERM, connect to port 9 EPERM), the host found by name.
# read.clvr: `@sandbox(read = [..])` (issue #57): read-only paths (probe_read.c; see below).
# Also: the same executables without --sandbox (the control: the probe succeeds everywhere);
# an Fs root reached through a symlink (/tmp, $TMPDIR, a link of our own) works;
# fail-closed (an Fs root that does not exist: exit 70 before main); --print-sandbox;
# `clever build --sandbox` and `sandbox = true` in a [[bin]]; the trust report's row.
# unix.sh: Unix domain sockets, below the Fs root only and only in a build that names one.
# macOS only (the Seatbelt run); tests/sandbox/linux.sh runs the Linux code in a container.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/sandbox
rm -rf "$OUT"; mkdir -p "$OUT"
if [[ $(uname -s) != Darwin ]]; then echo "tests/sandbox: the Seatbelt run needs macOS (skipped)"; exit 0; fi
fail=0
# Native code cannot be confined by the host-call policy. Check the grant
# even when the optimizer removes all operations, and before either linker.
for op in 'addon.open(b"not-loaded.node")' ''; do
  echo "fun main(io: Io, addon: NativeAddon) { $op }" > "$OUT/native.clvr"
  for backend in '' '--llvm --cleverlibc --platform darwin-arm64'; do
    if "$CLEVER" c "$OUT/native.clvr" --exe --sandbox $backend -o "$OUT/native" 2>"$OUT/native.err" ||
        ! grep -q -- '--sandbox: capability NativeAddon is forbidden' "$OUT/native.err"; then
      echo "FAIL NativeAddon not rejected before link ($backend)"; fail=1
    fi
  done
done
echo 'fun main(io: Io, threads: Threads): U8 = 0u8' > "$OUT/unused-threads.clvr"
for src in "$OUT/unused-threads.clvr" tests/domains/trap_recover.clvr; do
  for backend in '' '--llvm --cleverlibc --platform darwin-arm64'; do
    if "$CLEVER" c "$src" --exe --sandbox $backend -o "$OUT/domains" 2>"$OUT/domains.err" ||
        ! grep -q -- '--sandbox: capability Threads is forbidden' "$OUT/domains.err"; then
      echo "FAIL Threads not rejected before link ($src, $backend)"; fail=1
    fi
  done
done
want_pure="probe open_outside=EPERM create_root=EPERM socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM"
want_fs="probe open_outside=EPERM create_root=ok socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM"
want_net="probe open_outside=EPERM create_root=EPERM socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
want_fsnet="probe open_outside=EPERM create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
work_pure="fib(90) = 2880067194370816120"
work_fs="read back: sandboxed hello"
work_net="echoed: ping over loopback"
work_fsnet="stored 22"
caps_pure="Out"; caps_fs="Fs, Out"; caps_net="Net, Out"; caps_fsnet="Fs, Net, Out"
echo "== kernel enforcement (macOS $(sw_vers -productVersion) Seatbelt)"
for p in pure fs net fsnet; do
  "$CLEVER" c tests/sandbox/$p.clvr --exe --sandbox --link tests/sandbox/probe.c -o "$OUT/$p"
  "$CLEVER" c tests/sandbox/$p.clvr --exe --link tests/sandbox/probe.c -o "$OUT/$p-open"
  if nm -u "$OUT/$p-open" | grep -E '_(dlopen|dlsym|dlclose)$'; then
    echo "FAIL $p: dynamic loader in a build without NativeAddon"; fail=1
  fi
  caps=$("$CLEVER" c tests/sandbox/$p.clvr --exe --print-sandbox | head -1 | sed 's/.*: //')
  w="caps_$p"; [[ $caps == "${!w}" ]] || { echo "FAIL $p: capabilities $caps, want ${!w}"; fail=1; }
  mkdir -p "$OUT/root-$p" "$OUT/root-$p-open"
  set +e
  got=$(CLEVER_ROOT="$OUT/root-$p" "$OUT/$p"); code=$?
  open=$(CLEVER_ROOT="$OUT/root-$p-open" "$OUT/$p-open")
  set -e
  w="want_$p"; k="work_$p"
  if [[ $code == 0 && $got == *"${!k}"* && $got == *"${!w}"* ]]; then
    echo "ok   $p ($caps): ${!k} | ${!w#probe }"
  else
    echo "FAIL $p (exit $code): $got"; echo "     want: ${!k} ... ${!w}"; fail=1
  fi
  # the control: without --sandbox nothing is denied (fork and exec succeed: exec is silent)
  [[ $open == *"probe open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok"* ]] \
    || { echo "FAIL $p without --sandbox: $open"; fail=1; }
done
echo "ok   control: without --sandbox the probe succeeds in all four (open, create, bind, connect, fork, exec)"
# @sandbox(connect = [..], listen = [..]): only those TCP ports, and no --sandbox needed
"$CLEVER" c tests/sandbox/ports.clvr --exe --link tests/sandbox/probe.c -o "$OUT/ports"
set +e
got=$("$OUT/ports"); code=$?
set -e
want="probe open_outside=EPERM create_root=EPERM socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM"
if [[ $code == 0 && $got == *"echoed: allowed port"* && $got == *"$want"* ]]; then
  echo "ok   @sandbox ports: port 47123 by name (localhost) works; bind of port 0 and connect to port 9 denied | ${want#probe }"
else echo "FAIL @sandbox ports (exit $code): $got"; fail=1; fi
"$CLEVER" trust tests/sandbox/ports.clvr --no-env > "$OUT/trust-ports.txt"
grep -q "kernel sandbox .*Net, Out (@sandbox: TCP connect \[47123\], listen \[47123\])" "$OUT/trust-ports.txt" \
  || { echo "FAIL clever trust @sandbox:"; grep -i sandbox "$OUT/trust-ports.txt"; fail=1; }
# fail-closed: the sandbox cannot be installed (an Fs root that does not exist), main never runs
set +e
msg=$(CLEVER_ROOT="$OUT/no-such-dir" "$OUT/fs" 2>&1); code=$?
set -e
if [[ $code == 70 && $msg == *"--sandbox: cannot resolve the Fs root"* && $msg != *"read back"* ]]; then
  echo "ok   fail-closed: exit 70 before main ($msg)"
else echo "FAIL fail-closed: exit $code: $msg"; fail=1; fi
# a root reached through a symlink: /tmp and $TMPDIR (/var/folders) are symlinks on macOS, and
# the runtime opens the root's descriptor before sandbox_init, so Fs works beneath it (the
# profile allows the real path; before, every Fs operation failed silently). The probe still
# cannot open outside it, fork or exec. (Its own create_root, a raw open() through the symlinked
# path, is denied: Seatbelt does not resolve the symlink; Clever's Fs never opens that path.)
lnk=$(mktemp -d /tmp/clever-sandbox.XXXXXX)
tmpd=$(mktemp -d "${TMPDIR:-/tmp}/clever-sandbox.XXXXXX")
mkdir -p "$OUT/root-real"; ln -sfn "$PWD/$OUT/root-real" "$OUT/root-link"
for root in "$lnk" "$tmpd" "$OUT/root-link"; do
  set +e
  got=$(CLEVER_ROOT="$root" "$OUT/fs" 2>&1); code=$?
  set -e
  if [[ $code == 0 && $got == *"$work_fs"* && -f "$root/note.txt" && $got == *"open_outside=EPERM"* \
        && $got == *"bind=EPERM connect=EPERM fork=EPERM exec=EPERM"* ]]; then
    echo "ok   symlinked root $root: $work_fs (note.txt in the root) | open_outside=EPERM fork=EPERM exec=EPERM"
  else echo "FAIL symlinked root $root (exit $code): $got"; fail=1; fi
done
rm -rf "$lnk" "$tmpd"
# @sandbox(read = [..]) (issue #57): read.clvr (Fs) with a directory of ours listed, reached
# through the /tmp symlink (its real path is /private/tmp/..), and probe_read.c: reading and
# listing there works, writing, creating, removing and mkdir are denied by Seatbelt; /etc
# (a symlink to /private/etc) is readable; an unlisted directory is not; the Fs root stays
# writable. Control: the same program without @sandbox (everything succeeds). read = ["/"]
# with the root inside it: everything readable, only the root writable. A read path inside
# the Fs root: exit 70 before main.
ro=$(mktemp -d /tmp/clever-ro.XXXXXX); ro2=$(mktemp -d /tmp/clever-ro.XXXXXX)
echo "readonly data" > "$ro/data.txt"; echo "readonly data" > "$ro2/data.txt"
mkdir -p "$OUT/read-other" "$OUT/root-read" "$OUT/root-read-open" "$OUT/root-read-all"
echo other > "$OUT/read-other/other.txt"
sed "s|/clever-sandbox-ro|$ro|" tests/sandbox/read.clvr > "$OUT/read.clvr"
sed '/^@sandbox/d' "$OUT/read.clvr" > "$OUT/read-open.clvr"
sed 's|^@sandbox(read = .*|@sandbox(read = ["/"])|' "$OUT/read.clvr" > "$OUT/read-all.clvr"
for v in read read-open read-all; do
  "$CLEVER" c "$OUT/$v.clvr" --exe --link tests/sandbox/probe_read.c -o "$OUT/$v"
done
set +e
got=$(CLEVER_ROOT="$OUT/root-read" PROBE_RO="$ro" PROBE_OUT="$PWD/$OUT/read-other" "$OUT/read"); code=$?
open=$(CLEVER_ROOT="$OUT/root-read-open" PROBE_RO="$ro2" PROBE_OUT="$PWD/$OUT/read-other" "$OUT/read-open")
all=$(CLEVER_ROOT="$OUT/root-read-all" PROBE_RO="$ro" PROBE_OUT="$PWD/$OUT/read-other" "$OUT/read-all"); code_all=$?
inside=$(CLEVER_ROOT=/tmp PROBE_RO="$ro" PROBE_OUT="$PWD/$OUT/read-other" "$OUT/read" 2>&1); code_in=$?
set -e
want="probe read_ro=ok(readonly data) list_ro=ok write_ro=EPERM create_ro=EPERM unlink_ro=EPERM mkdir_ro=EPERM read_etc=ok read_other=EPERM create_root=ok"
if [[ $code == 0 && $got == *"$work_fs"* && $got == *"$want"* && -f "$ro/data.txt" && ! -e "$ro/new.txt" && ! -e "$ro/sub" \
      && $(cat "$ro/data.txt") == "readonly data" && -f "$OUT/root-read/note.txt" ]]; then
  echo "ok   @sandbox(read = [..]): $work_fs | ${want#probe }"
else echo "FAIL @sandbox(read = [..]) (exit $code): $got"; echo "     want: $want"; ls -la "$ro"; fail=1; fi
want_open="probe read_ro=ok(readonly data) list_ro=ok write_ro=ok create_ro=ok unlink_ro=ok mkdir_ro=ok read_etc=ok read_other=ok create_root=ok"
[[ $open == *"$want_open"* ]] \
  && echo "ok   control: without @sandbox the same probe writes, creates, removes and mkdirs there" \
  || { echo "FAIL control without @sandbox: $open"; fail=1; }
want_all="probe read_ro=ok(readonly data) list_ro=ok write_ro=EPERM create_ro=EPERM unlink_ro=EPERM mkdir_ro=EPERM read_etc=ok read_other=ok create_root=ok"
[[ $code_all == 0 && $all == *"$work_fs"* && $all == *"$want_all"* ]] \
  && echo "ok   @sandbox(read = [\"/\"]): ${want_all#probe }" \
  || { echo "FAIL @sandbox(read = [\"/\"]) (exit $code_all): $all"; fail=1; }
[[ $code_in == 70 && $inside == *"a read-only path of @sandbox(read = [..]) is inside the writable Fs root"* && $inside != *"read back"* ]] \
  && echo "ok   fail-closed: a read path inside the Fs root (CLEVER_ROOT=/tmp): exit 70 before main" \
  || { echo "FAIL read path inside the root: exit $code_in: $inside"; fail=1; }
prof=$("$CLEVER" c "$OUT/read.clvr" --exe --print-sandbox)
if grep -qF "(allow file-read* (subpath \"$ro\"))" <<<"$prof" && grep -qF "read-only paths [/etc, /proc, $ro]" <<<"$prof" \
    && ! grep "file-write" <<<"$prof" | grep -qv '(subpath "ROOT")'; then
  echo "ok   --print-sandbox: file-read* only for the read paths, file-write* only for ROOT"
else echo "FAIL --print-sandbox:"; echo "$prof"; fail=1; fi
"$CLEVER" trust "$OUT/read.clvr" --no-env > "$OUT/trust-read.txt"
grep -qF "Fs, Out (@sandbox: read-only [/etc, /proc, $ro])" "$OUT/trust-read.txt" \
  && echo "ok   clever trust: kernel sandbox Fs, Out (@sandbox: read-only [/etc, /proc, $ro])" \
  || { echo "FAIL clever trust @sandbox(read):"; grep -i sandbox "$OUT/trust-read.txt"; fail=1; }
rm -rf "$ro" "$ro2"
# --sandbox belongs to executables
if "$CLEVER" c tests/sandbox/pure.clvr --sandbox -o "$OUT/x.c" 2>/dev/null; then
  echo "FAIL clever c --sandbox without --exe was accepted"; fail=1; fi
# clever build: --sandbox, and sandbox = true in a [[bin]]
mkdir -p "$OUT/pkg"
printf 'package sbx\n\n' > "$OUT/pkg/main.clvr"
sed -n '/^fun main/,$p' tests/sandbox/net.clvr >> "$OUT/pkg/main.clvr"
printf '[package]\nname = "sbx"\n\n[[bin]]\nname = "flag"\nentry = "main.clvr"\n' > "$OUT/pkg/clever.toml"
"$CLEVER" build "$OUT/pkg" --sandbox --no-lock > /dev/null
printf '[package]\nname = "sbx"\n\n[[bin]]\nname = "toml"\nentry = "main.clvr"\nsandbox = true\n\n[[bin]]\nname = "plain"\nentry = "main.clvr"\n' > "$OUT/pkg/clever.toml"
"$CLEVER" build "$OUT/pkg" --no-lock > /dev/null
for b in flag toml plain; do
  nm "$OUT/pkg/build/$b" | grep -q _sandbox_init && s=yes || s=no
  out=$("$OUT/pkg/build/$b")
  want=yes; [[ $b == plain ]] && want=no
  [[ $s == "$want" && $out == *"echoed: ping over loopback"* ]] \
    || { echo "FAIL clever build $b: sandbox_init linked: $s (want $want); $out"; fail=1; }
done
echo "ok   clever build: --sandbox and sandbox = true install the sandbox (sandbox_init linked), a plain [[bin]] does not"
# the trust report names the sandbox and the capabilities
"$CLEVER" trust tests/sandbox/fs.clvr --sandbox --no-env > "$OUT/trust.txt"
grep -q "kernel sandbox .*Fs, Out" "$OUT/trust.txt" \
  || { echo "FAIL clever trust --sandbox:"; grep -i sandbox "$OUT/trust.txt"; fail=1; }
echo "ok   clever trust --sandbox: $(grep 'kernel sandbox' "$OUT/trust.txt" | sed 's/  */ /g' | cut -c1-110)..."
tests/sandbox/unix.sh || fail=1
if [[ "${SANDBOX_LINUX:-0}" == 1 ]]; then tests/sandbox/linux.sh 2> /dev/null || fail=1; fi
[[ $fail == 0 ]] && echo "tests/sandbox: all checks passed"
exit $fail
