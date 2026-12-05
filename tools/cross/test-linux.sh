#!/usr/bin/env bash
# `--platform linux-x86_64|linux-arm64` end to end: build programs for both Linux targets on
# this machine (macOS or Linux), run them in Alpine containers (docker; the other CPU through
# the runtime's emulation, as OrbStack and Docker Desktop provide), and check what they print.
#   tools/cross/test-linux.sh [PLATFORM...]
# Needs the target packs (out/targets/<platform>, tools/cross/build-linux-targets.sh, or
# CLEVER_TARGETS) and the Lean this clever was built with (its clang and lld). Programs:
#   hello, par (par for: threads), tasks (async_tcp_1000: the M:N runtime, 1024 connections,
#   64 timers), the four --sandbox programs of tests/sandbox and their unsandboxed controls
#   (Landlock, seccomp: the same kernel answers as tests/sandbox/linux.sh), the fail-closed
#   start, a package (`clever build --release --platform`: split units, LTO through lld);
#   with CROSS_NET=1 also dns (@sandbox(connect = [80]) resolving and fetching example.com).
# Also: every executable is a static PIE with RELRO and BIND_NOW, and building twice gives
# the same bytes.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-$PWD/.lake/build/bin/clever}
platforms=${*:-linux-x86_64 linux-arm64}
OUT=$PWD/out/cross-test
rm -rf "$OUT"; mkdir -p "$OUT"
command -v docker > /dev/null || { echo "tools/cross/test-linux.sh: no docker (skipped)"; exit 0; }
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }

for pl in $platforms; do
  case "$pl" in linux-x86_64) dp=linux/amd64 ;; linux-arm64) dp=linux/arm64 ;; *) echo "unknown $pl"; exit 2 ;; esac
  d=$OUT/$pl; mkdir -p "$d"
  echo "== $pl"
  b() { "$CLEVER" c "$1" --exe --platform "$pl" -o "$d/$2" "${@:3}" > "$d/$2.log" 2>&1 || { bad "$pl: building $2: $(head -n 5 "$d/$2.log")"; return 1; }; }
  b tools/cross/progs/hello.clvr hello
  b tools/cross/progs/par.clvr par
  b tests/io/async_tcp_1000.clvr tasks
  for p in pure fs net fsnet; do
    b tests/sandbox/$p.clvr $p --sandbox --link tests/sandbox/probe.c
    b tests/sandbox/$p.clvr $p-open --link tests/sandbox/probe.c
  done
  [[ ${CROSS_NET:-0} == 1 ]] && b tools/cross/progs/dns.clvr dns
  # a package: split units, the release profile (LTO, linked by lld)
  pkg=$d/pkg; mkdir -p "$pkg"
  printf '[package]\nname = "app"\n\n[[bin]]\nname = "app"\nentry = "main.clvr"\n' > "$pkg/clever.toml"
  { printf 'package app\n\n'; cat tools/cross/progs/par.clvr; } > "$pkg/main.clvr"
  (cd "$pkg" && "$CLEVER" lock --accept > /dev/null && "$CLEVER" build --release --platform "$pl" > build.log 2>&1) \
    || bad "$pl: clever build --release --platform: $(cat "$pkg/build.log")"
  cp "$pkg/build/$pl/app" "$d/app" 2> /dev/null || true
  # the package again, from another directory with another build cache, without caches: the
  # same bytes (dev and release; ThinLTO names promoted symbols by a hash of each module)
  for prof in dev release; do
    for k in a b; do
      p2=$d/same-$k/x/app; mkdir -p "$p2"; cp "$pkg/clever.toml" "$pkg/main.clvr" "$p2/"
      (cd "$p2" && "$CLEVER" lock --accept > /dev/null &&
        CLEVER_BUILD_CACHE=$d/cache-$k "$CLEVER" build --$prof --no-cache --platform "$pl" > /dev/null 2>&1) ||
        bad "$pl: building the package in $p2"
    done
    cmp -s "$d/same-a/x/app/build/$pl/app" "$d/same-b/x/app/build/$pl/app" &&
      ok "$pl: the package ($prof) from two directories and caches: the same bytes" ||
      bad "$pl: the package ($prof) differs between two directories"
  done
  # SIMD: the backend's NEON and SSSE3 paths need clang's intrinsics headers
  b tests/io/sysfs.clvr sysfs || true
  # the same bytes when built again, in another directory (the C file's name is in the
  # executable's symbol table, so the same -o name)
  mkdir -p "$d/again"
  "$CLEVER" c tools/cross/progs/par.clvr --exe --platform "$pl" -o "$d/again/par" > /dev/null 2>&1
  cmp -s "$d/par" "$d/again/par" && ok "$pl: built again elsewhere: the same bytes" || bad "$pl: two builds of par differ"
  # the other CPU runs under emulation, which may lack Landlock (Rosetta does): the sandboxed
  # programs then refuse to start (exit 70, fail-closed), which is all that can be checked there
  emulated=0
  case "$(uname -m):$pl" in arm64:linux-x86_64|aarch64:linux-x86_64|x86_64:linux-arm64) emulated=1 ;; esac

  cat > "$d/in.sh" <<'IN'
cd /w; uname -m
echo "== hello"; ./hello
echo "== par"; ./par; echo
echo "== tasks"; CLEVER_THREADS=4 ./tasks
echo "== app"; ./app; echo
for p in pure fs net fsnet; do
  mkdir -p root-$p root-$p-open
  echo "== $p"; CLEVER_ROOT=root-$p ./$p || echo " [exit $?]"; echo
  echo "== $p-open"; CLEVER_ROOT=root-$p-open ./$p-open || echo " [exit $?]"; echo
done
echo "== fail-closed"; CLEVER_ROOT=/no/such/dir ./fs || echo " [exit $?]"
[ ! -x dns ] || { echo "== dns"; ./dns; }
echo "== end"
IN
  docker run --rm --platform "$dp" -v "$d:/w" alpine:3.20 sh /w/in.sh > "$d/run.txt" 2>&1 || true
  block() { awk -v n="== $1" '$0 == n {f=1; next} /^== / {f=0} f' "$d/run.txt"; }
  want() {  # want <name> <text>
    local got; got=$(block "$1")
    if [[ $got == *"$2"* ]]; then ok "$pl $1: $2"
    elif [[ $emulated == 1 && $got == *"Landlock is not available"*"[exit 70]"* ]]; then
      echo "skip $pl $1: no Landlock under emulation (the program refused to start, exit 70)"
    else bad "$pl $1: $got  (want: $2)"; fi
  }
  want hello "hello, world"
  want par "140"
  want tasks "async_tcp_1000 ok: 1024 conns, 64 timers"
  want app "140"
  want pure "probe open_outside=EACCES create_root=EACCES socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM"
  want fs "probe open_outside=EACCES create_root=ok socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM"
  want net "probe open_outside=EACCES create_root=EACCES socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
  want fsnet "probe open_outside=EACCES create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM"
  for p in pure fs net fsnet; do
    want $p-open "probe open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok"
  done
  want fail-closed "[exit 70]"
  [[ ${CROSS_NET:-0} == 1 ]] && want dns "HTTP/1.1 200 OK"
  grep -q "^== end" "$d/run.txt" || bad "$pl: the container did not finish: $(tail -n 5 "$d/run.txt")"

  # static PIE, RELRO, BIND_NOW (readelf of the container's binutils, when it has one)
  docker run --rm --platform "$dp" -v "$d:/w" alpine:3.20 sh -c \
    'apk add --no-cache binutils > /dev/null 2>&1 || exit 0; cd /w; for f in hello par tasks fsnet app; do t=$(readelf -hW $f | awk "/Type:/ {print \$2}"); r=$(readelf -lW $f | grep -c GNU_RELRO); n=$(readelf -dW $f | grep -c "FLAGS_1.*NOW.*PIE"); i=$(readelf -lW $f | grep -c INTERP); echo "$f $t relro=$r now_pie=$n interp=$i"; done' \
    > "$d/elf.txt" 2>&1 || true
  if [[ -s $d/elf.txt ]]; then
    if grep -qv "DYN relro=1 now_pie=1 interp=0" "$d/elf.txt"; then bad "$pl: hardening: $(cat "$d/elf.txt")"
    else ok "$pl: static PIE, RELRO, BIND_NOW, no interpreter ($(wc -l < "$d/elf.txt" | tr -d ' ') executables)"; fi
  fi
done
[[ $fail == 0 ]] && echo "tools/cross/test-linux.sh: all checks passed"
exit $fail
