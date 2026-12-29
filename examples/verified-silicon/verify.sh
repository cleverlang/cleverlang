#!/bin/bash
# Under `sh`, which has no process substitution, Bash takes over.
if [ -z "${BASH_VERSION:-}" ] || shopt -oq posix; then exec bash "$0" "$@"; fi
# From a proven source to structurally checked and tested machine code, live. Exits nonzero if any
# step fails. No step proves that the machine code computes SHA-256: README.md, "What is not".
#   examples/verified-silicon/verify.sh
# CLEVER: the compiler (default .lake/build/bin/clever). OUT: work directory (default out/verified-silicon).
# Building the tools (step 0) uses LLVM; the demo binary (step 4) is built without it. README.md.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
CLEVER=${CLEVER:-$root/.lake/build/bin/clever}
OUT=${OUT:-$root/out/verified-silicon}
export PATH="$HOME/.elan/bin:$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin:/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin"
unset CLEVER_CACHE CLEVER_NAT NAT_CORE NAT_RT
export CLEVER_TV=strict
mkdir -p "$OUT/bin"
OUT=$(cd "$OUT" && pwd -P)
cd "$here"
src=sha256.clvr
fns="compress pad sha256"
targets="darwin-arm64 linux-arm64 linux-x86_64"
case $(uname -s)-$(uname -m) in
  Darwin-arm64) host=darwin-arm64;; Linux-aarch64) host=linux-arm64;; Linux-x86_64) host=linux-x86_64;;
  *) echo "unsupported host"; exit 2;;
esac
die() { echo "FAIL $*" >&2; exit 1; }
step() { printf '\n== %s\n' "$*"; }
timed() { # timed NAME CMD..: output in NAME.log, wall seconds in NAME.sec
  local n=$1 s=$SECONDS; shift
  "$@" >"$OUT/$n.log" 2>&1 || { cat "$OUT/$n.log" >&2; return 1; }
  echo $((SECONDS - s)) >"$OUT/$n.sec"
}
jobs_pid=()
trap 'for p in ${jobs_pid[@]+"${jobs_pid[@]}"}; do pkill -P "$p" 2>/dev/null || true; done' EXIT
start=$SECONDS

# The slow jobs start now and run side by side: the proofs from an empty cache, the committed
# manifest re-proven, and the two tools.
rm -f "$OUT"/*.log "$OUT"/*.sec "$OUT/proofs.json" "$OUT/nat-core" "$OUT/silicon-audit"
cache=$(mktemp -d "$OUT/cache.XXXXXX")   # new and empty: `clever prove` otherwise reuses its default cache
timed prove "$CLEVER" prove $src --cache "$cache" -o "$OUT/proofs.json" & prove=$!
timed reprove "$CLEVER" prove $src --verify sha256.proofs.json & reprove=$!
(cd "$root/lib/nat" && timed nat "$CLEVER" c src/main.clvr --exe -o "$OUT/nat-core" </dev/null) & nat=$!
(cd audit && timed audit "$CLEVER" c main.clvr --exe -o "$OUT/silicon-audit" </dev/null) & audit=$!
jobs_pid=($prove $reprove $nat $audit)

step "1. check, zero unsafe, zero trap sites in @noabort(strict) functions"
"$CLEVER" check $src
if sed 's,//.*,,' $src | grep -nwE 'unsafe|extern|sorry|assume'; then die "escape hatch in $src"; fi
for f in $fns; do
  grep -A1 '^@noabort(strict)' $src | grep -q "fun $f(" || die "$f is not @noabort(strict)"
  n=$("$CLEVER" checks $src --fn "$f" | tail -1)
  case $n in "total: 0 sites,"*) echo "$f: $n";; *) die "$f: $n";; esac
done

step "2. proofs (from an empty cache, and the committed manifest re-proven)"
wait $prove || die "clever prove"
wait $reprove || die "clever prove --verify"
jobs_pid=($nat $audit)
cut -d'[' -f1 "$OUT/prove.log" | grep -E '^(proven|noabort)' || die "no proofs"
laws=$(grep -c '^proven' "$OUT/prove.log")
[ "$laws" = 10 ] || die "$laws laws proven, not 10"
for f in $fns; do grep -qE "^noabort +$f: noabort: proven" "$OUT/prove.log" || die "noabort $f"; done
# the manifest holds the hash of the source it was proven for, so equality binds it to this $src
cmp "$OUT/proofs.json" sha256.proofs.json || die "sha256.proofs.json is out of date"
want=$(shasum -a 256 $src | cut -d' ' -f1)
grep -q "\"source_sha256\": \"sha256:$want\"" sha256.proofs.json || die "the manifest is of another source"
echo "$laws laws; prove $(cat "$OUT/prove.sec") s, --verify $(cat "$OUT/reprove.sec") s (run together)"

step "3 + 4. strict translation validation; clever-nat executables, no LLVM, cc, as or ld on PATH"
wait $nat || die "clever-nat"
wait $audit || die "auditor"
jobs_pid=()
# a PATH with exactly the two programs the clever-nat wrapper calls
ln -sf /bin/sh "$OUT/bin/sh"; ln -sf "$(command -v chmod)" "$OUT/bin/chmod"
for t in $targets; do
  rm -f "$OUT/$t" "$OUT/$t.natir"
  # CLEVER_TV=strict: refused if the validator cannot check one optimized Flow function.
  # --no-verify: step 2 has just proven this manifest again, and there is no Lean on this PATH.
  # --require-noabort: refused if a @noabort function keeps a trap site after optimization.
  # NAT_RT_CACHE empty: the runtime compiled with the program, one link the auditor can repeat, and
  # not the precompiled runtime object that clever-nat keeps by default (README.md).
  PATH="$OUT/bin" NAT_CORE="$OUT/nat-core" NAT_RT_CACHE= CLEVER_NAT="$root/lib/nat/bin/clever-nat" \
    "$CLEVER" c $src --natir --exe --keep-natir --platform "$t" --use-proofs sha256.proofs.json --no-verify \
    --require-noabort -o "$OUT/$t" || die "build $t"
done
echo "strict translation validation accepted every Flow function of all three builds"
for t in $targets; do
  echo "-- $t"
  (cd "$OUT" && ./silicon-audit "$t.natir" "$t" "$t" "$t.cpc2") || die "audit $t"
  # one bit of the code on disk, at three places: the auditor must refuse the file
  for at in 3 5 7; do
    python3 - "$OUT/$t" "$OUT/$t.bad" $at <<'PY' || die "tamper $t"
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[len(b) * int(sys.argv[3]) // 10] ^= 1
open(sys.argv[2], "wb").write(b)
PY
    if got=$(cd "$OUT" && ./silicon-audit "$t.natir" "$t.bad" "$t" "$t.bad.cpc2"); then die "$t: a changed executable was accepted"; fi
    [ "$got" = "FAIL image bytes differ from the executable" ] || die "$t: changed executable: $got"
  done
  rm -f "$OUT/$t.bad"
  echo "tampered file: 3/3 one-bit changes of the executable refused (byte comparison with a fresh link)"
done

step "5. known answers and throughput"
r=$(python3 kat.py "$OUT/$host") || die "$host: $r"
echo "$host: $r"
for t in linux-arm64 linux-x86_64; do
  [ "$t" = "$host" ] && continue
  p=linux/${t#linux-}; p=${p/x86_64/amd64}
  if docker run --rm --platform "$p" -v "$OUT:/t:ro" alpine:3.20 true >/dev/null 2>&1; then
    r=$(python3 kat.py docker run -i --rm --platform "$p" -v "$OUT:/t:ro" alpine:3.20 "/t/$t") || die "$t: $r"
    echo "$t (docker): $r"
  else
    echo "$t: NOT RUN (docker cannot run $p here); built and audited only"
  fi
done
best=0
for i in 1 2 3 4 5; do
  { read -r dig; read -r ns; } < <("$OUT/$host" bench 256)
  # the digest of the benchmark's message, computed with C and shasum
  [ "$dig" = 76039e9f01704e055cd2272f4793417970a3bb667529b3be9929cadca210fa9a ] || die "bench digest $dig"
  if [ $best = 0 ] || [ "$ns" -lt $best ]; then best=$ns; fi
done
echo "$host: 256 MiB in $((best / 1000000)) ms = $((268435456 * 1000 / best)) MB/s (one core, best of 5)"

printf '\nPASS in %s s\n' $((SECONDS - start))
