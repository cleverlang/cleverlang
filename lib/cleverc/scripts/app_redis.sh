#!/usr/bin/env bash
# clever-redis (/Users/betterclever/projects/clever-redis, untouched) built by cleverc, checked
# against the same server built by the Lean `clever` and against Redis 7.4.2 / Valkey.
# Works in a copy under /tmp/cleverc-apps/w (its tools write into out/; its clever.toml reaches
# std through ../../cleverlang-buildsys-v2/lib/std, copied next to it).
#   scripts/app_redis.sh [SEQS] [FRAMES]       receipt lines on stdout
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
SEQS=${1:-2000}
FRAMES=${2:-5000}
W=${APPS_W:-/tmp/cleverc-apps/w}
SRC=/Users/betterclever/projects/clever-redis
LEAN=${LEAN_CLEVER:-/Users/betterclever/projects/cleverlang-buildsys-v2/.lake/build/bin/clever}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$W/cleverlang-buildsys-v2/lib"
[ -d "$W/cleverlang-buildsys-v2/lib/std" ] || cp -R /Users/betterclever/projects/cleverlang-buildsys-v2/lib/std "$W/cleverlang-buildsys-v2/lib/"
rsync -a --exclude out "$SRC" "$W/"
R=$W/clever-redis
cd "$R"
mkdir -p out
# the Lean build (reference) and its test drivers, unless present
if [ ! -x out/clever-redis ]; then CLEVER_BIN=$LEAN tools/build.sh out/clever-redis --release > /dev/null; fi
if [ ! -x out/rdiff ]; then CLEVER_BIN=$LEAN tools/build_tests.sh > /dev/null; fi
# the cleverc build
"$here/bin/cleverc" build src/main.clvr -o out/clever-redis-cc
echo "built: out/clever-redis (Lean clever) $(wc -c < out/clever-redis | tr -d ' ') bytes; out/clever-redis-cc (cleverc) $(wc -c < out/clever-redis-cc | tr -d ' ') bytes"

export P0=18401 P1=18402 P2=18403
cli() { /opt/homebrew/bin/redis-cli -p "$1" "${@:2}"; }
session() { for proto in 2 3; do { echo "FLUSHALL"; cat tools/session.txt; } | cli "$1" -$proto 2>&1; done; }

# 1. the redis-cli session: cleverc build vs Redis 7.4.2, and vs the Lean build. The session
# has a timing race of its own (`PEXPIRE b 1 LT` and, a few round trips later, `DEL a b greet`
# counts b only when 2 ms of wall time have passed; any of the three servers can lose it), so
# a comparison is retried up to 10 times; the attempts are reported.
# (the cleverc build on P0, the reference on P1; servers.sh starts Redis on P1, so the Lean
# build is started by hand there for the second comparison)
compare_session() { # $1: redis | lean
  local try=0 ok=0
  while [ $try -lt 10 ] && [ $ok = 0 ]; do
    try=$((try + 1))
    if [ "$1" = redis ]; then
      tools/servers.sh start out/clever-redis-cc
    else
      out/clever-redis-cc --port $P0 > /dev/null 2>&1 & echo $! > out/servers/clever.pid
      out/clever-redis --port $P1 > /dev/null 2>&1 & echo $! > out/servers/redis.pid
      for p in $P0 $P1; do for _ in $(seq 200); do cli $p ping > /dev/null 2>&1 && break; sleep 0.05; done; done
    fi
    session $P0 > out/cli.cc.txt
    session $P1 > out/cli.$1.txt
    tools/servers.sh stop
    if cmp -s out/cli.$1.txt out/cli.cc.txt; then ok=1; fi
  done
  [ $ok = 1 ] || { diff out/cli.$1.txt out/cli.cc.txt | head; echo "FAIL: session differs from $1"; exit 1; }
  echo "redis-cli session: $(grep -vc '^#' tools/session.txt) commands x RESP2 and RESP3, $(wc -l < out/cli.cc.txt | tr -d ' ') lines: cleverc build == $1 (byte-identical; attempt $try)"
}
compare_session redis
compare_session lean

# 2. differential: random command sequences, cleverc build vs Redis 7.4.2 and Valkey
tools/servers.sh start out/clever-redis-cc
: > out/diff.cc.log
# (a seed whose run disagrees is run again, up to 3 times, for the wall-clock expiry races
# described in section 3; the disagreements of earlier attempts go to out/diff.cc.retries)
: > out/diff.cc.retries
for seed in 1 2 3 4; do
  try=0; ok=0
  while [ $try -lt 3 ] && [ $ok = 0 ]; do
    try=$((try + 1))
    for p in $P0 $P1 $P2; do cli $p flushall > /dev/null; done
    if out/rdiff --ports $P0,$P1,$P2 --seed $seed --seqs $(( SEQS / 4 )) --len 60 > out/diff.cc.one 2> /dev/null; then ok=1
    else { echo "seed $seed attempt $try:"; grep -A3 '^MISMATCH' out/diff.cc.one; } >> out/diff.cc.retries; fi
  done
  cat out/diff.cc.one >> out/diff.cc.log
  [ $ok = 1 ] || { tools/servers.sh stop; grep -v '^DIVERGED' out/diff.cc.one | tail; echo "FAIL: differential seed $seed"; exit 1; }
  [ $try = 1 ] || echo "  (seed $seed vs Redis/Valkey: clean on attempt $try; the earlier attempts' mismatches: out/diff.cc.retries)"
done
tools/servers.sh stop
grep '^difftest:' out/diff.cc.log | sed 's/^/differential (cleverc build vs Redis 7.4.2, Valkey): /'

# 3. the same sequences: cleverc build vs the Lean build (P1 runs the Lean build here)
out/clever-redis-cc --port $P0 > /dev/null 2>&1 & pc=$!
out/clever-redis --port $P1 > /dev/null 2>&1 & pl=$!
for p in $P0 $P1; do for _ in $(seq 200); do cli $p ping > /dev/null 2>&1 && break; sleep 0.05; done; done
: > out/diff.cclean.log
# Expiry is wall-clock: a PTTL inside an EXEC (not canonicalised by rdiff) or a key with a
# millisecond TTL (DBSIZE, EXISTS) can differ when a millisecond boundary falls between the two servers' replies; a seed with a mismatch
# is run again (up to 3 times) and the transient mismatches are kept in out/diff.cclean.retries.
: > out/diff.cclean.retries
for seed in 1 2 3 4; do
  try=0; ok=0
  while [ $try -lt 3 ] && [ $ok = 0 ]; do
    try=$((try + 1))
    cli $P0 flushall > /dev/null; cli $P1 flushall > /dev/null
    if out/rdiff --ports $P0,$P1 --seed $seed --seqs $(( SEQS / 4 )) --len 60 > out/diff.cclean.one 2> /dev/null; then ok=1
    else { echo "seed $seed attempt $try:"; grep -A2 '^MISMATCH' out/diff.cclean.one; } >> out/diff.cclean.retries; fi
  done
  cat out/diff.cclean.one >> out/diff.cclean.log
  [ $ok = 1 ] || { kill $pc $pl; grep -v '^DIVERGED' out/diff.cclean.one | tail; echo "FAIL: cleverc vs Lean, seed $seed"; exit 1; }
  [ $try = 1 ] || echo "  (seed $seed: identical on attempt $try; the earlier attempts' mismatches: out/diff.cclean.retries)"
done
kill $pc $pl; sleep 0.3
grep '^difftest:' out/diff.cclean.log | sed 's/^/differential (cleverc build vs Lean build): /'

# 4. malformed frames, byte for byte vs Redis 7.4.2 and Valkey
tools/servers.sh start out/clever-redis-cc
out/rfuzz --ports $P0,$P1,$P2 --seed 7 --n "$FRAMES" > out/frames.cc.log 2> /dev/null || { tools/servers.sh stop; tail out/frames.cc.log; echo "FAIL: frames"; exit 1; }
tools/servers.sh stop
tail -1 out/frames.cc.log | sed 's/^/frames (cleverc build): /'

# 5. AOF crash safety of the cleverc build
tools/crash.sh "${CRASH_ROUNDS:-40}" "${KILL_ROUNDS:-8}" out/clever-redis-cc > out/crash.cc.log 2>&1 || { tail -20 out/crash.cc.log; echo "FAIL: crash"; exit 1; }
tail -1 out/crash/receipt.txt | sed 's/^/AOF crash safety (cleverc build): /'
echo "clever-redis: ok"
