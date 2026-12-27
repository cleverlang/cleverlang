#!/usr/bin/env bash
# clever-sqlite (/Users/betterclever/projects/clever-sqlite, untouched) built by cleverc, checked
# against the same program built by the Lean `clever` and against /usr/bin/sqlite3, with the
# application's own tools. Works in a copy under /tmp/cleverc-apps/w (its tools write into
# out/; its clever.toml reaches std through ../../cleverlang/lib/std, copied next to it).
#   scripts/app_sqlite.sh [SESSIONS] [FUZZ]        receipt lines on stdout
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
N=${1:-500}
FUZZ=${2:-2000}
W=${APPS_W:-/tmp/cleverc-apps/w}
SRC=/Users/betterclever/projects/clever-sqlite
LEAN=${LEAN_CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
mkdir -p "$W/cleverlang/lib"
[ -d "$W/cleverlang/lib/std" ] || cp -R /Users/betterclever/projects/cleverlang/lib/std "$W/cleverlang/lib/"
rsync -a --exclude out "$SRC" "$W/"
Q=$W/clever-sqlite
cd "$Q"
mkdir -p out
if [ ! -x out/clever-sqlite ]; then CLEVER_BIN=$LEAN tools/build.sh out/clever-sqlite --release > /dev/null; fi
if [ ! -x out/sqdiff ]; then CLEVER_BIN=$LEAN tools/build_tests.sh > /dev/null; fi
"$here/bin/cleverc" build src/main.clvr -o out/clever-sqlite-cc
echo "built: out/clever-sqlite (Lean clever) $(wc -c < out/clever-sqlite | tr -d ' ') bytes; out/clever-sqlite-cc (cleverc) $(wc -c < out/clever-sqlite-cc | tr -d ' ') bytes"

# 1. bidirectional binary interop with /usr/bin/sqlite3 (the cleverc build)
BIN=out/clever-sqlite-cc tools/interop.sh > out/interop.cc.log 2>&1 || { tail out/interop.cc.log; echo "FAIL: interop"; exit 1; }
tail -1 out/interop.cc.log | sed 's/^/interop (cleverc build): /'

# 2. the differential test against /usr/bin/sqlite3, for both builds
tools/diff.sh "$N" 30 1 out/clever-sqlite-cc > out/diff.cc.log 2>&1 || true
cp out/diff/run-1/divergences.txt out/divergences.cc.txt
tail -1 out/diff.cc.log | sed 's/^/difftest vs sqlite3 (cleverc build): /'
tools/diff.sh "$N" 30 1 out/clever-sqlite > out/diff.lean.log 2>&1 || true
cp out/diff/run-1/divergences.txt out/divergences.lean.txt
tail -1 out/diff.lean.log | sed 's/^/difftest vs sqlite3 (Lean build):    /'
cmp -s out/divergences.cc.txt out/divergences.lean.txt || { diff out/divergences.lean.txt out/divergences.cc.txt; echo "FAIL: the builds diverge from sqlite3 differently"; exit 1; }
echo "divergences from sqlite3: identical lists for both builds ($(wc -l < out/divergences.cc.txt | tr -d ' ') sessions; an application issue, the same in both)"

# 3. the cleverc build vs the Lean build directly, on every session of the differential test:
# stdout, stderr, exit status and the database file written, byte for byte
D=$Q/out/cmp
rm -rf "$D"; mkdir -p "$D"
cp out/diff/run-1/*.sql "$D/"
one() {
  s=$1; cd "$D"
  rm -f "$s.cc.db" "$s.ln.db"
  set +e
  "$Q/out/clever-sqlite-cc" "$s.cc.db" < "$s.sql" > "$s.cc.out" 2> "$s.cc.err"; a=$?
  "$Q/out/clever-sqlite" "$s.ln.db" < "$s.sql" > "$s.ln.out" 2> "$s.ln.err"; b=$?
  set -e
  if [ $a != $b ] || ! cmp -s "$s.cc.out" "$s.ln.out" || ! cmp -s "$s.cc.err" "$s.ln.err" || ! cmp -s "$s.cc.db" "$s.ln.db"; then echo "DIFF $s"; else echo "SAME $s"; fi
}
export -f one; export D Q
ls "$D" | sed -n 's/^\(s[0-9]*\)\.sql$/\1/p' | xargs -P 8 -I{} bash -c 'one {}' > "$D/results.txt"
same=$(grep -c '^SAME' "$D/results.txt" || true); diffn=$(grep -c '^DIFF' "$D/results.txt" || true)
echo "cleverc build vs Lean build: $N sessions: $same identical (stdout, stderr, exit status, database file bytes), $diffn differ"
[ "$diffn" = 0 ] || { grep '^DIFF' "$D/results.txt" | head; exit 1; }

# 4. crash safety of the rollback journal (the cleverc build)
BIN=out/clever-sqlite-cc tools/crash.sh "${CRASH_ROUNDS:-40}" "${KILL_ROUNDS:-8}" > out/crash.cc.log 2>&1 || { tail out/crash.cc.log; echo "FAIL: crash"; exit 1; }
tail -1 out/crash.cc.log | sed 's/^/crash safety (cleverc build): /'

# 5. malformed databases (the cleverc build), then both builds on every mutated file
tools/fuzz.sh "$FUZZ" 7 out/clever-sqlite-cc 8 > out/fuzz.cc.log 2>&1 || { tail out/fuzz.cc.log; echo "FAIL: fuzz"; exit 1; }
tail -1 out/fuzz.cc.log | sed 's/^/fuzz (cleverc build): /'
F=$Q/out/fuzz-7
fone() {
  d=$1
  mkdir -p "$d/cc" "$d/ln"
  for b in cc ln; do
    bin=$Q/out/clever-sqlite-cc; [ $b = ln ] && bin=$Q/out/clever-sqlite
    cp "$d/orig.db" "$d/$b/f.db" 2> /dev/null || return 0
    set +e
    (cd "$d/$b" && timeout 20 "$bin" --verify-db f.db > v.out 2> v.err; echo $? > v.st; timeout 20 "$bin" f.db < "$F/q.sql" > q.out 2> q.err; echo $? > q.st)
    set -e
  done
  for x in v.out v.err v.st q.out q.err q.st f.db; do cmp -s "$d/cc/$x" "$d/ln/$x" || { echo "DIFF $d $x"; return 0; }; done
  echo "SAME $d"
}
export -f fone; export F
# keep a pristine copy of each mutated file (the fuzz run's own script changed f.db)
for d in "$F"/runs/*; do cp "$F/files/f$(basename "$d").db" "$d/orig.db"; done
ls -d "$F"/runs/* | xargs -P 8 -I{} bash -c 'fone {}' > "$F/cmp.txt"
same=$(grep -c '^SAME' "$F/cmp.txt" || true); diffn=$(grep -c '^DIFF' "$F/cmp.txt" || true)
echo "cleverc build vs Lean build on the mutated files: $same identical (--verify-db and the read/write script: stdout, stderr, status, resulting file), $diffn differ"
[ "$diffn" = 0 ] || { grep '^DIFF' "$F/cmp.txt" | head; exit 1; }
echo "clever-sqlite: ok"
