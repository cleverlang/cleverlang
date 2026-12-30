#!/usr/bin/env bash
# `clever test` runs what an edit affects and nothing else (`Proof.TestKey`, `Build.TestCache`).
# Whatever the edit, what it reports is what `--no-cache` reports, and:
#
# * a test that reaches nothing the edit changed is `[cached]`; one that does is run;
# * a bug fails at once, a second time too (a failure is never kept), and its fix passes;
# * a damaged record is none; a test that reaches a capability or its model always runs.
#
#   CLEVER=.lake/build/bin/clever tests/buildsys/incr_test.sh [CASE..]
#
# Every case has its own copy of the program and of the warm cache; they run side by side.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
export CLEVER_STD=${CLEVER_STD:-$PWD/lib/std}
T=$(mktemp -d "${TMPDIR:-/tmp}/incrtest.XXXXXX"); trap 'rm -rf "$T"' EXIT
T=$(cd "$T" && pwd -P)
unset CLEVER_CACHE CLEVER_BUILD_CACHE CLEVER_CACHE_VERBOSE CLEVER_ELAB_CACHE CLEVER_ELAB_VERBOSE \
  CLEVER_INCR_VERIFY CLEVER_BUILD_TIMING

mkdir -p "$T/warm/p"
printf '[package]\nname = "p"\n' > "$T/warm/p/clever.toml"
# ---- the code under test, in a file of its own
cat > "$T/warm/p/code.clvr" <<'P'
package p

const LIMIT: U64 = 50u64
const TABLE: Array<U64, 3> = [2u64, 3u64, 5u64]
data Pt(val x: U64, val y: U64)
data Other(val z: U64)
trait Sized { fun size(&this): U64 }
impl Sized for Pt { fun size(&this): U64 = this.x +% this.y }
impl Sized for Other { fun size(&this): U64 = this.z }
enum Shape { Dot, Box(val w: U64) }

fun leafA(x: U64): U64 = x +% 1u64
fun midA(x: U64): U64 { val one = leafA(x); one +% 0u64 }
fun fa(x: U64): U64 = midA(x)
fun fb(x: U64): U64 = x *% 2u64
fun cap(x: U64): U64 = if (x > LIMIT) { LIMIT } else { x }
fun prime(i: U64): U64 = TABLE[i % 3u64]
fun corner(n: U64): U64 { val p = Pt(n, 1u64); p.x +% p.y }
fun <T: Sized> sized(v: &T): U64 = v.size()
fun sizePt(n: U64): U64 = sized(Pt(n, 2u64))
fun sizeOther(n: U64): U64 = sized(Other(n))
fun area(s: Shape): U64 = when (s) {
  is Shape.Dot -> 0u64
  is Shape.Box -> s.w *% s.w
}
fun guarded(x: U64): U64 requires x < 100u64 { x + 1u64 }
fun atMost(x: U64): U64 ensures result <= 7u64 { x % 8u64 }
fun hide(k: Secret<U64>): Secret<U64> = k ^ 5u64
fun unused(x: U64): U64 = x
P
cat > "$T/warm/p/main.clvr" <<'P'
package p

data Tally(val count: U64)
fun Tally.add(&mut this, n: U64): U64 {
  this = Tally(this.count +% n)
  this.count
}
cap class TallyCap models Tally {
  extern fun add(&mut this, n: U64): U64
}
fun tick(d: &mut TallyCap, n: U64): U64 = d.add(n)
fun later(c: &mut Clock): U64 = c.now()

test "a" { checkEq(fa(1u64), 2u64) }
test "b" { checkEq(fb(4u64), 8u64) }
test "limit" { checkEq(cap(1000u64), 50u64) }
test "table" { checkEq(prime(1u64), 3u64) }
test "layout" { checkEq(corner(3u64), 4u64) }
test "impl" { checkEq(sizePt(3u64), 5u64) }
test "other impl" { checkEq(sizeOther(3u64), 3u64) }
test "enum" { checkEq(area(Shape.Box(3u64)), 9u64) }
test "traps" { checkTrap("precondition", guarded(100u64)) }
test "secret" { val k: Secret<U64> = 1u64
  checkEq(hide(k), 4u64) }
test "every b" (x: U64) { checkEq(fb(x), x +% x) }
test "at most" { checkEq(atMost(9u64), 1u64) }
law aStep(x: U64): fa(x) == x +% 1u64
law bEven(x: U64): fb(x) & 1u64 == 0u64
test "capability" (d: &mut TallyCap) { check(tick(d, 0u64) == d.add(0u64)) }
test "model" { var d = Tally(1u64)
  checkEq(d.add(2u64), 3u64) }
test "clock" (c: ClockAt) { check(c.next == c.next) }
P
ALWAYS='"capability"|"model"|"clock"'

N=(--n 60)
run() { "$C" test p/main.clvr "${N[@]}" "$@" 2>&1 < /dev/null; echo "exit $?"; }
warm() { CLEVER_CACHE=$PWD/cache run "$@"; }
( cd "$T/warm" && warm > first; warm > second )
[[ $(tail -1 "$T/warm/first") == "exit 0" ]] || { echo "FAIL the program itself"; cat "$T/warm/first"; exit 1; }

# a report without what the cache says of itself
plain() { sed -e 's/ \[cached\]$//' -e '/ passed (/d'; }
# the names of the tests and laws of a report that were run
ran() { grep -E '^(ok|FAIL|untested|error) (test|law) ' "$1" | grep -v '\[cached\]$' |
  sed -E -e 's/^[a-zA-Z]+ test ("[^"]*").*/\1/' -e 's/^[a-zA-Z]+ law (p::)?([A-Za-z0-9_.]+).*/\2/' | sort | tr '\n' ' ' ; }
want() { printf '%s\n' "$@" '"capability"' '"clock"' '"model"' | sed '/^$/d' | sort | tr '\n' ' '; }
edit() { # FILE OLD NEW: the one place that says OLD says NEW
  python3 -I - "$1" "$2" "$3" <<'P'
import sys
f, old, new = sys.argv[1:]
s = open(f).read()
assert s.count(old) == 1, (old, s.count(old))
open(f, "w").write(s.replace(old, new))
P
}
setup() { mkdir -p "$T/$1" && cp -R "$T/warm/." "$T/$1/" && cd "$T/$1"; }
bad() { local f; echo "FAIL $n: $1"; shift; for f in "$@"; do sed 's/^/    /' "$f" | head -40; done; fail=1; }

# agree FILE: a run with the cache says what one without says
agree() {
  run --no-cache > "$1.all"
  cmp -s <(plain < "$1") <(plain < "$1.all") || { bad "another report than --no-cache"; diff <(plain < "$1") <(plain < "$1.all") | head -10; }
  grep -q '\[cached\]' "$1.all" && bad "--no-cache answered from the cache" "$1.all"
}
expect() { # FILE EXIT [NAME..]: exactly these ran (and the ones that always do)
  local f=$1 code=$2; shift 2
  [[ $(tail -1 "$f") == "exit $code" ]] || bad "not exit $code" "$f"
  [[ $(ran "$f") == $(want "$@") ]] || { bad "ran the wrong tests"; echo "    ran:  $(ran "$f")"; echo "    want: $(want "$@")"; }
}
done_() { [[ $fail == 0 ]] && echo "ok   $n"; }

# right NAME FILE OLD NEW [TEST..]: an edit after which all still pass and exactly TEST.. run
right() {
  n=$1; fail=0; setup "$n"; edit "$2" "$3" "$4" || { bad "the edit"; return; }; shift 4
  warm > one; expect one 0 "$@"; agree one
  warm > two; expect two 0
  # each step of the front end that starts from the last run, against the whole
  rm -rf cache; cp -R "$T/warm/cache" cache
  CLEVER_INCR_VERIFY=1 warm > verify; cmp -s one verify || bad "CLEVER_INCR_VERIFY says something else" verify
  done_
}
# wrong NAME FILE OLD NEW FAILING [TEST..]: FAILING fails, twice; TEST.. ran the first time; undone,
# all is as before
wrong() {
  n=$1; fail=0; setup "$n"; edit "$2" "$3" "$4" || { bad "the edit"; return; }; local f=$2 failing=$5; shift 5
  warm > one; expect one 4 "$@"; agree one
  grep -qE "^FAIL (test|law) (p::)?$failing" one || bad "$failing does not fail" one
  warm > two; [[ $(tail -1 two) == "exit 4" ]] || bad "passes the second time" two
  grep -qE "^FAIL (test|law) (p::)?$failing" two || bad "$failing does not fail the second time" two
  cp "$T/warm/$f" "$f"; warm > back; [[ $(tail -1 back) == "exit 0" ]] || bad "undone, it fails" back
  done_
}

K=p/code.clvr
M=p/main.clvr
case_unchanged() { n=unchanged; fail=0; setup $n; expect second 0; agree second
  grep -qE '^18 passed \(15 cached, 3 ran\)$' second || bad "no summary" second
  warm --all > forced; grep -q '\[cached\]' forced && bad "--all answered from the cache" forced
  ( N=(--n 61); warm > more ); expect more 0 '"every b"' aStep bEven atMost.ensures.0
  warm --seed 9 > seed; expect seed 0 '"every b"' aStep bEven atMost.ensures.0
  warm --law aStep > one; grep -q '^ok law aStep .*\[cached\]$' one || bad "--law is not answered" one
  warm --json > json; sed '$d' json | python3 -I -c 'import json,sys; d=json.load(sys.stdin); assert sum(bool(t.get("cached")) for t in d["tests"]+d["laws"]) >= 15' || bad "--json" json
  [[ $(stat -f %Lp cache/tests 2> /dev/null || stat -c %a cache/tests) == 700 ]] || bad "cache/tests is not 0700"
  done_; }
# a file all of whose tests can be answered is answered without its front end
case_suite() { n=suite; fail=0; setup $n
  python3 -I - <<'P'
import re
s = open("p/main.clvr").read()
open("p/main.clvr", "w").write(s[:s.index('test "capability"')])
P
  warm > one; warm > two; cmp -s <(plain < one) <(plain < two) || bad "another report" two
  grep -qE '^15 passed \(15 cached, 0 ran\)$' two || bad "not all cached" two
  edit $K 'fun fb(x: U64): U64 = x *% 2u64' 'fun fb(x: U64): U64 = x *% 3u64'
  # a file of laws only has the summary too
  edit p/main.clvr 'package p' $'package p\n// again'
  "$C" test "$CLEVER_STD/../../examples/goldilocks_laws.clvr" "${N[@]}" --no-cache > laws 2>&1
  grep -qE '^[0-9]+ passed \(0 cached, [0-9]+ ran\)$' laws || bad "laws only: no summary" laws
  warm > three; [[ $(tail -1 three) == "exit 4" ]] || bad "a bug passes" three
  done_; }
# a fix that is not the old text
case_mended() { n=mended; fail=0; setup $n
  edit $K 'fun leafA(x: U64): U64 = x +% 1u64' 'fun leafA(x: U64): U64 = x +% 2u64'
  warm > one; [[ $(tail -1 one) == "exit 4" ]] || bad "the bug passes" one
  edit $K 'fun leafA(x: U64): U64 = x +% 2u64' 'fun leafA(x: U64): U64 = 1u64 +% x'
  warm > two; expect two 0 '"a"' aStep; agree two; done_; }
# damaged records: each way, every test runs and says what it said
case_damaged() { n=damaged; fail=0; setup $n; local how f
  for how in empty cut flipped swapped garbage; do
    rm -rf cache; cp -R "$T/warm/cache" cache
    python3 -I - "$how" <<'P'
import glob, sys
how = sys.argv[1]; fs = sorted(glob.glob("cache/tests/*/*.pass")); assert len(fs) >= 15, fs
old = [open(f, "rb").read() for f in fs]
for i, f in enumerate(fs):
    b = old[i]
    if how == "empty": b = b""
    elif how == "cut": b = b[:len(b) // 2]
    elif how == "flipped": b = b.replace(b"\n", b"\n9", 2)
    elif how == "swapped": b = old[(i + 1) % len(fs)]
    else: b = bytes(range(256)) * 3
    open(f, "wb").write(b)
P
    warm > "$how"; grep -q '\[cached\]' "$how" && bad "$how: answered from a damaged record" "$how"
    [[ $(tail -1 "$how") == "exit 0" ]] || bad "$how: fails" "$how"
    warm > "$how.again"; expect "$how.again" 0
  done; done_; }
# a cache that cannot be written is one that has nothing
case_readonly() { n=readonly; fail=0; setup $n; rm -rf cache; : > cache
  warm > one; [[ $(tail -1 one) == "exit 0" ]] || bad "fails" one; grep -q '\[cached\]' one && bad "cached" one; done_; }
# a test added first moves the others: they are the same tests
case_added() { n=added; fail=0; setup $n
  edit $M 'test "a" {' $'test "new" { checkEq(unused(3u64), 3u64) }\ntest "a" {'
  warm > one; expect one 0 '"new"'; agree one; done_; }
# a directory: each file's tests
case_directory() { n=directory; fail=0; setup $n
  dir() { "$C" test p "${N[@]}" 2>&1 < /dev/null; echo "exit $?"; }
  CLEVER_CACHE=$PWD/cache dir > one; CLEVER_CACHE=$PWD/cache dir > two
  [[ $(tail -1 two) == "exit 0" ]] || bad "fails" two
  [[ $(ran two) == $(want) ]] || bad "ran the wrong tests" two
  edit $K 'fun leafA(x: U64): U64 = x +% 1u64' 'fun leafA(x: U64): U64 = x +% 2u64'
  CLEVER_CACHE=$PWD/cache dir > three; grep -q '^FAIL test "a"' three || bad "the bug passes" three; done_; }

cases() {
  echo "case_unchanged"; echo "case_suite"; echo "case_mended"; echo "case_damaged"
  echo "case_readonly"; echo "case_added"; echo "case_directory"
  # ---- what the edit reaches
  echo "right other_function $K 'fun unused(x: U64): U64 = x' 'fun unused(x: U64): U64 = x +% 77u64'"
  echo "right callee $K 'fun leafA(x: U64): U64 = x +% 1u64' 'fun leafA(x: U64): U64 = 1u64 +% x' '\"a\"' aStep"
  echo "right caller $K 'fun fb(x: U64): U64 = x *% 2u64' 'fun fb(x: U64): U64 = x +% x' '\"b\"' '\"every b\"' bEven"
  echo "right const_right $K 'LIMIT: U64 = 50u64' 'LIMIT: U64 = 49u64 + 1u64'"
  echo "right data_field $K 'data Pt(val x: U64, val y: U64)' 'data Pt(val x: U64, val y: U64, val w: U64 = 0u64)' '\"layout\"' '\"impl\"'"
  echo "right impl_right $K 'this.x +% this.y' 'this.y +% this.x' '\"impl\"'"
  echo "right enum_field $K 'Box(val w: U64)' 'Box(val w: U64, val h: U64 = 1u64)' '\"enum\"'"
  echo "right noabort $K 'fun fb(x' \$'@noabort\nfun fb(x' '\"b\"' '\"every b\"' bEven"
  echo "right effect $K 'fun fb(x: U64): U64 = x *% 2u64' 'fun fb(x: U64): U64 = if (x == 0u64) { 0u64 / 1u64 } else { x *% 2u64 }' '\"b\"' '\"every b\"' bEven"
  echo "right limits $M 'data Tally' \$'@limits(heap = 1 MiB)\ndata Tally' '\"a\"' '\"b\"' '\"limit\"' '\"table\"' '\"layout\"' '\"impl\"' '\"other impl\"' '\"enum\"' '\"traps\"' '\"secret\"' '\"every b\"' '\"at most\"' aStep bEven atMost.ensures.0"
  echo "right the_test $M 'checkEq(fb(4u64), 8u64)' 'checkEq(fb(5u64), 10u64)' '\"b\"'"
  echo "right the_law $M 'law aStep(x: U64): fa(x) == x +% 1u64' 'law aStep(x: U64): x +% 1u64 == fa(x)' aStep"
  # ---- what is the same Core
  echo "right comment $K 'fun leafA' \$'// about a\n\nfun leafA'"
  echo "right local_renamed $K 'val one = leafA(x); one +% 0u64' 'val uno = leafA(x); uno +% 0u64'"
  echo "right moved $K \$'fun fb(x: U64): U64 = x *% 2u64\n' \$'fun unused2(x: U64): U64 = x\nfun fb(x: U64): U64 = x *% 2u64\n'"
  # ---- bugs
  echo "wrong bug_callee $K 'fun leafA(x: U64): U64 = x +% 1u64' 'fun leafA(x: U64): U64 = x +% 2u64' '\"a\"' '\"a\"' aStep"
  echo "wrong bug_lines $K 'fun leafA(x: U64): U64 = x +% 1u64' \$'\n\nfun leafA(x: U64): U64 =\n  x +% 2u64' '\"a\"' '\"a\"' aStep"
  echo "wrong bug_property $K 'fun fb(x: U64): U64 = x *% 2u64' 'fun fb(x: U64): U64 = if (x == 123456789u64) { 1u64 } else { x *% 2u64 }' '\"every b\"' '\"b\"' '\"every b\"' bEven"
  echo "wrong bug_const $K 'LIMIT: U64 = 50u64' 'LIMIT: U64 = 51u64' '\"limit\"' '\"limit\"'"
  echo "wrong bug_table $K '[2u64, 3u64, 5u64]' '[2u64, 4u64, 5u64]' '\"table\"' '\"table\"'"
  echo "wrong bug_impl $K 'this.x +% this.y' 'this.x' '\"impl\"' '\"impl\"'"
  echo "wrong bug_enum $K 's.w *% s.w' 's.w' '\"enum\"' '\"enum\"'"
  echo "wrong bug_requires $K 'requires x < 100u64' 'requires x < 101u64' '\"traps\"' '\"traps\"'"
  # a contract that is still true says nothing of the value: the caller's test runs, and fails
  echo "wrong contract_kept $K 'x % 8u64' 'x % 7u64' '\"at most\"' '\"at most\"' atMost.ensures.0"
  echo "wrong bug_ensures $K 'x % 8u64' 'x % 9u64' atMost.ensures.0 '\"at most\"' atMost.ensures.0"
  echo "wrong bug_secret $K 'k ^ 5u64' 'k ^ 4u64' '\"secret\"' '\"secret\"'"
  # a contract that is still true says nothing of the value: the caller's test runs
  echo "wrong bug_test $M 'checkEq(sizeOther(3u64), 3u64)' 'checkEq(sizeOther(3u64), 4u64)' '\"other impl\"' '\"other impl\"'"
}
jobs_=$(( $(getconf _NPROCESSORS_ONLN 2> /dev/null || echo 4) / 2 )); (( jobs_ > 1 )) || jobs_=2
k=0
while IFS= read -r c; do
  if [[ $# -gt 0 ]]; then
    want_=no; for w in "$@"; do [[ " ${c#case_} " == *" $w "* ]] && want_=yes; done; [[ $want_ == yes ]] || continue; fi
  k=$((k + 1)); echo "$c" > "$T/case.$k"
done < <(cases)
for ((i = 1; i <= k; i++)); do
  while (( $(jobs -rp | wc -l) >= jobs_ )); do sleep 0.05; done
  ( eval "$(cat "$T/case.$i")" ) > "$T/log.$i" 2>&1 &
done
wait
for ((i = 1; i <= k; i++)); do cat "$T/log.$i"; done | tee "$T/all"
ok=$(grep -c '^ok ' "$T/all"); (( ok == k )) || { echo "incr_test: $((k - ok)) of $k cases FAILED"; exit 1; }
echo "incr_test: $k cases, each as \`clever test --no-cache\`"
