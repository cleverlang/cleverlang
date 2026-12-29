#!/usr/bin/env bash
# An edit is checked and built from what the last build left (`Build.FrontCache`,
# `Core.Checked.again`, `Flow.Relower`, `Pkg.resolve`'s `Kept`). Whatever the edit, the answer is
# the one a build from nothing gives:
#
# * an edit that is right gives the same messages, the same exit code and the same executable, byte
#   for byte, and did take the short way;
# * so is an edit that moves lines, adds functions, or adds fields to a record: what comes after it is
#   not checked again, and its warnings, errors and trap sites are at the lines they are at now;
# * an edit that is wrong (a move, a borrow, an effect that breaks a caller, a leaked secret, the
#   use of a capability) is refused with the same message, and leaves the cache as good as it was.
#
#   CLEVER=.lake/build/bin/clever tests/buildsys/incr_check.sh [CASE..]
#
# Every case has its own copy of the program and of the warm cache; they run side by side.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
export CLEVER_STD=${CLEVER_STD:-$PWD/lib/std}
T=$(mktemp -d "${TMPDIR:-/tmp}/incr.XXXXXX"); trap 'rm -rf "$T"' EXIT
T=$(cd "$T" && pwd -P)
unset CLEVER_CACHE CLEVER_BUILD_CACHE CLEVER_TV CLEVER_BUILD_TIMING CLEVER_BUILD_DUMP \
  CLEVER_TRACE_EXEC CLEVER_ELAB_CACHE CLEVER_ELAB_VERBOSE CLEVER_INCR_VERIFY CLEVER_CHECK_JOBS

# ---- the program: `main` and the functions that say something about their callees are in one
# file, the leaves that are edited in another
mkdir -p "$T/warm/p"
printf '[package]\nname = "p"\n' > "$T/warm/p/clever.toml"
cat > "$T/warm/p/leaf.clvr" <<'P'
package p

data Acc(val name: Bytes, val bal: U64)

fun step(x: U64): U64 = x +% 3u64
fun adder(a: U64, b: U64): U64 = a +% b
fun safeAdd(a: U64, b: U64): U64 = adder(a, b)
fun hotLeaf(x: U64): U64 = x ^ (x >> 7)
fun closeAcc(a: Acc): U64 = a.bal
fun spend(a: Acc): U64 {
  val n = a.bal
  val t = closeAcc(a)
  n +% t
}
fun bump(x: &mut U64, y: &mut U64) { x = x +% y }
fun borrowTwo(n: U64): U64 {
  var x = n
  var y = 2u64
  bump(x, y)
  x
}
fun mask(k: Secret<U64>): Secret<U64> = k ^ 5u64
fun publicPart(k: Secret<U64>, n: U64): U64 = n
fun pick(t: &Array<U64, 4>, k: Secret<U64>, i: U64): U64 = t[i & 3u64]
fun label(n: U64): Bytes = if (n == 0u64) { b"none" } else { b"some" }
fun other(): Bytes = b"zeta"
fun cell(i: U64): U64 = i *% 7u64
fun isEven(n: U64): Bool decreases (n) = if (n == 0u64) { true } else { isOdd(n - 1u64) }
fun isOdd(n: U64): Bool decreases (n) = if (n == 0u64) { false } else { isEven(n - 1u64) }
fun lone(n: U64): U64 = n
fun shown(n: U64): String = "<${n / 3u64}>"
fun late(n: U64): U64 {
  var five = n / 5u64
  five = five + 1u64
  if (n > 90u64) { val five = 6u64; return five }
  five
}
fun eat(o: Out): U64 = 1u64
fun say(o: &mut Out, n: U64) { o.printU64(n) }
P
cat > "$T/warm/p/main.clvr" <<'P'
package p
import std.Monoid

data Sum(val v: U64)
impl Monoid for Sum {
  fun empty(): Sum = Sum(0u64)
  fun combine(a: Sum, b: Sum): Sum = Sum(safeAdd(a.v, b.v))
}
fun total(xs: &Slice<U64>): U64 = (par reduce for (i, x in xs.elements()) { Sum(x) }).v

@noabort
export fun hot(x: U64): U64 = hotLeaf(x) +% 1u64

fun table(): U64 {
  var t: Array<U64, 16> = [0u64; 16]
  par for (i, e in t.elements()) { e = cell(i) }
  t[3u64] +% t[15u64]
}

fun purse(n: U64): U64 = spend(Acc(b"a", n))

fun main(io: Io): U8 {
  val xs: Array<U64, 4> = [1u64, 2u64, 3u64, 4u64]
  io.out.printU64(total(xs))
  io.out.printU64(step(hot(9u64)))
  io.out.printU64(purse(7u64))
  io.out.printU64(borrowTwo(5u64))
  io.out.printU64(publicPart(mask(3u64), 8u64) +% pick(xs, 1u64, 2u64))
  io.out.write(label(1u64))
  io.out.write(other())
  io.out.printU64(table() +% lone(2u64))
  io.out.write(shown(late(40u64)))
  say(io.out, 6u64)
  if (isEven(10u64) && eat(io.out) == 1u64) 0u8 else 1u8
}
P
# a program with a capability of its own (always checked whole)
mkdir -p "$T/warm/q"
printf '[package]\nname = "q"\n' > "$T/warm/q/clever.toml"
cat > "$T/warm/q/leaf.clvr" <<'P'
package q

data Deletions(val count: U64)
fun Deletions.destroy(&mut this, n: U64): U64 {
  this = Deletions(this.count +% n)
  this.count
}
cap class DestructiveCap models Deletions {
  extern fun destroy(&mut this, n: U64): U64
}
fun quiet(d: &mut DestructiveCap, n: U64): U64 = n
fun hold(d: DestructiveCap, n: U64): U64 = n
fun pass(d: DestructiveCap, n: U64): U64 = hold(d, n)
P
cat > "$T/warm/q/main.clvr" <<'P'
package q
export fun top(d: &mut DestructiveCap, n: U64): U64 = quiet(d, n) +% 1u64
export fun drop(d: DestructiveCap, n: U64): U64 = pass(d, n)
export fun idle(n: U64): U64 = n
P

# a standard library with an `@native` pair (only the library may have one)
mkdir -p "$T/warm/n" "$T/warm/std"
cp -R "$CLEVER_STD/." "$T/warm/std/"
mkdir "$T/warm/std/src/incr"
printf '[package]\nname = "n"\n' > "$T/warm/n/clever.toml"
cat > "$T/warm/std/src/incr/incr.clvr" <<'P'
package std

fun incrLeaf(x: U64): U64 = x >> 1
fun incrHalveV(x: U64): U64 = incrLeaf(x)
@native(incrHalveV)
fun incrHalve(x: U64): U64 = x >> 1
fun incrHalved(x: U64): U64 = incrHalve(x)
P
cat > "$T/warm/n/main.clvr" <<'P'
package n
import std.incr.incrHalved

fun main(io: Io): U8 {
  io.out.printU64(incrHalved(12u64))
  0u8
}
P

# ---- the commands, in the case's directory: their output, then `exit N`
cmd() {
  case $1 in
    check) "$C" check p/main.clvr ;;
    dev) "$C" c p/main.clvr --exe --dev -o p.exe ;;
    strict) "$C" c p/main.clvr --exe --dev --require-noabort -o p.strict ;;
    exe) "$C" c p/main.clvr --exe -o p.opt ;;
    qcheck) "$C" check q/main.clvr ;;
    qeffects) "$C" check --effects q/main.clvr ;;
    ncheck) CLEVER_STD=../std "$C" check n/main.clvr ;;
    ndev) CLEVER_STD=../std "$C" c n/main.clvr --exe --dev -o n.exe ;;
    qc) "$C" c q/main.clvr -o q.c ;;
  esac
  echo "exit $?"
}
run() { CLEVER_CACHE=$2 cmd "$1" 2>&1 < /dev/null; }
short='functions elaborated and checked again'

( cd "$T/warm" && for k in check dev strict exe qcheck qeffects qc ncheck ndev; do run $k "$T/warm/cache" > "$k.out"; done )
for k in check dev strict exe qcheck qeffects qc ncheck ndev; do
  if [[ $(tail -1 "$T/warm/$k.out") != "exit 0" ]]; then
    if [[ $k == dev ]] && grep -qiE 'llvm|not found' "$T/warm/$k.out"; then
      echo "incr_check: no direct LLVM executables here (skipped)"; exit 0; fi
    echo "FAIL the program itself ($k)"; cat "$T/warm/$k.out"; exit 1
  fi
done
"$T/warm/p.exe" > "$T/warm/ran" || { echo "FAIL the program does not run"; exit 1; }

# ---- the cases
# good NAME [FILE LINE NEW]..: the line of FILE that starts with LINE becomes NEW (`@del`: it goes).
#   Right, and checked on its own (`good`), by the whole check (`whole`), or, where no token changes,
#   by `check` on its own and answered by the whole-build cache (`noted`)
# wrong NAME CMDS TEXT [FILE LINE NEW]..: refused by each of CMDS, with TEXT in the message
edits() { while (( $# >= 3 )); do edit "$1" "$2" "$3" || return 1; shift 3; done; }
edit() {
  python3 -I - "$1" "$2" "$3" <<'P'
import sys
f, line, new = sys.argv[1:]
s = open(f).read().split("\n")
k, = [i for i, l in enumerate(s) if l.startswith(line)]
if new == "@del": del s[k]
else: s[k] = new
open(f, "w").write("\n".join(s))
P
}
setup() { mkdir -p "$T/$1" && cp -R "$T/warm/." "$T/$1/" && cd "$T/$1"; }
same() { # LABEL FILE FILE
  cmp -s "$2" "$3" || { echo "FAIL $1"; diff "$2" "$3" 2>&1 | head -10; return 1; }
}
right() { # how NAME FILE LINE NEW
  local how=$1 n=$2 k bad=0; shift 2; setup "$n" || return
  edits "$@" || { echo "FAIL $n: the edit"; return; }
  for k in check exe dev; do
    CLEVER_ELAB_VERBOSE=1 run $k cache > "$k.verbose"
    grep -v '^clever cache: ' "$k.verbose" > "$k.new"; [[ $k == dev ]] && mv p.exe p.new; [[ $k == exe ]] && mv p.opt p.opt.new
    run $k "cold.$k" > "$k.cold"
    same "$n: $k: another answer than a cold build" "$k.new" "$k.cold" || bad=1
    [[ $(tail -1 "$k.new") == "exit 0" ]] || { echo "FAIL $n: $k: refused"; cat "$k.new"; bad=1; }
    if [[ $how == good || $how$k == notedcheck ]] && ! grep -q "$short" "$k.verbose"; then
      echo "FAIL $n: $k: checked whole"; grep '^clever cache: ' "$k.verbose"; bad=1; fi
    if [[ $how == whole ]] && grep -q "$short" "$k.verbose"; then
      echo "FAIL $n: $k: checked alone"; bad=1; fi
  done
  same "$n: another executable than a cold build" p.new p.exe || bad=1
  same "$n: another optimized executable than a cold build" p.opt.new p.opt || bad=1
  ./p.new > ran.new; echo "exit $?" >> ran.new; ./p.exe > ran.cold; echo "exit $?" >> ran.cold
  same "$n: it runs differently" ran.new ran.cold || bad=1
  # the same edit, every step compared with the whole one (another output: nothing is answered
  # by the whole-build cache)
  rm -rf cache; cp -R "$T/warm/cache" cache
  for k in check dev; do
    CLEVER_INCR_VERIFY=1 run $k cache > "$k.verify"
    same "$n: $k: CLEVER_INCR_VERIFY" "$k.verify" "$k.cold" || bad=1
  done
  # and back: the executable of before
  cp "$T/warm/p/"* p/; run dev cache > back
  same "$n: back again" back "$T/warm/dev.out" || bad=1
  same "$n: back again, the executable" p.exe "$T/warm/p.exe" || bad=1
  [[ $bad == 0 ]] && echo "ok   $n"
}
good() { right good "$@"; }
whole() { right whole "$@"; }
noted() { right noted "$@"; }
wrong() { # NAME CMDS TEXT FILE LINE NEW
  local n=$1 cmds=$2 text=$3 k bad=0; shift 3; setup "$n" || return
  edits "$@" || { echo "FAIL $n: the edit"; return; }
  for k in $cmds; do
    # twice: a refused program leaves nothing the next check could start from
    run "$k" cache > "$k.new"; run "$k" cache > "$k.again"
    run "$k" "cold.$k" > "$k.cold"
    same "$n: $k: another answer than a cold build" "$k.new" "$k.cold" || bad=1
    same "$n: $k: another answer the second time" "$k.again" "$k.cold" || bad=1
    if [[ $(tail -1 "$k.new") == "exit 0" ]]; then echo "FAIL $n: $k: accepted"; bad=1; fi
    grep -qF "$text" "$k.new" || { echo "FAIL $n: $k: no \`$text\`"; cat "$k.new"; bad=1; }
  done
  cp "$T/warm/p/"* p/; cp "$T/warm/q/"* q/; cp "$T/warm/$N" $N
  for k in $cmds; do
    run "$k" cache > "$k.back"; same "$n: $k: back again" "$k.back" "$T/warm/$k.out" || bad=1
  done
  [[ $bad == 0 ]] && echo "ok   $n"
}
# the use of a capability is no error: what a program may do with one is listed, and `clever gate`
# compares the lists
caps() {
  local n=caps_used k bad=0; setup "$n" || return
  "$C" gate q/main.clvr --write-caps --caps caps.expect > /dev/null 2>&1
  edit q/main.clvr "export fun idle" "export fun idle(d: &mut DestructiveCap, n: U64): U64 = d.destroy(n)"
  for k in qcheck qeffects qc; do
    run $k cache > $k.new; [[ $k == qc ]] && mv q.c q.new
    run $k cold.$k > $k.cold
    same "$n: $k: another answer than a cold build" $k.new $k.cold || bad=1
  done
  same "$n: other C than a cold build" q.new q.c || bad=1
  grep '^fun idle: ' "$T/warm/qeffects.out" | grep -q DestructiveCap && { echo "FAIL $n: used before the edit"; bad=1; }
  grep '^fun idle: ' qeffects.new | grep -q DestructiveCap || { echo "FAIL $n: not seen"; cat qeffects.new; bad=1; }
  CLEVER_CACHE=cache "$C" gate q/main.clvr --caps caps.expect > gate.new 2>&1
  [[ $? != 0 ]] && grep -q 'DestructiveCap' gate.new || { echo "FAIL $n: the gate passes"; cat gate.new; bad=1; }
  [[ $bad == 0 ]] && echo "ok   $n"
}

# a right edit below an `@native` alternative is checked alone, as a cold build does it
native_good() {
  local n=native_good k bad=0; setup "$n" || return
  edit $N "fun incrLeaf" "fun incrLeaf(x: U64): U64 = x >> 2"
  for k in ncheck ndev; do
    CLEVER_ELAB_VERBOSE=1 run $k cache > $k.verbose; grep -v '^clever cache: ' $k.verbose > $k.new
    [[ $k == ndev ]] && mv n.exe n.new
    run $k cold.$k > $k.cold
    same "$n: $k: another answer than a cold build" $k.new $k.cold || bad=1
    grep -q "$short" $k.verbose || { echo "FAIL $n: $k: checked whole"; cat $k.verbose; bad=1; }
  done
  same "$n: another executable than a cold build" n.new n.exe || bad=1
  [[ $bad == 0 ]] && echo "ok   $n"
}

L=p/leaf.clvr
N=std/src/incr/incr.clvr
cases() {
  # right
  echo "good const $L 'fun step' 'fun step(x: U64): U64 = x +% 4u64'"
  echo "good new_call $L 'fun step' 'fun step(x: U64): U64 = lone(x) +% 4u64'"
  # one more trap site, before those of the functions after it
  echo "good trap_site $L 'fun lone' 'fun lone(n: U64): U64 = n + 1u64'"
  echo "good trap_site_first $L 'fun step' 'fun step(x: U64): U64 = x + 3u64'"
  # another literal, one more, and one that others have
  echo "good literal $L 'fun label' 'fun label(n: U64): Bytes = if (n == 0u64) { b\"none\" } else { b\"same\" }'"
  echo "good literal_more $L 'fun label' 'fun label(n: U64): Bytes = if (n == 0u64) { b\"none\" } else if (n == 1u64) { b\"one\" } else { b\"some\" }'"
  echo "good literal_shared $L 'fun label' 'fun label(n: U64): Bytes = if (n == 0u64) { b\"zeta\" } else { b\"some\" }'"
  echo "good literal_less $L 'fun label' 'fun label(n: U64): Bytes = b\"some\"'"
  echo "good borrow $L '  bump(x, y)' '  bump(y, x)'"
  # an abort where every caller may
  echo "good abort_allowed $L '  n +% t' '  n / t'"
  # right, and not to be checked alone
  echo "whole signature $L 'fun lone' 'fun lone(n: U64, m: U64 = 1u64): U64 = n +% m'"
  # ---- other lines (`Pkg.Align`)
  echo "good new_line $L 'fun lone' \$'fun more(): U64 = 1u64\nfun lone(n: U64): U64 = n +% more()'"
  echo "good lines_in_body $L 'fun step' \$'fun step(x: U64): U64 {\n  // three more\n\n  val three = 3u64\n  x +% three +% 1u64\n}'"
  echo "good line_added $L '  val n = a.bal' \$'  val n = a.bal\n  val one = 1u64' $L '  n +% t' '  n +% t +% one'"
  echo "good line_removed $L '  val t = closeAcc(a)' '@del' $L '  n +% t' '  n +% closeAcc(a)'"
  echo "good lines_two_files $L '  val n = a.bal' \$'\n  val n = a.bal +% 1u64\n' p/main.clvr 'fun purse' \$'fun purse(n: U64): U64 {\n  // both\n  val s = spend(Acc(b\"a\", n))\n  s + 1u64\n}'"
  # trap sites before and in what is after the edit
  echo "good lines_trap_sites $L 'fun step' \$'fun step(x: U64): U64 {\n  val a = x + 3u64\n\n  val b = a / 1u64\n  b * 1u64\n}'"
  echo "good lines_template $L 'fun shown' \$'fun shown(n: U64): String {\n  val m = n / 3u64\n\n  \"<\${m + 1u64}|\${n / 7u64}>\"\n}'"
  echo "noted comment $L 'fun step' \$'// a note\n\n/* and\n   another */\nfun step(x: U64): U64 = x +% 3u64 // here'"
  echo "noted comment_in_body $L '  val n = a.bal' \$'\n  // the balance\n  val n = a.bal'"
  echo "noted reformat $L 'fun adder' \$'fun adder(\n  a: U64,\n  b: U64\n): U64 =\n  a +% b'"
  echo "noted blank_removed p/main.clvr '@noabort' \$'@noabort\n'"
  # ---- functions and fields nothing else depends on
  echo "good helper $L 'fun lone' \$'fun more(q: U64): U64 = q / 9u64\nfun lone(n: U64): U64 = more(n)'"
  echo "good helper_first $L 'fun step' \$'fun first(q: U64): U64 = adder(q, 9u64)\nfun step(x: U64): U64 = first(x)'"
  echo "good helper_unused $L 'fun lone' \$'fun more(q: U64): U64 = q / 9u64\nfun lone(n: U64): U64 = n'"
  echo "good helpers $L 'fun step' \$'fun deep(q: U64): U64 = deeper(q) +% 1u64\nfun deeper(q: U64): U64 = adder(q, 9u64)\nfun step(x: U64): U64 = deep(x)'"
  echo "good helper_literal $L 'fun other' \$'fun another(): Bytes = b\"new\"\nfun other(): Bytes = another()'"
  echo "good field $L 'data Acc' 'data Acc(val name: Bytes, val bal: U64, val memo: U64 = 5u64)'"
  echo "good field_read $L 'data Acc' 'data Acc(val name: Bytes, val bal: U64, val memo: U64 = 5u64)' $L 'fun closeAcc' 'fun closeAcc(a: Acc): U64 = a.bal +% a.memo'"
  # a secret, a word that already means something: everything is looked at again
  echo "whole field_secret $L 'data Acc' 'data Acc(val name: Bytes, val bal: U64, val pin: Secret<U64> = 5u64)'"
  echo "whole field_middle $L 'data Acc' 'data Acc(val name: Bytes, val memo: Bytes = b\"m\", val bal: U64 = 7u64)' p/main.clvr 'fun purse' 'fun purse(n: U64): U64 = spend(Acc(b\"a\")) +% n'"
  echo "whole helper_impl $L 'fun lone' \$'fun U64.halved(this): U64 = this / 2u64\nfun lone(n: U64): U64 = n.halved()'"
  # wrong
  echo "wrong move 'check dev' 'was moved' $L '  n +% t' '  n +% t +% a.bal'"
  echo "wrong ownership 'check dev' 'is passed as \`&mut\`' $L '  bump(x, y)' '  bump(x, x)'"
  echo "wrong abort_reduce 'check dev' 'can trap; the \`combine\` of a reduction' $L 'fun safeAdd' 'fun safeAdd(a: U64, b: U64): U64 = a + b'"
  echo "wrong abort_reduce_deep 'check dev' 'can trap; the \`combine\` of a reduction' $L 'fun adder' 'fun adder(a: U64, b: U64): U64 = a / b'"
  echo "wrong par_alloc 'check dev' 'may not allocate' $L 'fun cell' 'fun cell(i: U64): U64 = label(i).len'"
  echo "wrong par_alloc_deep 'check dev' 'par for bodies may not' $L 'fun cell' 'fun cell(i: U64): U64 = closeAcc(Acc(other(), i))'"
  echo "wrong cap_borrowed 'check dev' 'capability' $L 'fun say' 'fun say(o: &mut Out, n: U64) { o.printU64(eat(o)) }'"
  echo "wrong abort_noabort strict 'noabort' $L 'fun hotLeaf' 'fun hotLeaf(x: U64): U64 = x + (x >> 7)'"
  echo "wrong secret_leak 'check dev' 'secret' $L 'fun publicPart' 'fun publicPart(k: Secret<U64>, n: U64): U64 = k'"
  echo "wrong secret_index 'check dev' 'secret index' $L 'fun pick' 'fun pick(t: &Array<U64, 4>, k: Secret<U64>, i: U64): U64 = t[k]'"
  echo "wrong secret_arg 'check dev' 'secret' $L 'fun publicPart' 'fun publicPart(k: Secret<U64>, n: U64): U64 = step(k)'"
  echo "wrong type 'check dev' 'leaf.clvr' $L 'fun step' 'fun step(x: U64): U64 = true'"
  echo "wrong unknown 'check dev' 'nowhere' $L 'fun step' 'fun step(x: U64): U64 = nowhere(x)'"
  echo "wrong syntax 'check dev' 'leaf.clvr' $L 'fun step' 'fun step(x: U64): U64 = )'"
  # the same, by what is new: a function that may trap, allocates, leaks or recurs
  echo "wrong helper_reduce 'check dev' 'can trap; the \`combine\` of a reduction' $L 'fun adder' \$'fun sneak(a: U64, b: U64): U64 = a / b\nfun adder(a: U64, b: U64): U64 = sneak(a, b)'"
  echo "wrong helper_noabort strict 'noabort' $L 'fun hotLeaf' \$'fun sneak(a: U64): U64 = a + 1u64\nfun hotLeaf(x: U64): U64 = sneak(x)'"
  echo "wrong helper_alloc 'check dev' 'par for bodies may not' $L 'fun cell' \$'fun sneak(i: U64): U64 = closeAcc(Acc(other(), i))\nfun cell(i: U64): U64 = sneak(i)'"
  echo "wrong two_alloc 'check dev' 'par for bodies may not' $L 'fun cell' 'fun cell(i: U64): U64 = lone(i)' $L 'fun lone' 'fun lone(n: U64): U64 = closeAcc(Acc(other(), n))'"
  echo "wrong helper_leak 'check dev' 'secret' $L 'fun mask' \$'fun sneak(k: Secret<U64>): U64 = k\nfun mask(k: Secret<U64>): Secret<U64> = sneak(k)'"
  echo "wrong helper_leak_arg 'check dev' 'secret' $L 'fun publicPart' \$'fun sneak(k: U64): U64 = k\nfun publicPart(k: Secret<U64>, n: U64): U64 = sneak(k)'"
  echo "wrong helper_cap 'check dev' 'leaf.clvr' $L 'fun say' \$'fun forge(): Out = Out()\nfun say(o: &mut Out, n: U64) { forge().printU64(n) }'"
  echo "wrong helper_move 'check dev' 'was moved' $L 'fun step' \$'fun sneak(a: Acc): U64 = closeAcc(a) +% a.bal\nfun step(x: U64): U64 = sneak(Acc(b\"b\", x))'"
  echo "wrong helper_recursion 'check dev' 'recurs' $L 'fun lone' \$'fun sneak(n: U64): U64 = lone(n)\nfun lone(n: U64): U64 = sneak(n)'"
  echo "wrong helper_twice 'check dev' 'duplicate' $L 'fun lone' \$'fun step(n: U64): U64 = n\nfun lone(n: U64): U64 = n'"
  # a field its users do not know of, of another type, or secret
  echo "wrong field_missing 'check dev' 'main.clvr' $L 'data Acc' 'data Acc(val name: Bytes, val bal: U64, val memo: U64)'"
  echo "wrong field_type 'check dev' 'leaf.clvr' $L 'data Acc' 'data Acc(val name: Bytes, val bal: U32)'"
  echo "wrong field_leak 'check dev' 'secret' $L 'data Acc' 'data Acc(val name: Bytes, val bal: U64, val pin: Secret<U64> = 5u64)' $L 'fun closeAcc' 'fun closeAcc(a: Acc): U64 = a.pin'"
  echo "wrong field_made_secret 'check dev' 'secret' $L 'data Acc' 'data Acc(val name: Bytes, val bal: Secret<U64>)'"
  # an error below other lines: at the line it is at
  echo "wrong lines_type 'check dev' 'leaf.clvr' $L 'fun step' \$'// one\n\n// two\nfun step(x: U64): U64 = x +% 4u64' $L 'fun lone' 'fun lone(n: U64): U64 = true'"
  echo "wrong lines_leak 'check dev' 'secret' $L 'fun step' \$'\n\nfun step(x: U64): U64 = x +% 4u64' $L 'fun publicPart' 'fun publicPart(k: Secret<U64>, n: U64): U64 = k'"
  echo "wrong lines_template_error 'check dev' 'leaf.clvr' $L 'fun step' \$'\n\nfun step(x: U64): U64 = x +% 4u64' $L 'fun shown' 'fun shown(n: U64): String = \"<\${nowhere}>\"'"
  echo "wrong lines_syntax 'check dev' 'leaf.clvr' $L 'fun step' \$'\n\nfun step(x: U64): U64 = x +% 4u64' $L 'fun lone' 'fun lone(n: U64): U64 = )'"
  # a new cycle of calls, which needs a measure
  echo "wrong recursion 'check dev' 'recurs' $L 'fun lone' 'fun lone(n: U64): U64 = lone(n)'"
  echo "wrong recursion_mutual 'check dev' 'recurs' $L 'fun closeAcc' 'fun closeAcc(a: Acc): U64 = spend(a)'"
  echo "wrong cap_moved 'qcheck qc' 'capability' q/leaf.clvr 'fun pass' 'fun pass(d: DestructiveCap, n: U64): U64 = hold(d, n) +% hold(d, n)'"
  # what an `@native` alternative calls: a trap the reference has not, and the reference itself
  echo "wrong native_abort 'ncheck ndev' 'can trap and' $N 'fun incrLeaf' 'fun incrLeaf(x: U64): U64 = x + 1u64'"
  echo "wrong native_cycle 'ncheck ndev' 'on a native target' $N 'fun incrLeaf' 'fun incrLeaf(x: U64): U64 = incrHalve(x)'"
  echo "native_good"
  echo "caps"
}
jobs_=$(( $(getconf _NPROCESSORS_ONLN 2> /dev/null || echo 4) / 3 )); (( jobs_ > 1 )) || jobs_=2
n=0
while IFS= read -r c; do
  if [[ $# -gt 0 ]]; then
    want=no; for w in "$@"; do [[ " $c " == *" $w "* ]] && want=yes; done; [[ $want == yes ]] || continue; fi
  n=$((n + 1)); echo "$c" > "$T/case.$n"
done < <(cases)
for ((i = 1; i <= n; i++)); do
  while (( $(jobs -rp | wc -l) >= jobs_ )); do sleep 0.05; done
  ( eval "$(cat "$T/case.$i")" ) > "$T/log.$i" 2>&1 &
done
wait
for ((i = 1; i <= n; i++)); do cat "$T/log.$i"; done | tee "$T/all"
ok=$(grep -c '^ok ' "$T/all"); (( ok == n )) || { echo "incr_check: $((n - ok)) of $n cases FAILED"; exit 1; }
echo "incr_check: $n cases, each as a cold build"
