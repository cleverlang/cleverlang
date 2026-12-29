#!/usr/bin/env bash
# The tickets of `Clever/Pkg/Direct.lean`: a build with no edit is answered before the compiler
# starts, and any change to what it depends on is seen. Also `clever run --native`.
#   CLEVER=.lake/build/bin/clever tests/buildsys/direct.sh
#
# To tell whether a run was answered by its ticket, `hit` makes the tickets print a mark.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
T=$(mktemp -d "${TMPDIR:-/tmp}/direct.XXXXXX"); trap 'rm -rf "$T"' EXIT
T=$(cd "$T" && pwd -P)
export CLEVER_BUILD_CACHE=$T/cache
unset CLEVER_CACHE CLEVER_CC CLEVER_TV CLEVER_BUILD_TIMING CLEVER_BUILD_DUMP CLEVER_TRACE_EXEC
bad=0
ok() { echo "ok   $1"; }
no() { echo "FAIL $1${2:+: $2}"; bad=1; }
is() { if [[ $2 == "$3" ]]; then ok "$1"; else no "$1" "got \`$2\`, want \`$3\`"; fi; }
tickets() { ls "$T/cache/direct" 2> /dev/null | wc -l | tr -d ' '; }
# hit CMD..: is this command answered by its ticket? Every ticket is made to print MARK first
# (one line more than it says), and put back.
hit() {
  local f out
  cp -R "$T/cache/direct" "$T/keep" 2> /dev/null || { echo no; return; }
  for f in "$T"/cache/direct/*; do
    awk 'NR == 3 { print $1 + 1; print "MARK"; next } { print }' "$f" > "$T/new" && cat "$T/new" > "$f"
  done
  out=$("$@" 2>&1 < /dev/null)
  rm -rf "$T/cache/direct"; mv "$T/keep" "$T/cache/direct"
  if grep -q '^MARK$' <<< "$out"; then echo yes; else echo no; fi
}
settle() { sleep 0.05; }  # (a file younger than the process gets no ticket)

if "$C" c tests/io/hello.clvr --exe --llvm -o "$T/probe" > /dev/null 2>&1; then :; else
  echo "direct: no direct LLVM executables here (skipped)"; exit 0; fi

# ---- clever c F --exe
mkdir "$T/one"; P=$T/one/p.clvr
prog() { printf 'fun main(io: Io): U8 {\n  io.out.printU64(%su64)\n  %su8\n}\n' "$1" "${2:-0}" > "$P"; }
prog 1; settle
b=("$C" c "$P" --exe -o "$T/one/p")
"${b[@]}"; is "a first build" "$("$T/one/p")" 1
is "the same again is answered by the ticket" "$(hit "${b[@]}")" yes
prog 2; is "after an edit it is not" "$(hit "${b[@]}")" no
settle; "${b[@]}"; is "and the edit is built" "$("$T/one/p")" 2
is "then it is again" "$(hit "${b[@]}")" yes
# an edit of the same length with the old modification time
touch -r "$P" "$T/stamp"; prog 3; touch -r "$T/stamp" "$P"
"${b[@]}"; is "an edit that hides behind the old time stamp" "$("$T/one/p")" 3
# another file renamed over the source
settle; "${b[@]}"; printf 'fun main(io: Io) { io.out.printU64(4u64) }\n' > "$T/one/q"; mv "$T/one/q" "$P"
"${b[@]}"; is "a file renamed over the source" "$("$T/one/p")" 4
settle; "${b[@]}"; rm "$T/one/p"; "${b[@]}"; is "a removed output is made again" "$("$T/one/p")" 4
echo garbage > "$T/one/p"; "${b[@]}"; is "an overwritten one too" "$("$T/one/p")" 4
settle; "${b[@]}"; is "(answered)" "$(hit "${b[@]}")" yes
is "not for another option" "$(hit "${b[@]}" --dev)" no
is "not in another directory" "$(cd "$T" && hit "${b[@]}")" no
is "not under another CLEVER_ variable" "$(CLEVER_TV=strict hit "${b[@]}")" no
mkdir "$T/bin"; printf '#!/bin/sh\nexit 1\n' > "$T/bin/x"
is "not with another PATH" "$(PATH=$T/bin:$PATH hit "${b[@]}")" no
# a tool that appears earlier on the same PATH
old=$PATH; export PATH=$T/bin:$PATH; "${b[@]}"; is "(answered with this PATH)" "$(hit "${b[@]}")" yes
ln -s "$(command -v opt || echo /opt/homebrew/opt/llvm/bin/opt)" "$T/bin/opt"
is "not once an opt appears earlier on it" "$(hit "${b[@]}")" no
export PATH=$old
printf 'fun main(io: Io) { oops }\n' > "$P"; "${b[@]}" 2> /dev/null; is "an error is an error" $? 1
"${b[@]}" 2> /dev/null; is "and again" $? 1
# damaged tickets are no tickets
prog 5; settle; "${b[@]}"
for f in "$T"/cache/direct/*; do head -c $(($(wc -c < "$f") - 5)) "$f" > "$T/cut"; cat "$T/cut" > "$f"; done
is "a ticket cut short is not believed" "$(hit "${b[@]}")" no
"${b[@]}"; is "the build is right" "$("$T/one/p")" 5
n=$(tickets); "$C" c "$P" --exe --no-cache -o "$T/one/nc"; is "--no-cache writes none" "$(tickets)" "$n"

# ---- a package with src/ and a dependency
mkdir -p "$T/w/app/src/util" "$T/w/dep"
printf '[package]\nname = "app"\n\n[deps]\ndep = { path = "../dep" }\n' > "$T/w/app/clever.toml"
printf '[package]\nname = "dep"\n' > "$T/w/dep/clever.toml"
printf 'package dep\nfun two(): U64 = 2u64\n' > "$T/w/dep/lib.clvr"
printf 'package app\nimport dep.*\nfun main(io: Io) { io.out.printU64(two() *%% ten()) }\n' > "$T/w/app/src/main.clvr"
printf 'package app\nfun ten(): U64 = 10u64\n' > "$T/w/app/src/ten.clvr"
settle
k=("$C" build "$T/w/app" --no-lock --target exe); X=$T/w/app/build/app
out=$("${k[@]}" 2>&1); is "clever build" "$("$X" 2>&1)" 20
[[ $bad == 0 ]] || echo "$out" | head -5
is "again: the ticket" "$(hit "${k[@]}")" yes
grep -q "^built app (dev, up to date)" <<< "$("${k[@]}")" && ok "it says what the build says" || no "it says" "$("${k[@]}")"
printf 'package dep\nfun two(): U64 = 3u64\n' > "$T/w/dep/lib.clvr"
"${k[@]}" > /dev/null; is "an edit in the dependency" "$("$X")" 30
settle; "${k[@]}" > /dev/null; is "(answered)" "$(hit "${k[@]}")" yes
printf 'package app\nfun ten(): U64 = 11u64\n' > "$T/w/app/src/more.clvr"
"${k[@]}" > /dev/null 2>&1; is "a new source file (a second ten) is seen" $? 1
rm "$T/w/app/src/more.clvr"; settle; "${k[@]}" > /dev/null; is "(answered)" "$(hit "${k[@]}")" yes
mkdir "$T/w/app/src/util/deep"; is "a new directory in src/ is looked into" "$(hit "${k[@]}")" no
settle; "${k[@]}" > /dev/null; is "(answered)" "$(hit "${k[@]}")" yes
printf '\n[profile.dev]\nopt-level = "2"\n' >> "$T/w/app/clever.toml"; is "an edited manifest" "$(hit "${k[@]}")" no
settle; "${k[@]}" > /dev/null; is "(answered)" "$(hit "${k[@]}")" yes
echo "x" > "$T/w/app/clever.lock"; is "a lock that appears" "$(hit "${k[@]}")" no; rm "$T/w/app/clever.lock"
# a manifest further up that names a package which is not there is nobody's
printf '[package]\nname = "outer"\n\n[deps]\nnone = { path = "../nowhere" }\n' > "$T/w/clever.toml"
"${k[@]}" > /dev/null; is "an unrelated manifest above the package" $? 0; "${k[@]}" > /dev/null
settle; "${k[@]}" > /dev/null; is "(answered)" "$(hit "${k[@]}")" yes
e=("$C" c "$T/w/app/src/main.clvr" --exe -o "$T/w/x"); "${e[@]}"; settle; "${e[@]}"
is "clever c of a file of a package" "$(hit "${e[@]}")" yes
printf 'package app\nfun ten(): U64 = 12u64\n' > "$T/w/app/src/ten.clvr"; "${e[@]}"
is "an edit of a file it imports" "$("$T/w/x")" 36

# ---- clever run --native
prog 7 3; settle
out=$("$C" run --native "$P"); is "run --native: the status of the program" "$? $out" "3 7"
out=$("$C" run --native "$P"); is "and from the ticket" "$? $out" "3 7"
prog 8; out=$("$C" run --native "$P"); is "after an edit" "$? $out" "0 8"
cat > "$T/one/args.clvr" <<'E'
fun main(io: Io) {
  val (out, err, inp, fs, clock, rng, net, args) = io
  out.printU64(args.len())
  for (i in 0u64 until args.len()) { out.println(args.bytes(i)) }
}
E
settle; a=("$C" run --native "$T/one/args.clvr")
for i in cold ticket; do
  is "arguments, $i" "$("${a[@]}" -- "a b" --exe -- '' | tr '\n' '|')" "4|a b|--exe|--||"
  is "no arguments, $i" "$("${a[@]}" | tr '\n' '|')" "0|"
done
n=$(tickets); "${a[@]}" -- other > /dev/null; is "one ticket whatever the arguments" "$(tickets)" "$n"
S=examples/verified-silicon/sha256.clvr
for i in cold ticket; do
  is "standard input, $i" "$(printf abc | "$C" run --native $S)" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
done
rm -rf "$T/cache/out"; out=$("$C" run --native "$P"); is "the executable gone from the cache" "$? $out" "0 8"
"$C" run --native "$P" --bogus 2> /dev/null; is "an unknown option" $? 2
"$C" run --native "$T/none.clvr" 2> /dev/null; is "no such file" $? 2
is "clever run is still the interpreter" "$("$C" run "$P" main)" 8

# ---- clever wasm
if out=$("$C" wasm tests/cases/vec_compress.clvr -o "$T/v.wasm" 2>&1); then
  w=("$C" wasm "$T/one/m.clvr" -o "$T/m.wasm")
  printf 'export fun f(x: U64): U64 = x +%% 1u64\n' > "$T/one/m.clvr"; settle; "${w[@]}"; cp "$T/m.wasm" "$T/m1"
  is "clever wasm: the ticket" "$(hit "${w[@]}")" yes
  rm "$T/m.wasm"; "${w[@]}"; cmp -s "$T/m.wasm" "$T/m1" && ok "from the cache: the same module" || no "another module"
  "${w[@]}" --no-cache; cmp -s "$T/m.wasm" "$T/m1" && ok "without it too" || no "--no-cache: another module"
  printf 'export fun f(x: U64): U64 = x +%% 2u64\n' > "$T/one/m.clvr"; "${w[@]}"
  cmp -s "$T/m.wasm" "$T/m1" && no "a wasm edit is not built" || ok "a wasm edit is built"
else echo "skip clever wasm: ${out:0:80}"; fi

[[ $bad == 0 ]] && echo "direct: all passed"
exit $bad
