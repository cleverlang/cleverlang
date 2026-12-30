#!/bin/sh
# The package and workspace manager (src/pkg_lock.clvr, bin/cleverc lock|fetch|build|test-pkg)
# on the reference's fixtures (cleverlang tests/buildsys) and a few of its own:
#   1. workspace (3 packages, [[bin]], 2 [[test]]s): lock --accept, build, the node's output,
#      test-pkg, --package node --release, --package of no member;
#   2. capability budgets: `caps = []` with Fs fails build (also --no-lock) and lock;
#      `caps = ["Fs"]` builds;
#   3. conflicts: the same content at two paths is one package (21 22); two private versions
#      coexist, isolated as codec__<hash8> (11 12, both in the lock); a public-API clash names
#      both hashes, the requesters and the [override], which, appended, builds (3 7);
#   4. split units (build FILE -o) = one unit (exe) for --dev, --release (ThinLTO), --asan;
#   5. cache: a no-op rebuild is up to date (L1), an edit of one private function compiles
#      one unit (L3), --no-cache writes the same C;
#   6. clever.lock verification: an edited dependency fails the build naming both hashes;
#      lock --accept, then it builds;
#   7. the store: fetch copies a pinned dependency to <store>/sha256-<hex>; a dependency with
#      only a hash builds from the store; a wrong pin is an error;
#   8. sandbox = true in a [[bin]] and build --sandbox install the kernel sandbox;
#   9. --freestanding: one object, 0 undefined symbols; --jobs 1.
here=$(cd "$(dirname "$0")/.." && pwd)
CL=${CLEVERLANG:-/Users/betterclever/projects/cleverlang}
export CLEVERC_CORE=${CLEVERC_CORE:-$here/out/dev/cleverc-core}
C="$here/bin/cleverc"
T=${OUT:-$here/out/pkg}
rm -rf "$T"; mkdir -p "$T"; T=$(cd "$T" && pwd -P)
export CLEVERC_CACHE="$T/cache" CLEVER_CACHE="$T/clever"
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }
cp -r "$CL/tests/buildsys" "$T/bs"
B=$T/bs

echo "== 1. workspace"
"$C" lock --accept "$B/ws" > "$T/lock.log" 2>&1 || { bad "workspace lock"; cat "$T/lock.log"; }
"$C" build "$B/ws" > "$T/build.log" 2>&1 || { bad "workspace build"; cat "$T/build.log"; }
grep -q '^built node (dev, ' "$T/build.log" && [ -x "$B/ws/packages/node/build/node" ] && [ -f "$B/ws/packages/wire/build/wire.c" ] && [ -f "$B/ws/packages/crypto/build/crypto.c" ] \
  || { bad "workspace: members not built"; cat "$T/build.log"; }
want='15833508360044788621 7763959600974169666 12345'
out=$("$B/ws/packages/node/build/node" | tr '\n' ' ' | sed 's/ $//')
[ "$out" = "$want" ] && ok "workspace: node prints $out" || bad "workspace: node printed $out"
"$C" test-pkg "$B/ws" > "$T/test.log" 2>&1 || { bad "workspace tests"; cat "$T/test.log"; }
grep -q '^PASS unit' "$T/test.log" && grep -q '^PASS roundtrip' "$T/test.log" && grep -q '^tests: 2 passed, 0 failed' "$T/test.log" \
  && ok "test-pkg: $(tail -1 "$T/test.log")" || { bad "workspace: test report"; cat "$T/test.log"; }
"$C" build "$B/ws" --package node --release > "$T/rel.log" 2>&1 && grep -q '^built node (release, ' "$T/rel.log" || { bad "--package node --release"; cat "$T/rel.log"; }
[ "$("$B/ws/packages/node/build/node" | tr '\n' ' ' | sed 's/ $//')" = "$want" ] && ok "--package node --release (ThinLTO): same output" || bad "release output"
"$C" build "$B/ws" --package nope > "$T/nope.log" 2>&1 && bad "--package nope accepted" || { grep -q 'no member of the workspace' "$T/nope.log" && ok "--package of no member: $(cat "$T/nope.log")" || bad "--package nope message"; }

echo "== 2. capability budgets"
for args in "--dev" "--dev --no-lock"; do
  "$C" build "$B/caps/app" $args > "$T/caps.log" 2>&1 && bad "caps = [] with Fs built ($args)" ||
    { grep -q 'capability budget: dependency `jsonish`.*caps = \[\].*uses capability `Fs` (`jsonish::sneaky` takes it)' "$T/caps.log" || { bad "caps message ($args)"; cat "$T/caps.log"; }; }
done
"$C" lock "$B/caps/app" > "$T/caps.log" 2>&1 && bad "lock ignores budgets" || grep -q 'capability budget' "$T/caps.log" || bad "lock: budget message"
grep -q pure "$T/caps.log" && bad "caps: the pure dependency was blamed"
ok "caps: $(head -1 "$T/caps.log")"
sed -i.bak 's/jsonish = { path = "..\/jsonish", caps = \[\] }/jsonish = { path = "..\/jsonish", caps = ["Fs"] }/' "$B/caps/app/clever.toml"
"$C" build "$B/caps/app" --dev --no-lock > "$T/caps.log" 2>&1 && ok "caps = [\"Fs\"] builds" || { bad "caps = [\"Fs\"] does not build"; cat "$T/caps.log"; }

echo "== 3. dependency conflicts"
"$C" build "$B/conflict/dedupe/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "dedupe"; cat "$T/c.log"; }
[ "$("$B/conflict/dedupe/app/build/app" | tr '\n' ' ')" = "21 22 " ] && ok "identical content at two paths is one package (21 22)" || bad "dedupe output"
"$C" build "$B/conflict/private/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "private"; cat "$T/c.log"; }
[ "$("$B/conflict/private/app/build/app" | tr '\n' ' ')" = "11 12 " ] || bad "private output"
"$C" lock --accept "$B/conflict/private/app" > /dev/null 2>&1 || bad "private: lock"
grep -q 'codec__' "$B/conflict/private/app/clever.lock" && ok "two private versions coexist (codec -> 11, $(grep -o 'codec__[0-9a-f]*' "$B/conflict/private/app/clever.lock") -> 12), both locked" || bad "private: isolated version not in the lock"
"$C" build "$B/conflict/public/app" --dev --no-lock > "$T/c.log" 2>&1 && bad "public clash built"
h1=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape1' "$T/c.log" | head -1)
h2=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape2' "$T/c.log" | head -1)
[ -n "$h1" ] && [ -n "$h2" ] && grep -q 'required by `pa`' "$T/c.log" && grep -q 'required by `pb`' "$T/c.log" && grep -q "exposes \`shape\`'s type \`Point\`" "$T/c.log" && grep -q '^\[override\]$' "$T/c.log" \
  && ok "public clash: both hashes, both requesters, the exposed type, the [override]" || { bad "public: diagnostic"; cat "$T/c.log"; }
sed -n '/^\[override\]$/,$p' "$T/c.log" > "$T/override.toml"
printf '\n' >> "$B/conflict/public/app/clever.toml"; cat "$T/override.toml" >> "$B/conflict/public/app/clever.toml"
"$C" lock --accept "$B/conflict/public/app" > /dev/null 2>&1 || bad "public: lock after override"
"$C" build "$B/conflict/public/app" --dev > "$T/c.log" 2>&1 || { bad "public: build after override"; cat "$T/c.log"; }
[ "$("$B/conflict/public/app/build/app" | tr '\n' ' ')" = "3 7 " ] && ok "the [override] snippet appended: builds, prints 3 7" || bad "public: output after override"

echo "== 4. split units = one unit (--dev, --release, --asan)"
n=0
for f in tests/buildsys/equiv/equiv.clvr tests/io/hello.clvr tests/stack/exe.clvr tests/io/moves.clvr; do
  stem=$(basename "$f" .clvr)
  "$C" exe "$CL/$f" -o "$T/$stem.one" > "$T/s.log" 2>&1 || { bad "split: $f single unit: $(head -1 "$T/s.log")"; continue; }
  want=$("$T/$stem.one" < /dev/null 2>&1); wcode=$?
  for prof in "-O1 -g" "-O2 -flto=thin" "-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined"; do
    CFLAGS="$prof" "$C" build "$CL/$f" -o "$T/$stem.split" > "$T/s.log" 2>&1 || { bad "split: $f ($prof)"; cat "$T/s.log"; continue; }
    got=$("$T/$stem.split" < /dev/null 2>&1); gcode=$?
    [ "$got" = "$want" ] && [ $gcode = $wcode ] || bad "split: $f ($prof) differs (exit $gcode vs $wcode)"
    n=$((n + 1))
  done
done
ok "split units: $n builds (dev, release+ThinLTO, ASan+UBSan) agree with the single unit"

echo "== 5. cache (L1 whole target, L3 units by content)"
cp -r "$B/ws" "$T/inc"; node="$T/inc/packages/node"
CLEVERC_KEEP_C="$T/cold" "$C" build "$node" --no-lock --no-cache > /dev/null 2>&1 || bad "cold build"
CLEVERC_KEEP_C="$T/warm" "$C" build "$node" --no-lock > "$T/i.log" 2>&1 || bad "cached build"
diff -r "$T/cold" "$T/warm" > /dev/null && ok "--no-cache and cached builds write identical C units" || bad "cached C differs"
"$C" build "$node" --no-lock > "$T/i.log" 2>&1
grep -q 'up to date' "$T/i.log" && ok "no-op rebuild: $(cat "$T/i.log")" || bad "no-op: $(cat "$T/i.log")"
sed -i.bak 's/private fun salt(): U64 = 7u64/private fun salt(): U64 = 8u64/' "$node/node.clvr"
"$C" build "$node" --no-lock > "$T/i.log" 2>&1 || bad "build after edit"
line=$(grep '^built node' "$T/i.log")
case "$line" in *" 1 compiled)"*) ok "one private function edited: $line";; *) bad "edit: $line";; esac
[ "$("$node/build/node" | sed -n 2p)" = "7763959600974169677" ] && ok "the edit is in the binary (salted = ...677)" || bad "edit not in the binary"
t0=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
(cd / && "$CLEVERC_CORE" pkg plan "${node#/}" --store "${CLEVER_CACHE#/}/store" --no-lock > /dev/null)
t1=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
ok "the core's plan of a no-op build (content hashes of the graph): $(perl -e "printf '%d', ($t1 - $t0) * 1000") ms"

echo "== 6. clever.lock verification"
echo "fun extra(): U64 = 1u64" >> "$B/ws/packages/wire/wire.clvr"
"$C" build "$B/ws" --package node > "$T/l.log" 2>&1 && bad "an edited dependency built against the lock" || {
  grep -q 'package `wire` has content hash sha256:[0-9a-f]*; clever.lock records sha256:' "$T/l.log" && ok "edited dependency: $(grep 'package `wire`' "$T/l.log" | cut -c1-110)..." || { bad "lock message"; cat "$T/l.log"; }; }
"$C" lock "$B/ws" > "$T/l.log" 2>&1 && bad "lock (check) passed on a changed dependency"
"$C" lock --accept "$B/ws" > /dev/null 2>&1 && "$C" build "$B/ws" --package node > /dev/null 2>&1 && ok "lock --accept, then it builds" || bad "after lock --accept"

echo "== 7. the store"
mkdir -p "$T/st/lib7" "$T/st/app7"
printf '[package]\nname = "lib7"\n' > "$T/st/lib7/clever.toml"
printf 'package lib7\n\nfun seven(): U64 = 7u64\n' > "$T/st/lib7/lib.clvr"
h=$(cd / && "$CLEVERC_CORE" pkg hash "${T#/}/st/lib7")
printf '[package]\nname = "app7"\n[deps]\nlib7 = { path = "../lib7", hash = "%s" }\n' "$h" > "$T/st/app7/clever.toml"
printf 'package app7\n\nimport lib7.seven\n\nfun main(io: Io) {\n  io.out.printU64(seven())\n}\n' > "$T/st/app7/main.clvr"
"$C" fetch "$T/st/app7" > "$T/f.log" 2>&1 && [ -f "$CLEVER_CACHE/store/sha256-${h#sha256:}/lib.clvr" ] && ok "fetch: $(head -1 "$T/f.log" | cut -c1-90)..." || { bad "fetch"; cat "$T/f.log"; }
printf '[package]\nname = "app7"\n[deps]\nlib7 = { hash = "%s" }\n' "$h" > "$T/st/app7/clever.toml"
"$C" build "$T/st/app7" --no-lock > "$T/f.log" 2>&1 && [ "$("$T/st/app7/build/app7")" = 7 ] && ok "a dependency with only a hash builds from the store" || { bad "store build"; cat "$T/f.log"; }
printf '[package]\nname = "app7"\n[deps]\nlib7 = { path = "../lib7", hash = "sha256:%064d" }\n' 0 > "$T/st/app7/clever.toml"
"$C" build "$T/st/app7" --no-lock > "$T/f.log" 2>&1 && bad "a wrong pin built" || { grep -q 'but the manifest pins sha256:0000' "$T/f.log" && ok "a wrong pin: $(cut -c1-60 "$T/f.log")...pins sha256:0000..." || { bad "pin message"; cat "$T/f.log"; }; }

echo "== 8. sandbox = true / build --sandbox"
mkdir -p "$T/sbx"
printf 'package sbx\n\n' > "$T/sbx/main.clvr"; sed -n '/^fun main/,$p' "$CL/tests/sandbox/net.clvr" >> "$T/sbx/main.clvr"
printf '[package]\nname = "sbx"\n\n[[bin]]\nname = "flag"\nentry = "main.clvr"\n' > "$T/sbx/clever.toml"
"$C" build "$T/sbx" --sandbox --no-lock > /dev/null 2>&1 || bad "build --sandbox"
printf '[package]\nname = "sbx"\n\n[[bin]]\nname = "toml"\nentry = "main.clvr"\nsandbox = true\n\n[[bin]]\nname = "plain"\nentry = "main.clvr"\n' > "$T/sbx/clever.toml"
"$C" build "$T/sbx" --no-lock > /dev/null 2>&1 || bad "build sandbox = true"
for b in flag toml plain; do
  nm "$T/sbx/build/$b" | grep -q _sandbox_init && s=yes || s=no
  o=$("$T/sbx/build/$b")
  w=yes; [ $b = plain ] && w=no
  [ $s = $w ] && case "$o" in *"echoed: ping over loopback"*) true;; *) false;; esac || bad "sandbox $b: $s ($o)"
done
ok "build --sandbox and sandbox = true install the sandbox (sandbox_init linked), a plain [[bin]] does not"

echo "== 9. --freestanding, --jobs"
mkdir -p "$T/fs"
printf '[package]\nname = "fsdemo"\n[[bin]]\nname = "fsdemo"\nentry = "fs.clvr"\n' > "$T/fs/clever.toml"
printf 'package fsdemo\n\nexport fun mix3(a: U64, b: U64, c: U64): U64 = (a ^ b) +%% (c *%% 3u64)\n' > "$T/fs/fs.clvr"
"$C" build "$T/fs" --freestanding --no-lock > "$T/f.log" 2>&1 && [ -f "$T/fs/build/fsdemo.o" ] && [ -z "$(nm -u "$T/fs/build/fsdemo.o")" ] \
  && ok "freestanding: one object, 0 undefined symbols" || { bad "freestanding"; cat "$T/f.log"; }
"$C" build "$B/ws" --package node --jobs 1 --no-cache > "$T/j.log" 2>&1 && [ "$("$B/ws/packages/node/build/node" | head -1)" = 15833508360044788621 ] && ok "--jobs 1 --no-cache: $(grep built "$T/j.log")" || bad "--jobs 1"
[ $fail = 0 ] && echo "pkg_check: all checks passed"
exit $fail
