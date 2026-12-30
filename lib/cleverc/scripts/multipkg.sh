#!/bin/sh
# Multi-package builds (clever.toml [deps], imports, visibility): tests/multipkg/app imports
# packages geo and util (which geo imports too); built by cleverc and by the Lean clever, the
# outputs must be equal. tests/multipkg/bad imports an internal name: both must reject it.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
CLEVER=${CLEVER:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
O=out/multipkg; rm -rf "$O"; mkdir -p "$O"
bin/cleverc exe tests/multipkg/app/main.clvr -o "$O/cleverc-app"
(cd tests/multipkg/app && "$CLEVER" c main.clvr --exe -o "$here/$O/lean-app" > /dev/null)
"$O/cleverc-app" > "$O/cleverc.out"; "$O/lean-app" > "$O/lean.out"
cmp "$O/cleverc.out" "$O/lean.out"
echo "app: cleverc output == Lean clever output ($(wc -l < "$O/lean.out" | tr -d ' ') lines)"
if bin/cleverc check tests/multipkg/bad/main.clvr 2> "$O/bad.err"; then echo "bad: ACCEPTED (wrong)"; exit 1; fi
echo "bad: rejected by cleverc: $(head -1 "$O/bad.err" | sed 's|.*/tests/|tests/|')"
if (cd tests/multipkg/bad && "$CLEVER" check main.clvr > /dev/null 2>&1); then echo "bad: Lean accepts?"; exit 1; else echo "bad: rejected by Lean clever too"; fi

# Unrelated modules can use the same law name. Duplicates within a module are errors.
mkdir -p "$O/laws/src/a" "$O/laws/src/b"
printf '[package]\nname = "laws"\n' > "$O/laws/clever.toml"
for mod in a b; do
  printf 'package laws\nlaw roundtrip(x: U64): x == x\n' > "$O/laws/src/$mod/check.clvr"
done
entry=$O/laws/src/a/check.clvr
bin/cleverc check "$entry"
"$CLEVER" check "$entry"
printf 'law roundtrip(x: U64): x == x\n' >> "$entry"
for compiler in bin/cleverc "$CLEVER"; do
  if "$compiler" check "$entry" > "$O/dup.log" 2>&1; then
    echo "duplicate law accepted by $compiler"; exit 1
  else
    [ "$?" = 1 ] && grep -q roundtrip "$O/dup.log" || { cat "$O/dup.log"; exit 1; }
  fi
done
echo "laws: both compilers accept distinct modules and reject a duplicate within one module"

# A private main in the selected file remains the entry point when there are dependencies.
cp -R tests/multipkg "$O/private"
sed 's/^fun main(/private fun main(/' tests/multipkg/app/main.clvr > "$O/private/app/main.clvr"
bin/cleverc exe "$O/private/app/main.clvr" -o "$O/private-app"
(cd "$O/private/app" && "$CLEVER" c main.clvr --exe -o "$here/$O/private-lean" > /dev/null)
"$O/private-app" > "$O/private.out"
"$O/private-lean" > "$O/private-lean.out"
cmp "$O/private.out" "$O/private-lean.out"
cmp "$O/private.out" "$O/lean.out"
echo "private main: cleverc and Lean select the entry file"

# A dependency can extend the importing package's dotted name.
mkdir -p "$O/demo" "$O/lib"
printf '[package]\nname = "demo"\n[deps]\n"demo.lib" = { path = "../lib" }\n' > "$O/demo/clever.toml"
printf '[package]\nname = "demo.lib"\n' > "$O/lib/clever.toml"
printf 'package demo.lib\nfun answer(): U64 = 42u64\n' > "$O/lib/lib.clvr"
printf 'package demo\nimport demo.lib.*\nfun main(io: Io) { io.out.printU64(answer()) }\n' > "$O/demo/main.clvr"
bin/cleverc exe "$O/demo/main.clvr" -o "$O/dotted-app"
"$CLEVER" c "$O/demo/main.clvr" --exe -o "$O/dotted-lean" > /dev/null
[ "$("$O/dotted-app")" = 42 ] && [ "$("$O/dotted-lean")" = 42 ] || exit 1
echo "dotted dependency: both compilers resolve demo.lib from demo"

# Expanded instance declarations reuse tokens from the instance and module.
# The module parameter must not hide the package constant in another function.
cat > "$O/lib/lib.clvr" <<'CLVR'
package demo.lib
const G: U64 = 42u64
instance A = Lib(1u64)
fun zero(): U64 = 0u64
fun answer(): U64 = G
module Lib(G: U64) {
  fun value(): U64 = G
}
CLVR
bin/cleverc exe "$O/demo/main.clvr" -o "$O/instance-app"
"$CLEVER" c "$O/demo/main.clvr" --exe -o "$O/instance-lean" > /dev/null
[ "$("$O/instance-app")" = 42 ] && [ "$("$O/instance-lean")" = 42 ] || exit 1
echo "module parameter scope: both compilers resolve the package constant"
