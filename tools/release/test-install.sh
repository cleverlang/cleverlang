#!/bin/sh
# Install a packed toolchain into a throwaway HOME and use it with nothing else around: a
# clean environment, a working directory outside every checkout, and (on macOS) a sandbox in
# which DENY_DIR (default: the directory holding this checkout) cannot be read, so the
# toolchain cannot fall back on a source tree.
#   tools/release/test-install.sh ARCHIVE [DENY_DIR]
set -eu
here=$(cd "$(dirname "$0")/../.." && pwd)
archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
deny=${2:-$(dirname "$here")}
T=$(mktemp -d "${TMPDIR:-/tmp}/clever-install-test.XXXXXX"); T=$(cd "$T" && pwd -P)
H=$T/home; W=$T/work
mkdir -p "$H" "$W"

env -i HOME="$H" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" sh "$here/tools/release/install.sh"

# ---- the programs ------------------------------------------------------------------------
cat > "$W/clamp.clvr" <<'EOF'
export fun clamp(x: U64, lo: U64, hi: U64): U64 {
  if (lo > hi) { lo }
  else if (x < lo) { lo }
  else if (x > hi) { hi }
  else { x }
}
law clamp_in_bounds(x: U64, lo: U64, hi: U64):
  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)
  proof by bv
EOF
cat > "$W/hello.clvr" <<'EOF'
fun main(io: Io) {
  io.out.println(b"hello, world")
}
EOF
mkdir -p "$W/single"
cat > "$W/single/words.clvr" <<'EOF'
import std.*

export fun count(): U64 = "  héllo  ".trim().charCount()
EOF
cat > "$W/par.clvr" <<'EOF'
fun main(io: Io) {
  var out = [0u64; 8]
  par for (i, o in out.chunksExact(1)) {
    o[0] = i * i
  }
  var t = 0u64
  for (i in 0u64 until 8u64) { t = t + out[i] }
  io.out.printU64(t)
}
EOF
# a package that lists a stale `std` path (the toolchain's std replaces it)
mkdir -p "$W/app"
cat > "$W/app/clever.toml" <<'EOF'
[package]
name = "app"

[deps]
std = { path = "../../nowhere/lib/std" }
EOF
cat > "$W/app/app.clvr" <<'EOF'
package app

import std.*

export fun big(): U64 = "abc".trim().charCount() + 1u64
EOF

# ---- the checks --------------------------------------------------------------------------
cat > "$T/run.sh" <<EOF
set -eu
cd "$W"
fail=0
ok() { printf '  ok    %s\n' "\$1"; }
bad() { printf '  FAIL  %s\n' "\$1"; fail=1; }
v=\$(clever --version) && case "\$v" in "clever "[0-9]*) ok "clever --version: \$v";; *) bad "--version: \$v";; esac
[ "\$(readlink "\$HOME/.local/bin/clever")" = "\$HOME/.clever/toolchains/current/bin/clever" ] && ok "clever is linked into ~/.local/bin" || bad "link"
clever check clamp.clvr > o.txt 2>&1 && ok "check: \$(cat o.txt)" || bad "check: \$(cat o.txt)"
[ "\$(clever run clamp.clvr clamp 42 10 20 2>&1)" = 20 ] && ok "run: clamp 42 10 20 = 20" || bad "run"
clever prove clamp.clvr -o clamp.proofs.json > o.txt 2>&1 && grep -q proven o.txt && ok "prove (no Lean on PATH): \$(grep -c proven o.txt) proven" || bad "prove: \$(cat o.txt)"
clever c hello.clvr --exe -o hello > o.txt 2>&1 && [ "\$(./hello)" = "hello, world" ] && ok "native executable: hello, world" || bad "exe: \$(cat o.txt)"
clever c par.clvr --exe -o par > o.txt 2>&1 && [ "\$(./par)" = 140 ] && ok "par for executable (embedded clever_rt.c): 140" || bad "par: \$(cat o.txt) \$(./par 2>&1 || true)"
r=\$(clever run single/words.clvr count 2>&1) && [ "\$r" = 5 ] && ok "single file imports std, no manifest: \$r" || bad "std single file: \$r"
r=\$(clever run app/app.clvr big 2>&1) && [ "\$r" = 4 ] && ok "package with a stale std path gets the toolchain std: \$r" || bad "stale std dep: \$r"
r=\$(cleverc check app/app.clvr 2>&1) && ok "cleverc (self-hosted) on the same package: \$r" || bad "cleverc: \$r"
cleverc exe hello.clvr -o hello2 > o.txt 2>&1 && [ "\$(./hello2)" = "hello, world" ] && ok "cleverc exe: hello, world" || bad "cleverc exe: \$(cat o.txt)"
exit \$fail
EOF
PATHS="$H/.local/bin:/usr/bin:/bin"
if [ "$(uname -s)" = Darwin ] && command -v sandbox-exec >/dev/null 2>&1; then
  echo "sandbox: no reads under $deny"
  env -i HOME="$H" PATH="$PATHS" TMPDIR="$T/tmp" sh -c "mkdir -p '$T/tmp'; exec sandbox-exec -p '(version 1)(allow default)(deny file-read* (subpath \"$deny\"))' sh '$T/run.sh'"
else
  env -i HOME="$H" PATH="$PATHS" sh "$T/run.sh"
fi
echo "toolchain test passed ($T)"
