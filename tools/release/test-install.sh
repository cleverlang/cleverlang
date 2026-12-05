#!/bin/sh
# Install a packed toolchain into a throwaway HOME and use it with nothing else around: a
# clean environment, a working directory outside every checkout, and (on macOS) a sandbox in
# which DENY_DIR (default: the directory holding this checkout) cannot be read, so the
# toolchain cannot fall back on a source tree.
#   tools/release/test-install.sh ARCHIVE [DENY_DIR]
# With clever-install-PLATFORM (+ .sha256) beside ARCHIVE it installs through it, and also
# checks that a tampered archive installs nothing and that a failing clever-install falls
# back to tar.
set -eu
here=$(cd "$(dirname "$0")/../.." && pwd)
archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
deny=${2:-$(dirname "$here")}
T=$(mktemp -d "${TMPDIR:-/tmp}/clever-install-test.XXXXXX"); T=$(cd "$T" && pwd -P)
H=$T/home; W=$T/work
mkdir -p "$H" "$W"

platform=$(basename "$archive" .tar.gz); platform=${platform#clever-}
inst=$(dirname "$archive")/clever-install-$platform
if [ -f "$inst" ]; then
  # a tampered archive (one byte flipped, the sidecar unchanged): status 2, nothing installed
  B=$T/bad; mkdir -p "$B/home"
  cp "$archive.sha256" "$B/a.tar.gz.sha256"
  python3 -c "import sys; b=bytearray(open(sys.argv[1],'rb').read()); b[len(b)//2]^=1; open(sys.argv[2],'wb').write(b)" "$archive" "$B/a.tar.gz"
  if env -i HOME="$B/home" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$B/a.tar.gz" CLEVER_INSTALLER="$inst" sh "$here/tools/release/install.sh" > "$B/out" 2>&1; then
    echo "FAIL: a tampered archive installed"; cat "$B/out"; exit 1; fi
  grep -q "FAIL Verify: sha256 mismatch" "$B/out" && grep -q "nothing was installed" "$B/out" \
    || { echo "FAIL: tampered archive:"; cat "$B/out"; exit 1; }
  [ -z "$(ls -A "$B/home/.clever/toolchains")" ] || { echo "FAIL: a tampered archive left files:"; ls -A "$B/home/.clever/toolchains"; exit 1; }
  echo "  ok    a tampered archive: sha256 mismatch, exit status 2, nothing left in ~/.clever/toolchains"
  # a clever-install that fails: install.sh unpacks with tar instead
  F=$T/fallback; mkdir -p "$F/home"
  printf '#!/bin/sh\nexit 1\n' > "$F/clever-install"
  { sha256sum "$F/clever-install" 2>/dev/null || shasum -a 256 "$F/clever-install"; } | cut -d' ' -f1 > "$F/clever-install.sha256"
  env -i HOME="$F/home" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" CLEVER_INSTALLER="$F/clever-install" sh "$here/tools/release/install.sh" > "$F/out" 2>&1 \
    && grep -q "unpacking with tar instead" "$F/out" && [ -x "$F/home/.local/bin/clever" ] \
    || { echo "FAIL: fallback to tar:"; cat "$F/out"; exit 1; }
  echo "  ok    a failing clever-install: install.sh falls back to tar"
  # the real install, through clever-install
  env -i HOME="$H" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" CLEVER_INSTALLER="$inst" sh "$here/tools/release/install.sh" | tee "$T/install.out"
  grep -q "ok   Unpack" "$T/install.out" || { echo "FAIL: clever-install did not unpack"; exit 1; }
  echo "  ok    installed through clever-install (sandboxed)"
else
  env -i HOME="$H" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" sh "$here/tools/release/install.sh"
fi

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
