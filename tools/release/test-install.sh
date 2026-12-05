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
mkdir -p "$H" "$W" "$T/dist"
# install.sh, the archive and clever-install where the sandboxed checks can read them
cp "$here/tools/release/install.sh" "$T/dist/"
for f in "$archive" "$archive.sha256" "$(dirname "$archive")/clever-install-"*; do
  [ ! -f "$f" ] || cp "$f" "$T/dist/"
done

platform=$(basename "$archive" .tar.gz); platform=${platform#clever-}
inst=$(dirname "$archive")/clever-install-$platform
if [ -f "$inst" ]; then
  # a tampered archive (one byte flipped, the sidecar unchanged): status 2, nothing installed
  B=$T/bad; mkdir -p "$B/home"
  cp "$archive.sha256" "$B/a.tar.gz.sha256"
  python3 -c "import sys; b=bytearray(open(sys.argv[1],'rb').read()); b[len(b)//2]^=1; open(sys.argv[2],'wb').write(b)" "$archive" "$B/a.tar.gz"
  if env -i HOME="$B/home" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$B/a.tar.gz" CLEVER_INSTALLER="$inst" CLEVER_MODIFY_PATH=yes sh "$here/tools/release/install.sh" > "$B/out" 2>&1; then
    echo "FAIL: a tampered archive installed"; cat "$B/out"; exit 1; fi
  grep -q "FAIL Verify: sha256 mismatch" "$B/out" && grep -q "nothing was installed" "$B/out" \
    || { echo "FAIL: tampered archive:"; cat "$B/out"; exit 1; }
  [ -z "$(ls -A "$B/home/.clever/toolchains")" ] || { echo "FAIL: a tampered archive left files:"; ls -A "$B/home/.clever/toolchains"; exit 1; }
  echo "  ok    a tampered archive: sha256 mismatch, exit status 2, nothing left in ~/.clever/toolchains"
  # a clever-install that fails: install.sh unpacks with tar instead (and an earlier install's
  # ~/.local/bin/clever link is pointed at the shim)
  F=$T/fallback; mkdir -p "$F/home/.local/bin"
  ln -s "$F/home/.clever/toolchains/current/bin/clever" "$F/home/.local/bin/clever"
  printf '#!/bin/sh\nexit 1\n' > "$F/clever-install"
  { sha256sum "$F/clever-install" 2>/dev/null || shasum -a 256 "$F/clever-install"; } | cut -d' ' -f1 > "$F/clever-install.sha256"
  env -i HOME="$F/home" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" CLEVER_INSTALLER="$F/clever-install" CLEVER_MODIFY_PATH=yes sh "$here/tools/release/install.sh" > "$F/out" 2>&1 \
    && grep -q "unpacking with tar instead" "$F/out" && [ -x "$F/home/.clever/bin/clever" ] \
    || { echo "FAIL: fallback to tar:"; cat "$F/out"; exit 1; }
  echo "  ok    a failing clever-install: install.sh falls back to tar"
  [ "$(readlink "$F/home/.local/bin/clever")" = "$F/home/.clever/bin/clever" ] \
    || { echo "FAIL: ~/.local/bin/clever was not pointed at the shim"; ls -l "$F/home/.local/bin"; exit 1; }
  echo "  ok    an earlier ~/.local/bin/clever link now points at ~/.clever/bin/clever"
  # clever self uninstall: the toolchains, the bin directory, the profile lines and the old link go
  env -i HOME="$F/home" PATH=/usr/bin:/bin "$F/home/.clever/bin/clever" self uninstall -y > "$F/un" 2>&1 \
    && [ ! -e "$F/home/.clever/toolchains" ] && [ ! -e "$F/home/.clever/bin" ] && [ ! -e "$F/home/.clever/env" ] \
    && [ ! -e "$F/home/.local/bin/clever" ] && ! grep -q clever "$F/home/.profile" \
    || { echo "FAIL: clever self uninstall:"; cat "$F/un"; ls -A "$F/home" "$F/home/.clever"; exit 1; }
  echo "  ok    clever self uninstall removes the toolchains, ~/.clever/bin and the PATH lines"
  # the real install, through clever-install
  env -i HOME="$H" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" CLEVER_INSTALLER="$inst" CLEVER_MODIFY_PATH=yes sh "$here/tools/release/install.sh" | tee "$T/install.out"
  grep -q "ok   Unpack" "$T/install.out" || { echo "FAIL: clever-install did not unpack"; exit 1; }
  echo "  ok    installed through clever-install (sandboxed)"
else
  env -i HOME="$H" PATH=/usr/bin:/bin CLEVER_ARCHIVE="$archive" CLEVER_MODIFY_PATH=yes sh "$here/tools/release/install.sh"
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

# ---- the toolchain manager: the shim in ~/.clever/bin, with a stand-in toolchain 0.0.9 ------
cat > "$T/manager.sh" <<'EOF'
P=$(basename "$(readlink "$HOME/.clever/toolchains/current")"); V=${P%-*-*}; plat=${P#"$V"-}
fake() {
  f=$HOME/.clever/toolchains/0.0.9-$plat; mkdir -p "$f/bin"; echo 'lean = "v0"' > "$f/toolchain.toml"
  printf '#!/bin/sh\necho "fake 0.0.9 $$ $*"\n' > "$f/bin/clever"; chmod 755 "$f/bin/clever"
}
fake
clever toolchain list > o.txt 2>&1 && grep -qx "\* $V (default)" o.txt && grep -qx "  0.0.9" o.txt \
  && ok "toolchain list: 0.0.9, and $V the default" || bad "list: $(cat o.txt)"
mkdir -p pinned/sub missing; printf '0.0.9  # pinned\n' > pinned/clever-toolchain; echo 0.0.8 > missing/clever-toolchain
r=$(cd pinned/sub && clever a b 2>&1) || true
case "$r" in "fake 0.0.9 "*" a b") ok "a clever-toolchain file in a parent directory picks 0.0.9" ;; *) bad "pin: $r" ;; esac
r=$(cd pinned/sub && clever toolchain show 2>&1 | head -n 1) || true
[ "$r" = "0.0.9 ($PWD/pinned/clever-toolchain)" ] && ok "toolchain show: 0.0.9 (.../pinned/clever-toolchain)" || bad "show: $r"
r=$(clever +0.0.9 x 2>&1) || true
case "$r" in "fake 0.0.9 "*" x") ok "clever +0.0.9 runs 0.0.9 for one command" ;; *) bad "+V: $r" ;; esac
r=$(CLEVER_TOOLCHAIN_VERSION=0.0.9 clever y 2>&1) || true
case "$r" in "fake 0.0.9 "*" y") ok "CLEVER_TOOLCHAIN_VERSION picks 0.0.9" ;; *) bad "env: $r" ;; esac
clever +0.0.9 > o.txt 2>&1 & p=$!; wait $p || true
[ "$(cat o.txt)" = "fake 0.0.9 $p " ] && ok "the shim execs the toolchain: one process, the same pid" || bad "exec: $(cat o.txt), pid $p"
if r=$(cd missing && clever --version 2>&1); then bad "a pin to a missing version ran: $r"
else case "$r" in *"clever toolchain install 0.0.8"*) ok "a pin to a missing version fails and says: clever toolchain install 0.0.8" ;; *) bad "missing: $r" ;; esac; fi
if clever toolchain uninstall "$V" > o.txt 2>&1; then bad "the default was removed"
elif grep -q "is the default" o.txt; then ok "the default cannot be uninstalled"; else bad "uninstall the default: $(cat o.txt)"; fi
if clever toolchain uninstall ../0.0.9 > o.txt 2>&1; then bad "uninstall took a path"; else ok "uninstall takes only a version"; fi
clever toolchain default 0.0.9 > /dev/null 2>&1 || true
case "$(clever z 2>&1)" in "fake 0.0.9 "*" z") ok "toolchain default 0.0.9" ;; *) bad "default 0.0.9" ;; esac
# install through the shim while the stand-in is the default: the default stays
if clever toolchain uninstall "$V" > o.txt 2>&1 && [ ! -e "$HOME/.clever/toolchains/$P" ]; then :; else bad "uninstall $V: $(cat o.txt)"; fi
inst=; [ ! -f "$DIST/clever-install-$plat" ] || inst=$DIST/clever-install-$plat
if PATH=/usr/bin:/bin CLEVER_INSTALL_SCRIPT="$DIST/install.sh" CLEVER_ARCHIVE="$DIST/$ARCH" CLEVER_INSTALLER="$inst" \
     CLEVER_INSTALL_LEAN=no CLEVER_MODIFY_PATH=yes "$HOME/.clever/bin/clever" toolchain install "$V" > o.txt 2>&1 \
   && [ "$(clever toolchain default)" = 0.0.9 ] && clever +"$V" --version | grep -q "^clever $V "; then
  ok "toolchain install $V (through install.sh): installed, and the default stays 0.0.9"
else bad "toolchain install: $(cat o.txt)"; fi
[ "$(grep -cxF '. "$HOME/.clever/env"' "$HOME/.profile")" = 1 ] && ok "the PATH line is in ~/.profile once" || bad "profile: $(cat "$HOME/.profile")"
# clever pkg: runs ~/.clever/bin/clever-pkg (a stand-in here) with the same arguments, or says how to get it
if r=$(clever pkg search x 2>&1); then bad "clever pkg ran with no clever-pkg: $r"
else case "$r" in *"install-pkg.sh"*) ok "clever pkg with no clever-pkg: says how to install it" ;; *) bad "no clever-pkg: $r" ;; esac; fi
printf '#!/bin/sh\necho "pkg $*"\n' > "$HOME/.clever/bin/clever-pkg"; chmod 755 "$HOME/.clever/bin/clever-pkg"
[ "$(clever pkg search "a b" 2>&1)" = "pkg search a b" ] && ok "clever pkg ARGS runs clever-pkg ARGS" || bad "clever pkg: $(clever pkg search x 2>&1)"
[ "$(env -i HOME="$HOME" PATH=/usr/bin:/bin sh -c '. "$HOME/.clever/env"; echo "$PATH"')" = "$HOME/.clever/pkgs/bin:$HOME/.clever/bin:/usr/bin:/bin" ] \
  && ok "~/.clever/env puts ~/.clever/bin and ~/.clever/pkgs/bin on PATH" || bad "env: $(cat "$HOME/.clever/env")"
rm -f "$HOME/.clever/bin/clever-pkg"
clever toolchain default "$V" > /dev/null 2>&1 || true
clever toolchain uninstall 0.0.9 > /dev/null 2>&1 || true
[ "$(clever toolchain list 2>&1)" = "* $V (default)" ] && ok "back to $V the default; 0.0.9 removed" || bad "cleanup: $(clever toolchain list 2>&1)"
EOF

# ---- the checks --------------------------------------------------------------------------
cat > "$T/run.sh" <<EOF
set -eu
cd "$W"
fail=0
ok() { printf '  ok    %s\n' "\$1"; }
bad() { printf '  FAIL  %s\n' "\$1"; fail=1; }
v=\$(clever --version) && case "\$v" in "clever "[0-9]*) ok "clever --version: \$v";; *) bad "--version: \$v";; esac
[ "\$(command -v clever)" = "\$HOME/.clever/bin/clever" ] && [ "\$(readlink "\$HOME/.clever/bin/cleverc")" = clever ] && ok "clever and cleverc run from ~/.clever/bin" || bad "bin: \$(command -v clever)"
[ "\$(env -i HOME="\$HOME" PATH=/usr/bin:/bin sh -c '. "\$HOME/.profile"; command -v clever')" = "\$HOME/.clever/bin/clever" ] && ok "~/.profile puts ~/.clever/bin on PATH" || bad "profile: \$(cat "\$HOME/.profile")"
clever check clamp.clvr > o.txt 2>&1 && ok "check: \$(cat o.txt)" || bad "check: \$(cat o.txt)"
[ "\$(clever run clamp.clvr clamp 42 10 20 2>&1)" = 20 ] && ok "run: clamp 42 10 20 = 20" || bad "run"
clever prove clamp.clvr -o clamp.proofs.json > o.txt 2>&1 && grep -q proven o.txt && ok "prove (no Lean on PATH): \$(grep -c proven o.txt) proven" || bad "prove: \$(cat o.txt)"
clever c hello.clvr --exe -o hello > o.txt 2>&1 && [ "\$(./hello)" = "hello, world" ] && ok "native executable: hello, world" || bad "exe: \$(cat o.txt)"
clever c par.clvr --exe -o par > o.txt 2>&1 && [ "\$(./par)" = 140 ] && ok "par for executable (embedded clever_rt.c): 140" || bad "par: \$(cat o.txt) \$(./par 2>&1 || true)"
r=\$(clever run single/words.clvr count 2>&1) && [ "\$r" = 5 ] && ok "single file imports std, no manifest: \$r" || bad "std single file: \$r"
r=\$(clever run app/app.clvr big 2>&1) && [ "\$r" = 4 ] && ok "package with a stale std path gets the toolchain std: \$r" || bad "stale std dep: \$r"
r=\$(cleverc check app/app.clvr 2>&1) && ok "cleverc (self-hosted) on the same package: \$r" || bad "cleverc: \$r"
cleverc exe hello.clvr -o hello2 > o.txt 2>&1 && [ "\$(./hello2)" = "hello, world" ] && ok "cleverc exe: hello, world" || bad "cleverc exe: \$(cat o.txt)"
DIST="$T/dist"; ARCH="$(basename "$archive")"
. "$T/manager.sh"
exit \$fail
EOF
PATHS="$H/.clever/bin:/usr/bin:/bin"
if [ "$(uname -s)" = Darwin ] && command -v sandbox-exec >/dev/null 2>&1; then
  echo "sandbox: no reads under $deny"
  env -i HOME="$H" PATH="$PATHS" TMPDIR="$T/tmp" sh -c "mkdir -p '$T/tmp'; exec sandbox-exec -p '(version 1)(allow default)(deny file-read* (subpath \"$deny\"))' sh '$T/run.sh'"
else
  env -i HOME="$H" PATH="$PATHS" sh "$T/run.sh"
fi
echo "toolchain test passed ($T)"
