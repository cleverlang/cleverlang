#!/bin/sh
# Build the Linux target packs for `--platform linux-x86_64|linux-arm64`: musl (the C library,
# static) and compiler-rt's builtins, compiled by Lean's clang, from pinned sources.
#   tools/cross/build-linux-targets.sh OUT [PLATFORM...]
# writes OUT/<platform>/{include,lib,licenses,target.toml} and OUT/clang/ (clang's own headers,
# for every target). Runs on macOS or Linux, on either
# CPU: the packs do not depend on the machine that builds them (tools/cross/test-linux.sh
# compares their hashes across machines).
#
# Inputs, all pinned:
#   clang        Lean's (LEAN_PREFIX, default `lean --print-prefix`), whose LLVM commit must be
#                LLVM_COMMIT: the builtins are that commit's, and clang uses the packs
#   musl         MUSL_VERSION from musl.libc.org, checked against MUSL_SHA256 (the same as
#                Buildroot's, which checks the release's PGP signature)
#   compiler-rt  lib/builtins of llvm-project at LLVM_COMMIT (a sparse git checkout); the
#                source list is the one compiler-rt's CMakeLists.txt gives a Linux build
#   clang's headers  lib/clang/22/include of lean-llvm LEAN_LLVM (the LLVM build Lean's clang
#                is from; Lean ships 32 of them, which must be identical): the intrinsics
#                headers, such as arm_neon.h (generated, not in llvm-project's sources)
# Archives are GNU format whatever the host (llvm-ar picks BSD on macOS for an empty one).
# Needs curl, git, python3, zstd.
set -eu

MUSL_VERSION=1.2.6
MUSL_SHA256=d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a
LLVM_TAG=llvmorg-22.1.4
LLVM_COMMIT=35990504507d79e0b9deb809c8ee5e1b34ceef20
LEAN_LLVM=22.1.4
LEAN_LLVM_ASSET=lean-llvm-aarch64-apple-darwin.tar.zst
LEAN_LLVM_SHA256=a251392355a86f7a4f49652856c525cd419c010409ac7a3ff25844f3b2663c9b

die() { printf 'build-linux-targets: %s\n' "$*" >&2; exit 1; }
[ "$#" -ge 1 ] || die 'usage: tools/cross/build-linux-targets.sh OUT [linux-x86_64] [linux-arm64]'
out=$1; shift
platforms=${*:-linux-x86_64 linux-arm64}
here=$(cd "$(dirname "$0")" && pwd)

prefix=${LEAN_PREFIX:-$(lean --print-prefix 2>/dev/null)} || die 'no Lean: set LEAN_PREFIX'
cc=$prefix/bin/clang
ar=$prefix/bin/llvm-ar
[ -x "$cc" ] && [ -x "$ar" ] || die "no clang and llvm-ar in $prefix/bin"
"$cc" --version | grep -q "$LLVM_COMMIT" || die "$cc is not LLVM $LLVM_COMMIT ($LLVM_TAG): $("$cc" --version | head -n 1)"
if command -v sha256sum >/dev/null 2>&1; then sha() { sha256sum "$1" | cut -d' ' -f1; }
else sha() { shasum -a 256 "$1" | cut -d' ' -f1; }; fi
jobs=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)

work=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/clever-cross.XXXXXX")}
mkdir -p "$work" "$out"
out=$(cd "$out" && pwd)

# ---- sources -----------------------------------------------------------------------------
musl_tgz=$work/musl-$MUSL_VERSION.tar.gz
if [ ! -f "$musl_tgz" ]; then
  curl -q --fail --silent --show-error --location --proto '=https' -o "$musl_tgz" \
    "https://musl.libc.org/releases/musl-$MUSL_VERSION.tar.gz"
fi
[ "$(sha "$musl_tgz")" = "$MUSL_SHA256" ] || die "musl-$MUSL_VERSION.tar.gz: SHA-256 mismatch"
ll_zst=$work/$LEAN_LLVM_ASSET
if [ ! -f "$ll_zst" ]; then
  curl -q --fail --silent --show-error --location --proto '=https' -o "$ll_zst" \
    "https://github.com/leanprover/lean-llvm/releases/download/$LEAN_LLVM/$LEAN_LLVM_ASSET"
fi
[ "$(sha "$ll_zst")" = "$LEAN_LLVM_SHA256" ] || die "$LEAN_LLVM_ASSET: SHA-256 mismatch"
command -v zstd > /dev/null || die 'no zstd (to unpack lean-llvm)'
llvm=$work/llvm-project
if [ ! -d "$llvm/compiler-rt/lib/builtins" ] || [ ! -f "$llvm/clang/LICENSE.TXT" ]; then
  [ -d "$llvm/.git" ] || git clone -q --depth 1 --filter=blob:none --sparse --branch "$LLVM_TAG" \
    https://github.com/llvm/llvm-project "$llvm" 2>/dev/null
  git -C "$llvm" sparse-checkout set compiler-rt/lib/builtins clang/lib/Headers
fi
[ "$(git -C "$llvm" rev-parse HEAD)" = "$LLVM_COMMIT" ] || die "$LLVM_TAG is not $LLVM_COMMIT"
rt=$llvm/compiler-rt/lib/builtins

# ---- clang's headers (OUT/clang), for every target -------------------------------------
[ ! -e "$out/clang" ] || die "$out/clang exists"
llx=$work/lean-llvm-x
mkdir -p "$llx" "$out/clang/licenses"
zstd -dc "$ll_zst" | tar -x -C "$llx" lean-llvm/lib/clang/22/include || die "no lib/clang/22/include in $LEAN_LLVM_ASSET"
cp -R "$llx/lean-llvm/lib/clang/22/include" "$out/clang/include"
# the same build as Lean's clang: the headers Lean ships are these, byte for byte
for f in $(cd "$prefix/include/clang" && find . -type f); do
  cmp -s "$prefix/include/clang/$f" "$out/clang/include/$f" || die "lean-llvm $LEAN_LLVM's $f is not Lean's: not the LLVM of $cc"
done
cp "$llvm/clang/LICENSE.TXT" "$out/clang/licenses/llvm.txt"
clang_headers=$out/clang/include

for platform in $platforms; do
  case "$platform" in
    linux-x86_64) arch=x86_64; extra= ;;
    linux-arm64) arch=aarch64; extra=-mno-outline-atomics ;;
    *) die "unknown platform $platform (linux-x86_64, linux-arm64)" ;;
  esac
  triple=$arch-linux-musl
  dst=$out/$platform
  [ ! -e "$dst" ] || die "$dst exists"
  mkdir -p "$dst/licenses"
  echo "== $platform: musl $MUSL_VERSION"
  b=$work/musl-$arch
  [ ! -e "$b" ] || die "$b exists (WORK is reused: give a fresh one)"
  mkdir -p "$b"
  tar -xzf "$musl_tgz" -C "$b" --strip-components 1
  # position-independent (static-pie executables), no paths of this machine in the objects
  (cd "$b" && ./configure --target="$triple" --prefix=/ --disable-shared --disable-wrapper \
      CC="$cc --target=$triple $extra" CFLAGS="-fPIE -ffile-prefix-map=$b=musl" \
      AR="$ar --format=gnu" RANLIB="$ar --format=gnu s" > configure.log 2>&1 &&
    make -j"$jobs" > make.log 2>&1 && make install DESTDIR="$dst" > install.log 2>&1) ||
    die "musl for $platform failed: see $b/*.log"
  cp "$b/COPYRIGHT" "$dst/licenses/musl.txt"

  echo "== $platform: compiler-rt builtins ($LLVM_TAG)"
  python3 "$here/builtins_sources.py" "$rt/CMakeLists.txt" "$arch" > "$work/builtins-$arch.txt" ||
    die 'could not read the builtins source list'
  ob=$work/rt-$arch
  mkdir -p "$ob"
  n=0
  while read -r src; do
    obj=$ob/$(printf '%s' "$src" | tr '/' '_').o
    "$cc" --target="$triple" $extra -std=c11 -O2 -fPIE -fno-builtin -fvisibility=hidden \
      -fomit-frame-pointer -DVISIBILITY_HIDDEN -DCOMPILER_RT_HAS_FLOAT16 \
      -ffile-prefix-map="$rt"=compiler-rt -nostdinc \
      -isystem "$clang_headers" -isystem "$dst/include" -I"$rt" -c "$rt/$src" -o "$obj" 2> "$obj.log" ||
      die "builtins: $src does not compile for $platform: $(head -n 3 "$obj.log")"
    n=$((n + 1))
  done < "$work/builtins-$arch.txt"
  (cd "$ob" && "$ar" --format=gnu rcsD "$dst/lib/libclang_rt.builtins.a" $(LC_ALL=C ls *.o))
  cp "$llvm/compiler-rt/LICENSE.TXT" "$dst/licenses/compiler-rt.txt"
  echo "   $n builtins"

  {
    printf '# a --platform target pack (tools/cross/build-linux-targets.sh)\n'
    printf 'platform = "%s"\ntriple = "%s"\n' "$platform" "$triple"
    printf 'musl = "%s"\nllvm = "%s"\n' "$MUSL_VERSION" "$LLVM_COMMIT"
    [ -z "$extra" ] || printf 'cflags = ["%s"]\n' "$extra"
  } > "$dst/target.toml"
done
# the bytes must be the pinned ones (tools/cross/linux-targets.sha256; UPDATE_PINS=1 rewrites
# the lines of these platforms after a deliberate change of inputs)
pins=$here/linux-targets.sha256
got=$work/hashes.txt
(cd "$out" && for platform in clang $platforms; do find "$platform" -type f; done | LC_ALL=C sort |
  while read -r f; do printf '%s  %s\n' "$(sha "$f")" "$f"; done) > "$got"
want=$work/want.txt
for platform in clang $platforms; do grep "  $platform/" "$pins" || true; done | LC_ALL=C sort -k2 > "$want"
if [ "${UPDATE_PINS:-0}" = 1 ]; then
  { grep '^#' "$pins"; grep -v '^#' "$pins" | grep -v -F "$(for p in clang $platforms; do printf '  %s/\n' "$p"; done)" ;
    cat "$got"; } > "$work/pins.new" && mv "$work/pins.new" "$pins"
  echo "pinned $(wc -l < "$got" | tr -d ' ') hashes in $pins"
elif LC_ALL=C sort -k2 "$got" > "$work/got.sorted" && ! cmp -s "$want" "$work/got.sorted"; then
  diff "$want" "$work/got.sorted" | head -n 20 >&2
  die "the target packs differ from tools/cross/linux-targets.sha256 (UPDATE_PINS=1 after a deliberate change)"
else
  echo "all $(wc -l < "$got" | tr -d ' ') files match tools/cross/linux-targets.sha256"
fi
echo "target packs in $out"
