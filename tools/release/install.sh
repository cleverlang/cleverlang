#!/bin/sh
# Install the CleverLang toolchain: the platform archive, checked against its SHA-256 sidecar,
# into ~/.clever/toolchains/VERSION-PLATFORM, with `clever` and `cleverc` linked into a bin
# directory on PATH.
set -eu

die() { printf 'clever install: %s\n' "$*" >&2; exit 1; }

if [ "${1:-}" = "--help" ] && [ "$#" -eq 1 ]; then
    printf '%s\n' 'Usage: sh install.sh' \
        "CLEVER_BIN_DIR overrides where clever and cleverc are linked (default: \$HOME/.local/bin)." \
        "CLEVER_HOME overrides where toolchains live (default: \$HOME/.clever)." \
        'CLEVER_RELEASE_URL overrides the HTTPS release directory.' \
        'CLEVER_ARCHIVE installs a local archive (its .sha256 sidecar beside it) instead.'
    exit 0
fi
[ "$#" -eq 0 ] || die 'usage: sh install.sh [--help]'

case "$(uname -s):$(uname -m)" in
    Darwin:arm64) platform=darwin-arm64 ;;
    Linux:x86_64) platform=linux-x86_64 ;;
    *) die 'supported platforms are macOS ARM64 and Linux x86-64' ;;
esac
for tool in curl tar mktemp awk mkdir chmod mv rm ln; do
    command -v "$tool" >/dev/null 2>&1 || die "missing $tool"
done
if command -v sha256sum >/dev/null 2>&1; then
    digest() { sha256sum; }
elif command -v shasum >/dev/null 2>&1; then
    digest() { shasum -a 256; }
else
    die 'missing sha256sum or shasum'
fi

base=${CLEVER_RELEASE_URL:-https://cleverlang.org/releases}
case "$base" in https://?*) ;; *) die 'release URL must use HTTPS' ;; esac
home=${CLEVER_HOME:-"${HOME:?set HOME or CLEVER_HOME}/.clever"}
bin_dir=${CLEVER_BIN_DIR:-"${HOME:?set HOME or CLEVER_BIN_DIR}/.local/bin"}
case "$home" in /*) ;; *) die 'CLEVER_HOME must be an absolute path' ;; esac
case "$bin_dir" in /*) ;; *) die 'CLEVER_BIN_DIR must be an absolute path' ;; esac
umask 022
mkdir -p "$home/toolchains" "$bin_dir" || die 'could not create the install directories'
tmp=$(mktemp -d "$home/toolchains/.install.XXXXXXXX") || die 'could not create a staging directory'
trap 'rm -rf "$tmp"' 0
trap 'exit 1' HUP INT TERM

fetch() {
    curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
        --connect-timeout 15 --retry 2 --output "$2" "${base%/}/$1" && [ -s "$2" ]
}

archive=clever-${platform}.tar.gz
if [ -n "${CLEVER_ARCHIVE:-}" ]; then
    [ -f "$CLEVER_ARCHIVE" ] && [ -f "$CLEVER_ARCHIVE.sha256" ] || die "CLEVER_ARCHIVE needs the archive and its .sha256"
    cp "$CLEVER_ARCHIVE.sha256" "$tmp/checksum" && cp "$CLEVER_ARCHIVE" "$tmp/$archive" || die 'could not read the archive'
else
    printf 'Downloading %s\n' "${base%/}/$archive"
    fetch "$archive.sha256" "$tmp/checksum" || die 'could not download the checksum'
    fetch "$archive" "$tmp/$archive" || die 'could not download the release archive'
fi
expected=$(LC_ALL=C awk 'NR == 1 && length($1) == 64 && $1 ~ /^[0-9a-f]+$/ { hash = $1 }
    END { if (NR != 1 || !length(hash)) exit 1; print hash }' "$tmp/checksum") ||
    die 'invalid SHA-256 sidecar'
actual=$(digest < "$tmp/$archive") || die 'could not hash the archive'
[ "${actual%% *}" = "$expected" ] || die 'SHA-256 mismatch'

# Every member must be a plain file or directory under one top directory clever-VERSION-PLATFORM:
# no absolute paths, no `..`, no links or devices.
unset TAR_OPTIONS
names=$(tar -tzf "$tmp/$archive") || die 'could not list the archive'
types=$(tar -tvzf "$tmp/$archive" | cut -c1 | LC_ALL=C sort -u | tr -d '\n') || die 'could not list the archive'
case "$types" in -|d|-d|d-) ;; *) die 'the archive has members that are not plain files or directories' ;; esac
top=$(printf '%s\n' "$names" | head -n 1 | sed 's|/.*||')
case "$top" in clever-[0-9]*-"$platform") ;; *) die "unexpected top directory $top" ;; esac
printf '%s\n' "$names" | LC_ALL=C awk -v top="$top" '
    $0 ~ /^\// || $0 ~ /(^|\/)\.\.(\/|$)/ { bad = 1 }
    $0 != top && $0 != top "/" && index($0, top "/") != 1 { bad = 1 }
    END { exit bad }' || die 'the archive has a path outside its top directory'

mkdir "$tmp/x" && tar -xzf "$tmp/$archive" -C "$tmp/x" || die 'could not unpack the archive'
new=$tmp/x/$top
[ -x "$new/bin/clever" ] && [ -f "$new/toolchain.toml" ] || die 'the archive is not a clever toolchain'
version=$("$new/bin/clever" --version) || die 'clever --version failed'
case "$version" in 'clever '[0-9]*) ;; *) die 'unexpected clever --version output' ;; esac

dest=$home/toolchains/${top#clever-}
[ ! -e "$dest" ] || mv "$dest" "$tmp/old" || die "could not replace $dest"
mv "$new" "$dest" || die "could not install into $dest"
ln -sfn "$dest" "$home/toolchains/current"
for b in clever cleverc; do
    [ ! -d "$bin_dir/$b" ] || die "$bin_dir/$b is a directory"
    ln -sf "$home/toolchains/current/bin/$b" "$bin_dir/$b" || die "could not link $bin_dir/$b"
done

printf 'Installed %s to %s\n' "$version" "$dest"
case ":${PATH:-}:" in
    *":$bin_dir:"*) ;;
    *) printf 'Add %s to PATH to run clever by name.\n' "$bin_dir" ;;
esac
command -v clang >/dev/null 2>&1 || command -v cc >/dev/null 2>&1 ||
    printf 'Note: building executables needs a C compiler (clang); none is on PATH.\n'
command -v lean >/dev/null 2>&1 ||
    printf 'Note: `clever prove` runs Lean 4 for laws it has no cached proof of; install it with elan (https://lean-lang.org).\n'
