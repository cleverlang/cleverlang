#!/bin/sh
# Install the CleverLang toolchain: the platform archive, checked against its SHA-256 sidecar,
# into ~/.clever/toolchains/VERSION-PLATFORM, with `clever` and `cleverc` linked into a bin
# directory on PATH.
#
# Where the platform has one, the archive is streamed into clever-install, a small program
# written in CleverLang (the `install` package, clever-install). It shows the download, the hash check, gunzip, the
# member check and the unpacking as they happen. It runs in the kernel sandbox: it can read
# and write files only under ~/.clever, has no network (curl, below, downloads) and cannot
# start a process. This script does the rest in plain sight: the move into place, chmod,
# `clever --version` and the links. Without the program, or with CLEVER_INSTALL_PLAIN=1, the
# archive is checked and unpacked with tar, as before.
set -eu

die() { printf 'clever install: %s\n' "$*" >&2; exit 1; }

if [ "${1:-}" = "--help" ] && [ "$#" -eq 1 ]; then
    printf '%s\n' 'Usage: sh install.sh' \
        "CLEVER_BIN_DIR overrides where clever and cleverc are linked (default: \$HOME/.local/bin)." \
        "CLEVER_HOME overrides where toolchains live (default: \$HOME/.clever)." \
        'CLEVER_RELEASE_URL overrides the HTTPS release directory.' \
        'CLEVER_ARCHIVE installs a local archive (its .sha256 sidecar beside it) instead.' \
        'CLEVER_INSTALLER uses a local clever-install (its .sha256 sidecar beside it).' \
        'CLEVER_INSTALL_PLAIN=1 unpacks with tar instead of clever-install.' \
        'CLEVER_INSTALL_LEAN=yes|no installs Lean for clever prove with elan, or not, without asking.'
    exit 0
fi
[ "$#" -eq 0 ] || die 'usage: sh install.sh [--help]'

case "$(uname -s):$(uname -m)" in
    Darwin:arm64) platform=darwin-arm64 ;;
    Linux:x86_64) platform=linux-x86_64 ;;
    Linux:aarch64|Linux:arm64) platform=linux-arm64 ;;
    *) die 'supported platforms are macOS ARM64, Linux x86-64 and Linux ARM64' ;;
esac
for tool in curl tar mktemp awk mkdir chmod mv rm ln cat; do
    command -v "$tool" >/dev/null 2>&1 || die "missing $tool"
done
if command -v sha256sum >/dev/null 2>&1; then
    digest() { sha256sum; }
elif command -v shasum >/dev/null 2>&1; then
    digest() { shasum -a 256; }
else
    die 'missing sha256sum or shasum'
fi

base=${CLEVER_RELEASE_URL:-https://pkg.cleverlang.org/releases}
case "$base" in https://?*) ;; *) die 'release URL must use HTTPS' ;; esac
home=${CLEVER_HOME:-"${HOME:?set HOME or CLEVER_HOME}/.clever"}
bin_dir=${CLEVER_BIN_DIR:-"${HOME:?set HOME or CLEVER_BIN_DIR}/.local/bin"}
case "$home" in /*) ;; *) die 'CLEVER_HOME must be an absolute path' ;; esac
case "$bin_dir" in /*) ;; *) die 'CLEVER_BIN_DIR must be an absolute path' ;; esac
umask 022
mkdir -p "$home/toolchains" "$bin_dir" || die 'could not create the install directories'
# the real path: macOS's sandbox matches paths after symlinks are resolved (/tmp is /private/tmp,
# a home can be a link), so clever-install is given ~/.clever as the kernel will see it
home=$(cd "$home" && pwd -P) || die "could not resolve $home"
tmp=$(mktemp -d "$home/toolchains/.install.XXXXXXXX") || die 'could not create a staging directory'
stage=.staging-$$
tty=0
[ -t 1 ] && tty=1
cleanup() {
    rm -rf "$tmp" "$home/toolchains/$stage"
    if [ "$tty" = 1 ]; then printf '\033[?25h'; fi
}
trap cleanup 0
trap 'exit 1' HUP INT TERM

fetch() {
    curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
        --connect-timeout 15 --retry 2 --output "$2" "${base%/}/$1" && [ -s "$2" ]
}
# the archive to standard output (curl, or the local CLEVER_ARCHIVE); the status of the
# download into $tmp/stream.status, since a pipeline reports only its last command's
stream() {
    if [ -n "${CLEVER_ARCHIVE:-}" ]; then cat "$CLEVER_ARCHIVE"
    else curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
        --connect-timeout 15 "${base%/}/$1"
    fi
    echo $? > "$tmp/stream.status"
}
# the SHA-256 of a sidecar: its first line's first field
sidecar_hash() {
    LC_ALL=C awk 'NR == 1 && length($1) == 64 && $1 ~ /^[0-9a-f]+$/ { hash = $1 }
        END { if (!length(hash)) exit 1; print hash }' "$1"
}
ok() {
    if [ "$tty" = 1 ]; then printf '  \033[38;2;16;185;129m\342\234\223\033[0m %s\n' "$*"
    else printf '  ok   %s\n' "$*"; fi
}

archive=clever-${platform}.tar.gz
if [ -n "${CLEVER_ARCHIVE:-}" ]; then
    [ -r "$CLEVER_ARCHIVE" ] && [ -f "$CLEVER_ARCHIVE.sha256" ] || die "CLEVER_ARCHIVE needs the archive and its .sha256"
    cp "$CLEVER_ARCHIVE.sha256" "$tmp/checksum" || die 'could not read the checksum'
else
    if ! fetch "$archive.sha256" "$tmp/checksum" 2>/dev/null; then
        # a 404: no release for this platform yet (asked again, since curl --retry can exit 0 on one)
        code=$(curl -q --silent --location --proto '=https' --proto-redir '=https' --connect-timeout 15 \
            --output /dev/null --write-out '%{http_code}' "${base%/}/$archive.sha256" 2>/dev/null) || code=
        [ "$code" != 404 ] || die "there is no prebuilt clever for $platform yet; build it from source: https://cleverlang.org/book/01-quickstart.html#building-from-source"
        die "could not download ${base%/}/$archive.sha256${code:+ (HTTP $code)}"
    fi
fi
expected=$(sidecar_hash "$tmp/checksum") || die 'invalid SHA-256 sidecar'
# a sidecar of `HASH SIZE TOP` (tools/release/pack.sh) lets clever-install show progress
size=$(LC_ALL=C awk 'NR == 1 && $2 ~ /^[0-9]+$/ { print $2 }' "$tmp/checksum")
top=$(LC_ALL=C awk -v p="$platform" 'NR == 1 && $3 ~ ("^clever-[0-9][0-9A-Za-z.+-]*-" p "$") { print $3 }' "$tmp/checksum")

# ---- clever-install: the sandboxed, interactive path ----------------------------------------
new=
if [ "${CLEVER_INSTALL_PLAIN:-0}" != 1 ] && [ -n "$size" ] && [ -n "$top" ]; then
    inst=$tmp/clever-install
    have=0
    if [ -n "${CLEVER_INSTALLER:-}" ]; then
        [ -f "$CLEVER_INSTALLER" ] && [ -f "$CLEVER_INSTALLER.sha256" ] &&
            cp "$CLEVER_INSTALLER" "$inst" && cp "$CLEVER_INSTALLER.sha256" "$tmp/inst.sha256" && have=1
    elif fetch "clever-install-$platform.sha256" "$tmp/inst.sha256" 2>/dev/null &&
         fetch "clever-install-$platform" "$inst" 2>/dev/null; then
        have=1
    fi
    if [ "$have" = 1 ]; then
        want=$(sidecar_hash "$tmp/inst.sha256") || die 'invalid SHA-256 sidecar of clever-install'
        got=$(digest < "$inst") || die 'could not hash clever-install'
        [ "${got%% *}" = "$want" ] || die 'SHA-256 mismatch of clever-install'
        chmod 755 "$inst"
        ui=plain
        width=80
        if [ "$tty" = 1 ]; then
            ui=
            w=$( (stty size < /dev/tty) 2>/dev/null | awk '{ print $2 }') || w=
            case "$w" in [0-9]*) width=$w ;; esac
            printf '\033[?25l'
        fi
        set +e
        # the versioned name the sidecar gives: it cannot be a newer release than the sidecar
        stream "$top.tar.gz" | CLEVER_ROOT="$home" "$inst" size="$size" sha256="$expected" top="$top" \
            into="$stage" width="$width" $ui
        status=$?
        dl=$(cat "$tmp/stream.status" 2>/dev/null || echo 1)
        set -e
        if [ "$tty" = 1 ]; then printf '\033[?25h'; fi
        case "$status" in
            0) new=$home/toolchains/$stage/$top ;;
            2) [ "$dl" = 0 ] || die "the download failed (curl status $dl); nothing was installed"
               die 'the archive is not the one the release names; nothing was installed' ;;
            *) printf 'clever install: clever-install stopped (status %s); unpacking with tar instead\n' "$status"
               rm -rf "$home/toolchains/$stage" ;;
        esac
    fi
fi

# ---- tar: the plain path ----------------------------------------------------------------------
if [ -z "$new" ]; then
    if [ -n "${CLEVER_ARCHIVE:-}" ]; then
        cp "$CLEVER_ARCHIVE" "$tmp/$archive" || die 'could not read the archive'
    else
        name=$archive
        [ -z "$top" ] || name=$top.tar.gz
        printf 'Downloading %s\n' "${base%/}/$name"
        fetch "$name" "$tmp/$archive" || die 'could not download the release archive'
    fi
    actual=$(digest < "$tmp/$archive") || die 'could not hash the archive'
    [ "${actual%% *}" = "$expected" ] || die 'SHA-256 mismatch'

    # Every member must be a plain file or directory under one top directory
    # clever-VERSION-PLATFORM: no absolute paths, no `..`, no links or devices.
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
fi

# ---- into place -------------------------------------------------------------------------------
[ -f "$new/bin/clever" ] && [ -f "$new/toolchain.toml" ] || die 'the archive is not a clever toolchain'
chmod 755 "$new/bin/"* || die 'could not make the programs executable'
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

# paths under $HOME as ~
real_home=$(cd "${HOME:-/nonexistent}" 2>/dev/null && pwd -P) || real_home=/nonexistent
tilde() {
    case "$1" in
        "${HOME:-/nonexistent}"/*) printf '~/%s' "${1#"$HOME"/}" ;;
        "$real_home"/*) printf '~/%s' "${1#"$real_home"/}" ;;
        *) printf '%s' "$1" ;;
    esac
}
std=${version##*std }
ok "${version%% (*} installed in $(tilde "$dest")"
ok "clever and cleverc linked in $(tilde "$bin_dir")"
ok "std ${std%)}, one version per toolchain"
case ":${PATH:-}:" in
    *":$bin_dir:"*) ;;
    *) printf 'Add %s to PATH to run clever by name.\n' "$(tilde "$bin_dir")" ;;
esac
command -v clang >/dev/null 2>&1 || command -v cc >/dev/null 2>&1 ||
    printf 'Note: building executables needs a C compiler (clang); none is on PATH.\n'

# ---- Lean, for `clever prove` -----------------------------------------------------------------
# clever runs the Lean it was built with (toolchain.toml `lean`) for laws it has no cached
# proof of, and finds it in elan's toolchains. Found: nothing to do. Missing: with
# CLEVER_INSTALL_LEAN=yes, or a yes at the prompt, elan installs it into its usual place
# (and elan itself, with its official installer, if it is not there).
lean_ver=$(sed -n 's/^lean = "\(v[0-9][0-9A-Za-z.+-]*\)"$/\1/p' "$dest/toolchain.toml")
elan_home=${ELAN_HOME:-"${HOME:-}/.elan"}
lean_dir=$elan_home/toolchains/leanprover--lean4---$lean_ver
if [ -z "$lean_ver" ]; then
    :
elif [ -n "${CLEVER_LEAN:-}" ]; then
    ok "Lean: CLEVER_LEAN=$CLEVER_LEAN"
elif [ -x "$lean_dir/bin/lean" ]; then
    ok "Lean ${lean_ver#v} for clever prove: found in $(tilde "$lean_dir")"
else
    answer=${CLEVER_INSTALL_LEAN:-}
    if [ -z "$answer" ] && [ "$tty" = 1 ] && [ -r /dev/tty ]; then
        printf '\n`clever prove` runs Lean %s for laws it has no cached proof of. It is not installed.\n' "${lean_ver#v}"
        printf 'Install it with elan into %s? (about 560 MB to download, 2.7 GB on disk) [Y/n] ' "$(tilde "$lean_dir")"
        read -r answer < /dev/tty || answer=n
        [ -n "$answer" ] || answer=y
    fi
    case "$answer" in
        [Yy]*)
            elan=$(command -v elan 2>/dev/null || true)
            [ -n "$elan" ] || [ ! -x "$elan_home/bin/elan" ] || elan=$elan_home/bin/elan
            if [ -z "$elan" ]; then
                printf 'Installing elan, the Lean toolchain manager (https://github.com/leanprover/elan)\n'
                curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
                    --output "$tmp/elan-init.sh" https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh ||
                    die 'could not download the elan installer'
                sh "$tmp/elan-init.sh" -y --default-toolchain none || die 'the elan installer failed'
                elan=$elan_home/bin/elan
            fi
            "$elan" toolchain install "leanprover/lean4:$lean_ver" || die "elan could not install Lean $lean_ver"
            [ -x "$lean_dir/bin/lean" ] || die "elan installed Lean $lean_ver, but not in $lean_dir"
            ok "Lean ${lean_ver#v} for clever prove: installed by elan in $(tilde "$lean_dir")"
            ;;
        *)
            printf 'Note: `clever prove` runs Lean %s for laws it has no cached proof of. Install it later with\n' "${lean_ver#v}"
            printf '      elan toolchain install leanprover/lean4:%s   (https://lean-lang.org; clever finds it there)\n' "$lean_ver"
            ;;
    esac
fi
