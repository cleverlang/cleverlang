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
        "CLEVER_HOME overrides where toolchains live (default: \$HOME/.clever)." \
        "CLEVER_BIN_DIR overrides where clever and cleverc go (default: \$CLEVER_HOME/bin)." \
        'CLEVER_VERSION installs that version (default: the latest release).' \
        'CLEVER_DEFAULT=no installs it without making it the default toolchain.' \
        'CLEVER_MODIFY_PATH=yes|no adds the bin directory to PATH in your shell profiles, or not, without asking (with no terminal: not).' \
        'CLEVER_RELEASE_URL overrides the HTTPS release directory.' \
        'CLEVER_ARCHIVE installs a local archive (its .sha256 sidecar beside it) instead.' \
        'CLEVER_INSTALLER uses a local clever-install (its .sha256 sidecar beside it).' \
        'CLEVER_INSTALL_PLAIN=1 unpacks with tar instead of clever-install.' \
        'CLEVER_INSTALL_LEAN=yes|no installs Lean for clever prove with elan, or not, without asking.' \
        'CLEVER_INSTALL_PKG=no skips clever-pkg, the package manager (default: installed, except with CLEVER_ARCHIVE).' \
        'clever-pkg alone, without the toolchain: curl -fsSL https://pkg.cleverlang.org/install-pkg.sh | sh'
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
case "$home" in /*) ;; *) die 'CLEVER_HOME must be an absolute path' ;; esac
case "${CLEVER_BIN_DIR:-/}" in /*) ;; *) die 'CLEVER_BIN_DIR must be an absolute path' ;; esac
want_version=${CLEVER_VERSION:-}
case "$want_version" in
    '') ;;
    *[!0-9A-Za-z.+-]*) die "not a version: $want_version" ;;
    *) printf '%s\n' "$want_version" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+([-+][0-9A-Za-z.]+)?$' ||
           die "not a version: $want_version" ;;
esac
umask 022
mkdir -p "$home/toolchains" || die 'could not create the install directories'
# the real path: macOS's sandbox matches paths after symlinks are resolved (/tmp is /private/tmp,
# a home can be a link), so clever-install is given ~/.clever as the kernel will see it
home=$(cd "$home" && pwd -P) || die "could not resolve $home"
bin_dir=${CLEVER_BIN_DIR:-$home/bin}
mkdir -p "$bin_dir" || die "could not create $bin_dir"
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
[ -z "$want_version" ] || archive=clever-$want_version-$platform.tar.gz
if [ -n "${CLEVER_ARCHIVE:-}" ]; then
    [ -r "$CLEVER_ARCHIVE" ] && [ -f "$CLEVER_ARCHIVE.sha256" ] || die "CLEVER_ARCHIVE needs the archive and its .sha256"
    cp "$CLEVER_ARCHIVE.sha256" "$tmp/checksum" || die 'could not read the checksum'
else
    if ! fetch "$archive.sha256" "$tmp/checksum" 2>/dev/null; then
        # a 404: no release for this platform yet (asked again, since curl --retry can exit 0 on one)
        code=$(curl -q --silent --location --proto '=https' --proto-redir '=https' --connect-timeout 15 \
            --output /dev/null --write-out '%{http_code}' "${base%/}/$archive.sha256" 2>/dev/null) || code=
        if [ "$code" = 404 ] && [ -n "$want_version" ]; then
            die "there is no clever $want_version for $platform (the releases: https://github.com/cleverlang/cleverlang/releases)"
        fi
        [ "$code" != 404 ] || die "there is no prebuilt clever for $platform yet; build it from source: https://cleverlang.org/book/01-quickstart.html#building-from-source"
        die "could not download ${base%/}/$archive.sha256${code:+ (HTTP $code)}"
    fi
fi
expected=$(sidecar_hash "$tmp/checksum") || die 'invalid SHA-256 sidecar'
# a sidecar of `HASH SIZE TOP` (tools/release/pack.sh) lets clever-install show progress
size=$(LC_ALL=C awk 'NR == 1 && $2 ~ /^[0-9]+$/ { print $2 }' "$tmp/checksum")
top=$(LC_ALL=C awk -v p="$platform" 'NR == 1 && $3 ~ ("^clever-[0-9][0-9A-Za-z.+-]*-" p "$") { print $3 }' "$tmp/checksum")
# a versioned sidecar names that version (the tar path checks the archive's own top directory too)
[ -z "$want_version" ] || [ -z "$top" ] || [ "$top" = "clever-$want_version-$platform" ] ||
    die "the sidecar of $archive names $top"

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
    [ -z "$want_version" ] || [ "$top" = "clever-$want_version-$platform" ] || die "$archive holds $top"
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
# The native front door and Lean CLI travel together. Older archives only
# have bin/clever and no clever-lean checksum.
if grep -q '^clever-lean =' "$new/toolchain.toml"; then
    [ -f "$new/libexec/clever-lean" ] || die 'missing libexec/clever-lean'
    chmod 755 "$new/libexec/clever-lean" || die 'could not make libexec/clever-lean executable'
fi
version=$("$new/bin/clever" --version) || die 'clever --version failed'
case "$version" in 'clever '[0-9]*) ;; *) die 'unexpected clever --version output' ;; esac

dest=$home/toolchains/${top#clever-}
[ ! -e "$dest" ] || mv "$dest" "$tmp/old" || die "could not replace $dest"
mv "$new" "$dest" || die "could not install into $dest"
made_default=0
if [ "${CLEVER_DEFAULT:-yes}" != no ] || [ ! -e "$home/toolchains/current" ]; then
    ln -sfn "$dest" "$home/toolchains/current" || die 'could not make it the default toolchain'
    made_default=1
fi

# paths under $HOME as ~
real_home=$(cd "${HOME:-/nonexistent}" 2>/dev/null && pwd -P) || real_home=/nonexistent
tilde() {
    case "$1" in
        "${HOME:-/nonexistent}"/*) printf '~/%s' "${1#"$HOME"/}" ;;
        "$real_home"/*) printf '~/%s' "${1#"$real_home"/}" ;;
        *) printf '%s' "$1" ;;
    esac
}
case "$version" in
    *'std '*) std=${version##*std }; std=${std%)} ;;
    *) std=$(sed -n 's/^std = "\([^"]*\)"/\1/p' "$dest/toolchain.toml" | sed 's/^sha256://' | cut -c1-12) ;;
esac
v_inst=${top#clever-}
v_inst=${v_inst%-"$platform"}
ok "${version%% (*} installed in $(tilde "$dest")"
if [ "$made_default" = 1 ]; then ok "clever and cleverc in $(tilde "$bin_dir") run it (the default toolchain)"
else ok "the default toolchain stays $(readlink "$home/toolchains/current" | sed 's|.*/||'); run this one with clever +$v_inst"; fi
ok "std ${std:-bundled}, one version per toolchain"

# ---- clever and cleverc in the bin directory: the toolchain shim -----------------------------
# `clever` there is a small script that runs the toolchain the directory asks for (a
# `clever-toolchain` file, `clever +VERSION`, CLEVER_TOOLCHAIN_VERSION, else the default) with
# exec, and that answers `clever toolchain ...` and `clever self uninstall` itself; `cleverc`
# is a link to it. Rewritten on every install, through a new file, so a running copy (as during
# `clever toolchain update`) keeps reading the old one.
sq() { printf "'%s'" "$(printf '%s' "$1" | sed "s/'/'\\\\''/g")"; }
env_file=$home/env
case "$env_file" in
    "$real_home"/*) rel=${env_file#"$real_home"/}
        case "$rel" in *[\"\$\`\\]*) env_line=". $(sq "$env_file")" ;; *) env_line=". \"\$HOME/$rel\"" ;; esac ;;
    *) env_line=". $(sq "$env_file")" ;;
esac
release_url=${CLEVER_RELEASE_URL:-}
for b in clever cleverc; do
    [ ! -d "$bin_dir/$b" ] || die "$bin_dir/$b is a directory"
done
{
    printf '#!/bin/sh\n'
    printf '# clever toolchain shim, written by install.sh (https://cleverlang.org/install.sh)\n'
    printf 'home=%s\n' "$(sq "$home")"
    printf 'bin_dir=%s\n' "$(sq "$bin_dir")"
    printf 'platform=%s\n' "$platform"
    printf 'env_line=%s\n' "$(sq "$env_line")"
    printf 'release_url=%s\n' "$(sq "$release_url")"
    cat <<'SHIM'
# clever and cleverc run the toolchain asked for here, first match:
#   clever +0.1.0 ARGS             that version, for one command
#   CLEVER_TOOLCHAIN_VERSION       that version, for a shell
#   clever-toolchain               a file naming the version, here or in a parent directory
#   the default                    clever toolchain default VERSION
# and `clever toolchain ...` / `clever self uninstall` manage the toolchains; `clever pkg ...`
# runs clever-pkg, the package manager.
set -u
self=${0##*/}
[ "$self" = cleverc ] || self=clever
die() { printf '%s: %s\n' "$self" "$*" >&2; exit 1; }
valid() {
    case "$1" in ''|*[!0-9A-Za-z.+-]*) return 1 ;; esac
    printf '%s\n' "$1" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+([-+][0-9A-Za-z.]+)?$'
}
default_version() {
    t=$(readlink "$home/toolchains/current" 2>/dev/null) || return 1
    t=${t##*/}
    printf '%s\n' "${t%-"$platform"}"
}
dir_of() { printf '%s\n' "$home/toolchains/$1-$platform"; }
is_installed() { [ -f "$(dir_of "$1")/toolchain.toml" ] && [ -x "$(dir_of "$1")/bin/clever" ]; }
# the version asked for here, into $want and where it comes from into $why
pick() {
    if [ -n "${CLEVER_TOOLCHAIN_VERSION:-}" ]; then
        want=$CLEVER_TOOLCHAIN_VERSION; why=CLEVER_TOOLCHAIN_VERSION; return 0
    fi
    d=${PWD:-}
    while :; do
        if [ -f "$d/clever-toolchain" ]; then
            why=${d:-}/clever-toolchain
            want=$(sed -e 's/#.*//' -e 's/[[:space:]]//g' "$why" | grep -v '^$' | head -n 1)
            [ -n "$want" ] || die "$why names no version"
            return 0
        fi
        [ -n "$d" ] && [ "$d" != / ] || break
        d=${d%/*}
    done
    want=$(default_version) || die "there is no default toolchain; run: clever toolchain install VERSION"
    why=default
}
installed_versions() {
    for d in "$home"/toolchains/*-"$platform"; do
        [ -f "$d/toolchain.toml" ] && [ ! -L "$d" ] || continue
        n=${d##*/}
        printf '%s\n' "${n%-"$platform"}"
    done | sort -t. -k1,1n -k2,2n -k3,3n
}
# run install.sh (the one served, or CLEVER_INSTALL_SCRIPT) for VERSION; DEFAULT yes|no
run_installer() {
    url=${CLEVER_INSTALL_URL:-https://pkg.cleverlang.org/install.sh}
    t=$(mktemp "$home/toolchains/.install-sh.XXXXXX") || die 'could not create a temporary file'
    if [ -n "${CLEVER_INSTALL_SCRIPT:-}" ]; then
        cp "$CLEVER_INSTALL_SCRIPT" "$t" || { rm -f "$t"; die "could not read $CLEVER_INSTALL_SCRIPT"; }
    else
        case "$url" in https://?*) ;; *) rm -f "$t"; die 'CLEVER_INSTALL_URL must use HTTPS' ;; esac
        curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
            --connect-timeout 15 --output "$t" "$url" || { rm -f "$t"; die "could not download $url"; }
    fi
    if [ -n "$release_url" ] && [ -z "${CLEVER_RELEASE_URL:-}" ]; then CLEVER_RELEASE_URL=$release_url; export CLEVER_RELEASE_URL; fi
    CLEVER_HOME=$home CLEVER_BIN_DIR=$bin_dir CLEVER_VERSION=$1 CLEVER_DEFAULT=$2 \
        CLEVER_MODIFY_PATH=${CLEVER_MODIFY_PATH:-no} sh "$t"
    s=$?
    rm -f "$t"
    return $s
}
latest_version() {
    base=${CLEVER_RELEASE_URL:-${release_url:-https://pkg.cleverlang.org/releases}}
    case "$base" in https://?*) ;; *) die 'the release URL must use HTTPS' ;; esac
    side=$(curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
        --connect-timeout 15 "${base%/}/clever-$platform.tar.gz.sha256") || die "could not reach ${base%/}"
    top=$(printf '%s\n' "$side" | awk 'NR == 1 { print $3 }')
    v=${top#clever-}
    v=${v%-"$platform"}
    valid "$v" && [ "$top" = "clever-$v-$platform" ] || die "the latest release's sidecar names no version"
    printf '%s\n' "$v"
}
usage() {
    cat <<'EOF'
clever toolchain list               the installed toolchains, the default and the one used here
clever toolchain show               the toolchain used here, and why
clever toolchain update             install the latest release and make it the default
clever toolchain install VERSION    install a version (the default stays)
clever toolchain default [VERSION]  show or set the default
clever toolchain uninstall VERSION  remove a version (not the default)
clever self uninstall [-y]          remove the toolchains, clever, cleverc and the PATH setup

A project pins its toolchain with a file named clever-toolchain that holds a version (0.1.1);
clever +VERSION ARGS runs one command with that version.
EOF
}
toolchain() {
    cmd=${1:-help}
    [ "$#" -eq 0 ] || shift
    case "$cmd" in
    list)
        [ "$#" -eq 0 ] || die 'usage: clever toolchain list'
        dv=$(default_version) || dv=
        pick
        vs=$(installed_versions)
        [ -n "$vs" ] || { echo 'no toolchains installed; run: clever toolchain update'; return 0; }
        for v in $vs; do
            m=' '; [ "$v" != "$dv" ] || m='*'
            note=; [ "$v" != "$dv" ] || note=' (default)'
            if [ "$v" = "$want" ] && [ "$why" != default ]; then note="$note (used here: $why)"; fi
            printf '%s %s%s\n' "$m" "$v" "$note"
        done
        if [ "$why" != default ] && ! is_installed "$want"; then
            printf '! %s (used here: %s) is not installed; run: clever toolchain install %s\n' "$want" "$why" "$want"
        fi ;;
    show)
        [ "$#" -eq 0 ] || die 'usage: clever toolchain show'
        pick
        if is_installed "$want"; then printf '%s (%s)\n%s\n' "$want" "$why" "$(dir_of "$want")"
        else printf '%s (%s), not installed; run: clever toolchain install %s\n' "$want" "$why" "$want"; return 1; fi ;;
    update)
        [ "$#" -eq 0 ] || die 'usage: clever toolchain update'
        latest=$(latest_version) || exit 1
        dv=$(default_version) || dv=
        if [ "$latest" = "$dv" ] && is_installed "$latest"; then
            echo "clever $latest is the latest release and the default"
        elif is_installed "$latest"; then
            ln -sfn "$(dir_of "$latest")" "$home/toolchains/current" || die 'could not set the default'
            echo "clever $latest (installed already) is now the default; it was ${dv:-none}"
        else
            run_installer "$latest" yes || exit 1
            [ -z "$dv" ] || echo "clever ${dv} stays installed; remove it with: clever toolchain uninstall $dv"
        fi
        pick
        if [ "$why" != default ] && [ "$want" != "$latest" ]; then
            echo "note: here $why picks clever $want"
        fi ;;
    install)
        [ "$#" -eq 1 ] || die 'usage: clever toolchain install VERSION'
        valid "$1" || die "not a version: $1"
        if is_installed "$1"; then echo "clever $1 is installed already"; return 0; fi
        run_installer "$1" no ;;
    default)
        if [ "$#" -eq 0 ]; then default_version || die 'there is no default toolchain'; return 0; fi
        [ "$#" -eq 1 ] || die 'usage: clever toolchain default [VERSION]'
        valid "$1" || die "not a version: $1"
        is_installed "$1" || die "clever $1 is not installed; run: clever toolchain install $1"
        ln -sfn "$(dir_of "$1")" "$home/toolchains/current" || die 'could not set the default'
        echo "clever $1 is the default" ;;
    uninstall|remove)
        [ "$#" -eq 1 ] || die 'usage: clever toolchain uninstall VERSION'
        valid "$1" || die "not a version: $1"
        d=$(dir_of "$1")
        [ -f "$d/toolchain.toml" ] && [ ! -L "$d" ] || die "clever $1 is not installed"
        [ "$1" != "$(default_version 2>/dev/null)" ] ||
            die "clever $1 is the default; make another one the default first (clever toolchain default VERSION)"
        rm -rf "$d" || die "could not remove $d"
        echo "removed clever $1" ;;
    help|-h|--help) usage ;;
    *) usage >&2; return 2 ;;
    esac
}
# the files install.sh added a line to, and the line
profile_files() {
    for f in "$HOME/.profile" "$HOME/.bashrc" "$HOME/.bash_profile" "${ZDOTDIR:-$HOME}/.zshenv"; do
        [ -f "$f" ] && grep -qxF "$env_line" "$f" && printf '%s\n' "$f"
    done
    return 0
}
self_uninstall() {
    yes=0
    [ "${1:-}" != -y ] || yes=1
    if [ "$yes" = 0 ]; then
        [ -r /dev/tty ] || die 'clever self uninstall -y, to run without asking'
        printf 'Remove %s, %s (clever-pkg too) and %s, and the PATH lines in your shell profiles? [y/N] ' \
            "$home/toolchains" "$bin_dir" "$home/env" > /dev/tty
        read -r a < /dev/tty || a=
        case "$a" in [Yy]*) ;; *) echo 'nothing removed'; return 1 ;; esac
    fi
    for f in $(profile_files); do
        t=$(mktemp "${f}.clever.XXXXXX") || die "could not edit $f"
        grep -vxF "$env_line" "$f" > "$t"
        cat "$t" > "$f" && rm -f "$t" && echo "removed the clever line from $f"
    done
    fish=${XDG_CONFIG_HOME:-$HOME/.config}/fish/conf.d/clever.fish
    if [ -f "$fish" ] && grep -qF "$home/env.fish" "$fish"; then rm -f "$fish" && echo "removed $fish"; fi
    for b in clever cleverc; do
        l=$HOME/.local/bin/$b
        [ -L "$l" ] && [ "$(readlink "$l")" = "$bin_dir/$b" ] && rm -f "$l" && echo "removed $l"
    done
    rm -rf "$home/toolchains" "$home/env" "$home/env.fish"
    # clever-pkg (installed with the toolchain or by install-pkg.sh); ~/.clever/pkgs, the
    # programs installed with it, stays and is listed below
    rm -f "$home/bin/clever-pkg" "$home/libexec/clever-pkg" "$bin_dir/clever-pkg"
    rmdir "$home/libexec" 2>/dev/null || true
    if [ "$bin_dir" = "$home/bin" ]; then rm -rf "$bin_dir"; else rm -f "$bin_dir/cleverc" "$bin_dir/clever"; fi
    echo "removed the clever toolchains and $bin_dir"
    rest=$(ls -A "$home" 2>/dev/null)
    if [ -n "$rest" ]; then
        printf '%s still holds %s (packages, caches, registry credentials); remove it with: rm -rf %s\n' \
            "$home" "$(printf '%s' "$rest" | tr '\n' ' ')" "$home"
    else
        rmdir "$home" 2>/dev/null
    fi
    return 0
}

if [ "$self" = clever ]; then
    case "${1:-}" in
        toolchain) shift; toolchain "$@"; exit $? ;;
        pkg)
            shift
            for p in "$home/bin/clever-pkg" "$bin_dir/clever-pkg"; do
                [ -x "$p" ] && exec "$p" "$@"
            done
            p=$(command -v clever-pkg 2>/dev/null) && exec "$p" "$@"
            die 'clever-pkg is not installed; run: curl -fsSL https://pkg.cleverlang.org/install-pkg.sh | sh' ;;
        self)
            [ "${2:-}" = uninstall ] || die 'usage: clever self uninstall [-y]'
            shift 2; self_uninstall "$@"; exit $? ;;
    esac
fi
case "${1:-}" in
    +[0-9]*) want=${1#+}; why="+$want"; shift ;;
    *) pick ;;
esac
valid "$want" || die "$why: not a version: $want"
d=$(dir_of "$want")
if [ ! -x "$d/bin/$self" ]; then
    if [ "$why" = default ]; then die "the default toolchain, clever $want, is missing from $d; run: clever toolchain update"; fi
    die "clever $want ($why) is not installed; run: clever toolchain install $want"
fi
exec "$d/bin/$self" "$@"
SHIM
} > "$bin_dir/.clever.new" || die "could not write $bin_dir/clever"
chmod 755 "$bin_dir/.clever.new" && mv -f "$bin_dir/.clever.new" "$bin_dir/clever" || die "could not write $bin_dir/clever"
ln -sfn clever "$bin_dir/cleverc" || die "could not link $bin_dir/cleverc"

# ~/.local/bin/clever and cleverc of an earlier install (links into toolchains/current) now
# point at the shim, so a PATH that has ~/.local/bin keeps working and honours pins
if [ "$bin_dir" != "$real_home/.local/bin" ] && [ "$bin_dir" != "${HOME:-/nonexistent}/.local/bin" ]; then
    for b in clever cleverc; do
        l=${HOME:-/nonexistent}/.local/bin/$b
        if [ -L "$l" ]; then
            case "$(readlink "$l")" in
                */toolchains/current/bin/"$b") ln -sf "$bin_dir/$b" "$l" && ok "$(tilde "$l") now points at $(tilde "$bin_dir/$b")" ;;
            esac
        fi
    done
fi

# ---- PATH -------------------------------------------------------------------------------------
# ~/.clever/env puts the bin directory on PATH (once); a line sourcing it goes into the shell
# profiles (and a conf.d file for fish), with a yes or CLEVER_MODIFY_PATH=yes
fishq() { printf "'%s'" "$(printf '%s' "$1" | sed -e 's/\\/\\\\/g' -e "s/'/\\\\'/g")"; }
{
    printf '# put the clever programs on PATH (written by install.sh; `clever self uninstall` removes it)\n'
    printf 'case ":${PATH}:" in\n    *:%s:*) ;;\n    *) export PATH=%s:"$PATH" ;;\nesac\n' "$(sq "$bin_dir")" "$(sq "$bin_dir")"
    # and the programs clever-pkg installs (clever-pkg install NAME)
    printf 'case ":${PATH}:" in\n    *:%s:*) ;;\n    *) export PATH=%s:"$PATH" ;;\nesac\n' "$(sq "$home/pkgs/bin")" "$(sq "$home/pkgs/bin")"
} > "$home/env" || die "could not write $home/env"
{
    printf '# put the clever programs on PATH (written by install.sh)\n'
    printf 'if not contains -- %s $PATH\n    set -gx PATH %s $PATH\nend\n' "$(fishq "$bin_dir")" "$(fishq "$bin_dir")"
    printf 'if not contains -- %s $PATH\n    set -gx PATH %s $PATH\nend\n' "$(fishq "$home/pkgs/bin")" "$(fishq "$home/pkgs/bin")"
} > "$home/env.fish" || die "could not write $home/env.fish"
path_note=
case ":${PATH:-}:" in
    *":$bin_dir:"*) ;;
    *)
        # asked at a terminal (Enter is yes); with none and no CLEVER_MODIFY_PATH, nothing is
        # edited and the line to add is printed, as for Lean below
        answer=${CLEVER_MODIFY_PATH:-}
        if [ -z "$answer" ] && [ "$tty" = 1 ] && [ -r /dev/tty ]; then
            printf '\nAdd %s to PATH in your shell profiles? [Y/n] ' "$(tilde "$bin_dir")"
            read -r answer < /dev/tty || answer=n
            [ -n "$answer" ] || answer=y
        fi
        case "$answer" in
            [Yy]*)
                changed=
                zd=${ZDOTDIR:-${HOME:-}}
                for f in "$HOME/.profile" "$HOME/.bashrc" "$HOME/.bash_profile" "$zd/.zshenv"; do
                    case "$f" in
                        */.profile) ;;
                        */.zshenv) [ -f "$f" ] || [ -f "$zd/.zshrc" ] || case "${SHELL:-}" in */zsh) ;; *) continue ;; esac ;;
                        *) [ -f "$f" ] || continue ;;
                    esac
                    if [ -f "$f" ] && grep -qxF "$env_line" "$f"; then continue; fi
                    if [ -s "$f" ] && [ -n "$(tail -c 1 "$f")" ]; then printf '\n' >> "$f"; fi
                    printf '%s\n' "$env_line" >> "$f" || die "could not edit $f"
                    changed="$changed $(tilde "$f")"
                done
                fish_dir=${XDG_CONFIG_HOME:-$HOME/.config}/fish
                if [ -d "$fish_dir" ]; then
                    mkdir -p "$fish_dir/conf.d" &&
                        printf 'source %s\n' "$(fishq "$home/env.fish")" > "$fish_dir/conf.d/clever.fish" &&
                        changed="$changed $(tilde "$fish_dir/conf.d/clever.fish")"
                fi
                if [ -n "$changed" ]; then
                    ok "$(tilde "$bin_dir") added to PATH in$changed"
                fi
                path_note="Open a new shell, or run $env_line, to use clever here." ;;
            *) path_note="To run clever by name, add $(tilde "$bin_dir") to PATH: $env_line" ;;
        esac ;;
esac

[ -z "$path_note" ] || printf '%s\n' "$path_note"
command -v clang >/dev/null 2>&1 || command -v cc >/dev/null 2>&1 ||
    printf 'Note: building executables needs a C compiler (clang); none is on PATH.\n'

# ---- clever-pkg, the package manager ----------------------------------------------------------
# Its own installer (install-pkg.sh: the archive checked against its .sha256, then
# ~/.clever/bin/clever-pkg and ~/.clever/libexec/clever-pkg); `clever pkg ARGS` runs it.
# Skipped with CLEVER_INSTALL_PKG=no, for a local CLEVER_ARCHIVE (unless CLEVER_INSTALL_PKG=yes),
# and for a CLEVER_HOME other than ~/.clever (clever-pkg lives there). A failure is a note, not
# a failed install.
want_pkg=${CLEVER_INSTALL_PKG:-}
[ -n "$want_pkg" ] || { [ -n "${CLEVER_ARCHIVE:-}" ] && want_pkg=no || want_pkg=yes; }
case "$want_pkg" in
    [Yy]*)
        if [ "$home" != "$real_home/.clever" ] && [ "$home" != "${HOME:-/nonexistent}/.clever" ]; then
            printf 'Note: clever-pkg installs into ~/.clever only; with CLEVER_HOME=%s it was skipped\n' "$home"
        else
            pkg_url=${CLEVER_PKG_INSTALL_URL:-https://pkg.cleverlang.org/install-pkg.sh}
            case "$pkg_url" in https://?*) ;; *) die 'CLEVER_PKG_INSTALL_URL must use HTTPS' ;; esac
            if curl -q --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
                    --connect-timeout 15 --output "$tmp/install-pkg.sh" "$pkg_url" &&
                CLEVER_MODIFY_PATH=no sh "$tmp/install-pkg.sh" > "$tmp/install-pkg.out" 2>&1; then
                ok "$(grep -o 'clever-pkg [0-9][^:]*' "$tmp/install-pkg.out" | head -n 1): the package manager (clever pkg ..., clever-pkg ...)"
            else
                printf 'Note: clever-pkg was not installed:\n'; tail -n 3 "$tmp/install-pkg.out" 2>/dev/null || true
                printf '      install it later with: curl -fsSL %s | sh\n' "$pkg_url"
            fi
        fi ;;
esac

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
