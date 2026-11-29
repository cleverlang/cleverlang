#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

lean_bin="$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
export PATH="$PATH:$lean_bin"

if ! lean --version | rg -q 'version 4\.34\.0,'; then
    echo "Lean 4.34.0 is required" >&2
    exit 1
fi

# Search all project Lean sources, including new files, while respecting repository ignores.
if rg --hidden -n -g '*.lean' -g '!.git/**' '\b(sorry|admit|sorryAx|native_decide)\b|^[[:space:]]*(private[[:space:]]+)?(axiom|constant)[[:space:]]' .; then
    echo "Found an unchecked proof, declaration or decision tactic" >&2
    exit 1
else
    status=$?
    if [ "$status" -ne 1 ]; then
        exit "$status"
    fi
fi

if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    home_prefix="/Users"
    if git grep -a -l -F "$home_prefix/"; then
        echo "Found an absolute user path in tracked files" >&2
        exit 1
    else
        status=$?
        if [ "$status" -ne 1 ]; then
            exit "$status"
        fi
    fi
fi

lake build
lake env lean scripts/Audit.lean
