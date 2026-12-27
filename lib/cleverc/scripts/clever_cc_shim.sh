#!/bin/sh
# A stand-in for the Lean `clever` in the reference's own test scripts: `clever c F --exe -o P`
# (a native executable) is built by cleverc; every other command (run, wasm, prove, trust, and
# `--caps=host` builds, which cleverc does not implement) goes to the Lean `clever`.
# SHIM_LOG: a file that lists what cleverc built.
here=$(cd "$(dirname "$0")/.." && pwd)
REAL=${CLEVER_REAL:-/Users/betterclever/projects/cleverlang/.lake/build/bin/clever}
if [ "$1" = c ]; then
  case " $* " in *" --exe "*) ;; *) exec "$REAL" "$@";; esac
  case " $* " in *--caps=host*|*" --link "*) echo "lean: $*" >> "${SHIM_LOG:-/dev/null}"; exec "$REAL" "$@";; esac
  shift
  src=""; out=""
  while [ $# -gt 0 ]; do
    case "$1" in
      -o) out=$2; shift 2;;
      -*) shift;;
      *) src=$1; shift;;
    esac
  done
  echo "cleverc: $src -> $out" >> "${SHIM_LOG:-/dev/null}"
  exec "$here/bin/cleverc" exe "$src" -o "$out"
fi
exec "$REAL" "$@"
