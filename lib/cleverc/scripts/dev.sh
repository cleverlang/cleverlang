#!/bin/sh
# Development rebuild: the current core (out/dev/cleverc-core, else stage2) compiles src/
# into out/dev/cleverc-core.new; on success it replaces out/dev/cleverc-core.
#   scripts/dev.sh [--from-stage2]
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
mkdir -p out/dev
core=$here/out/dev/cleverc-core
[ -x "$core" ] && [ "$1" != --from-stage2 ] || core=$here/out/stage2/cleverc-core
CLEVER_STD=/nonexistent CLEVER_PRELUDE=/nonexistent CLEVERC_CORE=$core CLEVERC_CACHE=$here/out/dev/cache bin/cleverc build src/main.clvr -o out/dev/cleverc-core.new
mv out/dev/cleverc-core.new out/dev/cleverc-core
echo "built out/dev/cleverc-core (by $core)"
