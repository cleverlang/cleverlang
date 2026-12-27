#!/bin/sh
# tests/io/netunix.sh, and in a container netunix-linux.sh: `netunix live` and `netunix keep` of
# executable $1, and $1_async, with real sockets, in a new directory. $2 is keep_probe.c, built for this system.
set -eu
exe=$1 probe=$2
T=$(mktemp -d "${TMPDIR:-/tmp}/netunix.XXXXXX")
trap 'rm -rf "$T"' EXIT
mkdir "$T/root" "$T/out"
cd "$T/root"
# a socket that listens outside the root, and the links that lead there
CLEVER_ROOT="$T/out" "$exe" bind > /dev/null
echo x > plain
ln -s ../out/out.sock link.sock
ln -s ../out linkdir
ln -s ../out/made.sock dangling.sock
"$exe" live > "$T/live" 2>&1 || { cat "$T/live"; exit 1; }
[ "$(cat "$T/live")" = "unix sockets ok" ] || { cat "$T/live"; exit 1; }
[ "$(ls "$T/out")" = out.sock ] || { echo "made outside the root: $(ls "$T/out")"; exit 1; }
for threads in 1 4; do
  sum=$(CLEVER_THREADS=$threads "${exe}_async") || sum="$sum, failed"
  [ "$sum" = 2080 ] || { echo "async, $threads threads: $sum"; exit 1; }
done
if [ "$(uname -s)" = Darwin ]; then
  DYLD_INSERT_LIBRARIES=$probe "$exe" keep < /dev/null > "$T/keep" 2> "$T/seen"
else
  mkfifo "$T/in"
  "$exe" keep < "$T/in" > "$T/keep" & pid=$!
  exec 3> "$T/in"
  i=0; while ! grep -q ready "$T/keep"; do i=$((i + 1)); [ $i -lt 100 ] || break; sleep 0.05; done
  "$probe" $pid 2> "$T/seen"
  exec 3>&-
  wait $pid
fi
[ "$(cat "$T/keep")" = ready ] && [ "$(cat "$T/seen")" = "keepalive 47 11 5" ] \
  || { echo "keepalive: $(cat "$T/keep"), the kernel has: $(cat "$T/seen")"; exit 1; }
