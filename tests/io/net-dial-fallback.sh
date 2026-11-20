#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
runtime=${1:-"$repo/runtime/clever_io.c"}

"${CC:-cc}" -std=c11 -D_GNU_SOURCE -O2 -Wall -Wextra -Werror -Wno-missing-field-initializers \
  "$repo/tests/io/net_dial_fallback.c" "$runtime" \
  -Wl,--wrap=getaddrinfo,--wrap=freeaddrinfo,--wrap=connect,--wrap=poll,--wrap=close,--wrap=clock_gettime \
  -o "$scratch/net-dial-fallback"

printf 'first\nsecond\n' > "$scratch/oracle.txt"
for scenario in refused refused-timed timeout-then-success both-timeout no-wait dns-exhausts literal4 literal6; do
  env -u CLEVER_NET "$scratch/net-dial-fallback" "$scenario"
done
CLEVER_NET="$scratch/oracle.txt" "$scratch/net-dial-fallback" oracle
