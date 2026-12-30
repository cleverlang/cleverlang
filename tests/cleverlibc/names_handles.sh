#!/usr/bin/env bash
# cleverlibc regressions of the 0.5 safety audit: a closed file handle never names the file that
# reuses its descriptor; DNS names are compared whole; a nameserver anywhere in /etc/resolv.conf
# counts. The last needs a file system of its own: Docker, and `NOT RUN` without it.
set -euo pipefail
cd "$(dirname "$0")/../.."
src=$PWD/tests/cleverlibc
CLEVER=${CLEVER:-$PWD/.lake/build/bin/clever}
OUT=$PWD/out/cleverlibc-names; rm -rf "$OUT"; mkdir -p "$OUT/run"
pids=()
"$CLEVER" c "$src/stale_file.clvr" --exe -o "$OUT/stale_file" & pids+=($!)
"$CLEVER" c "$src/dns_first.clvr" --exe -o "$OUT/dns_first" & pids+=($!)
plat=linux-arm64; dplat=linux/arm64
[[ $(uname -m) == x86_64 ]] && { plat=linux-x86_64; dplat=linux/amd64; }
docker=0
if docker run --rm --platform $dplat alpine:3.20 true > /dev/null 2>&1; then
  docker=1
  "$CLEVER" c "$src/math_dns_check.clvr" --exe --platform $plat -o "$OUT/math_dns_check" & pids+=($!)
fi
for p in "${pids[@]}"; do wait "$p"; done
got=$(cd "$OUT/run" && "$OUT/stale_file")
[[ $got == "stale file ok" ]] || { echo "FAIL stale_file: $got"; exit 1; }
echo "$got"
python3 "$src/dns-names-peer.py" "$OUT/dns_first"
python3 "$src/dns-first-peer.py" "$OUT/dns_first"
if [[ $docker == 0 ]]; then echo "resolv.conf: NOT RUN (no Docker for $dplat)"; echo "NAMES AND HANDLES OK"; exit 0; fi
# the nameserver after 8 KiB of comments; split over a read of 8192 bytes; after one line longer
# than the buffer; on the last line, without a newline
python3 - "$OUT" <<'PY'
import sys
ns = "nameserver 127.0.0.1"
pad = lambda n: "".join("# %060d\n" % i for i in range(n // 63 + 1))[:n - 1] + "\n"
cases = {"far": pad(20000) + ns + "\n", "split": pad(8192 - 7) + ns + "\n",
         "long": "#" + "x" * 30000 + "\n" + ns + "\n", "last": pad(16384) + ns, "short": ns + "\n"}
for k, t in cases.items():
    open(f"{sys.argv[1]}/resolv.{k}", "w").write(t)
PY
for k in short far split long last; do
  got=$(docker run --rm --platform $dplat -v "$OUT:/t:ro" -v "$OUT/resolv.$k:/etc/resolv.conf:ro" alpine:3.20 /t/math_dns_check 2>&1) || true
  [[ $got == "math ok, DNS race.test -> 127.0.0.1" ]] || { echo "FAIL resolv.conf ($k): $got"; exit 1; }
done
echo "resolv.conf ok: 5 files, up to 30 KB"
echo "NAMES AND HANDLES OK"
