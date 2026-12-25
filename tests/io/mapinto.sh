#!/usr/bin/env bash
# SPEC-v3 §4.13, "Mapping into a buffer": Fs.mapInto / Fs.mapWordsInto. mapinto.clvr over one
# generated tree on every host (native, where the large cases are mapped copy-on-write;
# native under ASan + UBSan and -DCLEVER_SIM, which read; the interpreter; wasm): the expected
# output is computed here in Python. Natively the file whose pages were mapped is pinned (not
# opened for writing), one only read is not; strace, where present, shows the mappings; the
# trust report names the host assumption.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
CC=${CC:-clang}
OUT=$PWD/out/io/mapinto
rm -rf "$OUT"
mkdir -p "$OUT"
export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1
fail() { echo "io mapinto: $*"; exit 1; }
tree() {
  python3 - "$1" <<'PY'
import os, sys
d = sys.argv[1]
os.makedirs(d + "/dir", exist_ok=True)
def gen(n, seed):
    out = bytearray()
    x = seed
    while len(out) < n:
        x = (x * 6364136223846793005 + 1442695040888963407) % 2**64
        out += (x >> 32).to_bytes(4, "little")
    return bytes(out[:n])
files = {"big.bin": gen(2**20 + 123, 1), "mid.bin": gen(100001, 3), "small.txt": b"hello mapped\n",
         "empty.bin": b"", "dir/inner.txt": b"inner"}
for name, data in files.items():
    with open(d + "/" + name, "wb") as f: f.write(data)
PY
}
tree "$OUT/want"
python3 - "$OUT/want" > "$OUT/out.want" <<'PY'
import sys
d = sys.argv[1]
M = 2**64
rd = lambda n: open(d + "/" + n, "rb").read()
big, mid, small = rd("big.bin"), rd("mid.bin"), rd("small.txt")
def words(b):
    b = b + bytes(-len(b) % 8)
    return [int.from_bytes(b[i:i + 8], "little") for i in range(0, len(b), 8)]
def digest(w, i):
    t = len(w)
    while i < len(w):
        t = (t * 31 + w[i]) % M; i += 8
    return t
def bdigest(b, i):
    t = len(b)
    while i < len(b):
        t = (t * 31 + b[i]) % M; i += 61
    return t
w = [7] * 300000
bw = words(big)
w[8192:8192 + len(bw)] = bw
print("words", len(big)); print("before", w[8191]); print("first", w[8192])
print("last", w[8192 + 131087]); print("after", w[8192 + 131088]); print("digest", digest(w, 0))
w[8192] = 1; w[9000] = (w[9000] + 2) % M
w += list(range(300000))
print("grown", digest(w, 3)); print("file", int.from_bytes(big[:8], "little"))
b = bytearray(3145728)
b[65536:65536 + len(big)] = big
print("bytes", len(big)); print("bytes digest", bdigest(b, 0))
b[65537:65537 + len(mid)] = mid
print("unaligned", len(mid)); print("unaligned digest", bdigest(b, 5))
b[131072:131072 + len(mid)] = mid
print("sub", len(mid)); print("sub digest", bdigest(b, 7))
s = [M - 1] * 4
sw = words(small)
s[1:1 + len(sw)] = sw
print("small", len(small))
for k in range(4): print("small", k, s[k])
print("empty 0")
for n, a in [("too long", "failed"), ("past the end", "failed"), ("missing", "missing"), ("dir", "failed"),
             ("escape", "failed"), ("writing", "failed")]: print(n, a)
print("closed 3"); print("new", ord("a") + ord("c") * 1000)
print("read-only", len(small))
PY
"$CLEVER" c tests/io/mapinto.clvr --exe --via-c --keep-c -o "$OUT/mapinto"
# wasm where this clang targets it
hosts="native sim interp"
if "$CLEVER" wasm tests/io/mapinto.clvr -o "$OUT/mapinto.wasm" > "$OUT/wasm.log" 2>&1; then hosts="$hosts wasm"
else echo "io mapinto: no wasm build here ($(tail -n 1 "$OUT/wasm.log")), wasm skipped"; fi
RT=(); [ -f runtime/clever_rt.c ] && RT=(runtime/clever_rt.c)
SAN="-fsanitize=address,undefined -fno-sanitize-recover=all"
if "$CC" -std=c11 -O1 -g -w $SAN "$OUT/mapinto.c" "${RT[@]}" -o "$OUT/mapinto_asan" -lpthread 2> "$OUT/asan.log"
then hosts="$hosts native-asan"; else echo "io mapinto: no sanitizer runtime here, native-asan skipped"; fi
"$CC" -std=c11 -O2 -w -DCLEVER_SIM "$OUT/mapinto.c" "${RT[@]}" -o "$OUT/mapinto_sim" -lpthread
n=0
for h in $hosts; do
  d=$OUT/$h
  tree "$d"
  case $h in
    native) CLEVER_ROOT=$d "$OUT/mapinto" > "$OUT/$h.out" ;;
    native-asan) CLEVER_ROOT=$d "$OUT/mapinto_asan" > "$OUT/$h.out" ;;
    sim) CLEVER_ROOT=$d "$OUT/mapinto_sim" > "$OUT/$h.out" ;;
    interp) "$CLEVER" run tests/io/mapinto.clvr main --root "$d" < /dev/null > "$OUT/$h.out" ;;
    wasm) CLEVER_ROOT=$d "$NODE" tests/io/main.mjs "$OUT/mapinto.wasm" < /dev/null > "$OUT/$h.out" ;;
  esac
  cmp -s "$OUT/out.want" "$OUT/$h.out" || { diff "$OUT/out.want" "$OUT/$h.out" | head -20; fail "$h: output differs"; }
  diff -r "$OUT/want" "$d" > "$OUT/$h.diff" || { cat "$OUT/$h.diff"; fail "$h: files differ"; }
  n=$((n + 1))
done
# natively the large loads were mapped: big.bin is pinned, mid.bin (only read) is not
d=$OUT/pin
tree "$d"
CLEVER_ROOT=$d "$OUT/mapinto" pin | tail -n 2 > "$OUT/pin.out"
printf 'pin big 0\npin mid 1\n' | cmp -s - "$OUT/pin.out" || { cat "$OUT/pin.out"; fail "native: the large loads were not mapped"; }
if command -v strace > /dev/null && strace -f -o /dev/null true 2> /dev/null; then
  CLEVER_ROOT=$d strace -f -e trace=mmap -o "$OUT/strace" "$OUT/mapinto" > /dev/null
  [ "$(grep -c 'MAP_PRIVATE|MAP_FIXED, [0-9]*, 0)' "$OUT/strace")" = 2 ] || fail "native: not two file mappings"
fi
"$CLEVER" trust tests/io/mapinto.clvr --no-env > "$OUT/trust.c"
grep -q 'mapped files .*uses of Fs.mapInto' "$OUT/trust.c" || fail "the trust report does not name the pinned files"
echo "io mapinto: $n hosts agree ($hosts); natively mapped and pinned"
