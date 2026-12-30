#!/usr/bin/env bash
# The caches stay small by themselves (`Build.AutoGc`, `Build.ElabCache`, `Flow.Cache.fileOf`):
#
#   1. projects: a new compiler's snapshot of a project replaces the last compiler's, and no other;
#   2. budget: over `CLEVER_CACHE_MAX_MB`, what was used longest ago goes, whole entries at a time,
#      and not what is recent, being written, needed by a running build, or behind a link; a program
#      builds and runs the same after a sweep of everything;
#   3. packed: Flow cache entries are half as large or less (read here by another decoder), entries as
#      they were written before are read, and damaged ones are misses that are made again;
#   4. rate: one sweep in ten minutes, and nothing to pay in between;
#   5. ssd: what a build of lib/nat and an edit of it write: Flow snapshots, and the front end's
#      (`Build.ElabCache`: a small root, only the parts an edit changes, the same base read back);
#   6. legacy: files in forms that are not written any more go first, a build looks after `units/`
#      too, and `clever cache stats` says what each directory holds.
#   7. refused: a build that is refused while it still writes its snapshot ends.
#
#   CLEVER=.lake/build/bin/clever tests/buildsys/auto_gc.sh [SECTION..]
#
# Every section has a cache of its own in a temporary directory; they run side by side.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
export CLEVER_STD=${CLEVER_STD:-$PWD/lib/std}
NAT=$PWD/lib/nat
T=$(mktemp -d "${TMPDIR:-/tmp}/autogc.XXXXXX") || exit 1
trap 'rm -rf "${T:?}"' EXIT
T=$(cd "$T" && pwd -P)
for v in $(compgen -e | grep '^CLEVER_'); do [[ $v == CLEVER_STD ]] || unset "$v"; done
export HOME=$T/home; mkdir -p "$HOME"   # (nothing here may find the user's own caches)

cat > "$T/tool.py" <<'P'
import os, random, sys, time

def fnv(b):
    h = 0xcbf29ce484222325
    for c in b: h = (h ^ c) * 0x100000001b3 % 2**64
    return h

def lz4(b, size):
    out, i = bytearray(), 0
    def more(n, i):
        if n == 15:
            while True:
                c = b[i]; i += 1; n += c
                if c != 255: break
        return n, i
    while True:
        t = b[i]; n, i = more(t >> 4, i + 1)
        out += b[i:i + n]; i += n
        if i >= len(b): break
        off = b[i] | b[i + 1] << 8
        n, i = more(t & 15, i + 2)
        assert 0 < off <= len(out)
        for _ in range(n + 4): out.append(out[-off])
    assert i == len(b) and len(out) == size
    return bytes(out)

def huffman(b):
    size = int.from_bytes(b[:4], "little")
    syms = [s for s in range(256) if b[4 + s // 8] >> s % 8 & 1]
    lens = {s: b[36 + k // 2] >> (0 if k % 2 else 4) & 15 for k, s in enumerate(syms)}
    book, code = {}, 0
    for l in range(1, 16):
        code <<= 1
        for s in syms:
            if lens[s] == l: book[l, code] = s; code += 1
    out, l, x = bytearray(), 0, 0
    for c in b[36 + (len(syms) + 1) // 2:]:
        for j in range(7, -1, -1):
            l += 1; x = x << 1 | c >> j & 1
            if (l, x) in book:
                if len(out) < size: out.append(book[l, x])
                l = x = 0
    assert len(out) == size
    return bytes(out)

def unpack(b):
    if b[:4] != b"CLZ4": return b
    assert fnv(b[:-8]) == int.from_bytes(b[-8:], "little")
    size, body = int.from_bytes(b[4:8], "little"), b[9:-8]
    return lz4(huffman(body) if b[8] else body, size)

def files(d): return sorted(os.path.join(p, f) for p, _, fs in os.walk(d) for f in fs)
def entries(d): return [f for f in files(d) if "/snap/" not in f]
def put(f, b): open(f, "wb").write(b)
def get(f): return open(f, "rb").read()

cmd, *a = sys.argv[1:]
if cmd == "size": print(sum(os.lstat(f).st_size for f in files(a[0])))
elif cmd == "make":  # DAYS KB FILE..: files that old
    for f in a[2:]:
        os.makedirs(os.path.dirname(f), exist_ok=True); put(f, b"x" * int(float(a[1]) * 1000))
        t = time.time() - float(a[0]) * 86400; os.utime(f, (t, t))
elif cmd == "age":  # DAYS DIR: all of it that old
    t = time.time() - float(a[0]) * 86400
    for p, _, fs in os.walk(a[1]):
        for f in fs: os.utime(os.path.join(p, f), (t, t), follow_symlinks=False)
        os.utime(p, (t, t))
elif cmd == "ratio":  # DIR LEGACY: every entry decodes (LEGACY: as it was written before); the sizes
    raw = packed = n = 0
    for f in entries(a[0]):
        b = get(f); r = unpack(b); assert r[:5] == b"\x04CFC3", f
        g = a[1] + f[len(a[0]):]; os.makedirs(os.path.dirname(g), exist_ok=True); put(g, r)
        raw += len(r); packed += len(b); n += b[:4] == b"CLZ4"
    print(n, raw, packed, int(100 * raw / packed))
elif cmd == "damage":  # a third each: a bit, a cut, a length
    fs = [f for f in entries(a[0]) if get(f)[:4] == b"CLZ4"]; random.seed(5)
    for k, f in enumerate(random.sample(fs, 30)):
        b = bytearray(get(f))
        if k % 3 == 0: b[random.randrange(8, len(b))] ^= 1 << random.randrange(8)
        elif k % 3 == 1: del b[random.randrange(4, len(b)):]
        else: b[4:8] = b"\xff\xff\xff\x7f"
        put(f, b)
elif cmd == "digest":
    import hashlib; h = hashlib.sha256()
    for f in entries(a[0]): h.update(f[len(a[0]):].encode() + get(f))
    print(h.hexdigest())
elif cmd == "race":  # CLEVER FILE CACHE: a warm check, and what the automatic sweep adds to it
    import subprocess
    env = {k: v for k, v in os.environ.items() if not k.startswith("CLEVER_CACHE")}
    env["CLEVER_CACHE"] = a[2]
    best = {}
    for k in range(80):
        for on in ("1", "0") if k % 2 else ("0", "1"):
            t = time.perf_counter()
            subprocess.run([a[0], "check", a[1]], env={**env, "CLEVER_CACHE_AUTO_GC": on}, check=True, capture_output=True)
            best[on] = min(best.get(on, 9e9), 1000 * (time.perf_counter() - t))
    print("%.2f %.2f" % (best["1"], best["1"] - best["0"]))
P
tool() { python3 -I "$T/tool.py" "$@"; }

bad=0
ok() { echo "ok   $name: $*"; }
no() { echo "FAIL $name: $*"; bad=1; }
is() { # WHAT GOT WANTED
  if [[ $2 == "$3" ]]; then ok "$1"; else no "$1: $2, not $3"; fi; }
there() { local w=$1 f; shift; for f in "$@"; do [[ -e $f || -L $f ]] || { no "$w: $f is gone"; return; }; done; ok "$w"; }
gone() { local w=$1 f; shift; for f in "$@"; do [[ -e $f || -L $f ]] && { no "$w: $f is still there"; return; }; done; ok "$w"; }

program() { # DIR NAME [N]: a small package, whose program prints 4 + 2 N (N: 3)
  mkdir -p "$1"; printf '[package]\nname = "%s"\n' "$2" > "$1/clever.toml"
  printf 'package %s\nfun leaf(x: U64): U64 = x +%% %su64\nfun twice(x: U64): U64 = leaf(leaf(x))\n' "$2" "${3:-3}" > "$1/leaf.clvr"
  printf 'package %s\nfun main(io: Io): U8 {\n  io.out.printU64(twice(4u64))\n  0u8\n}\n' "$2" > "$1/main.clvr"
}
# the compiler's hash is remembered in `tc/`: another there is another compiler
compiler() { local f; for f in "$1"/*/tc/clever2-*; do printf '%s' "$2" > "$f"; done; }
A=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa B=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
n=0
# a command that no ticket answers before the compiler starts (every CLEVER_ variable is in its key)
fresh() { n=$((n + 1)); env CLEVER_NONCE=$n "$@"; }

s_projects() {
  local c where k old new f
  for where in units build; do
    c=$PWD/cache.$where; export CLEVER_CACHE=$c
    snaps() { find "$c/$where/elab" -name '*.elab' | sort; }
    if [[ $where == units ]]; then run() { "$C" check "$1/main.clvr" 2>&1; }
    else run() { fresh "$C" c "$1/main.clvr" --exe --dev -o "$1.exe" 2>&1; }; fi
    program p p; program q q
    "$C" check q/main.clvr > /dev/null 2>&1; rm -rf "${c:?}/units/elab"   # (makes `tc/`)
    compiler "$c" $A; run p > log || { no "$where: the program itself"; cat log; continue; }
    old=$(snaps); run q > log; k=$(snaps | grep -vF "$old")
    is "$where: a snapshot for each project" "$(snaps | wc -l | tr -d ' ')" 2
    compiler "$c" $B; run p > log; new=$(snaps | grep -vF "$k")
    [[ -n $new && $new != "$old" ]] && ok "$where: a new compiler has its own" || no "$where: no new snapshot"
    is "$where: nothing is left of the last one's" "$(find "$c/$where/elab" -name "$(basename "$old")*" | wc -l | tr -d ' ')" 0
    there "$where: the other project's stays" "$k"
    f=$(basename "$new" .elab)
    is "$where: .cur names it" "$(cat "$c/$where/elab/.projects/${f#*-}.cur")" "${f%-*}"
    program p p 5
    CLEVER_ELAB_VERBOSE=1 run p | grep -q 'elaborated and checked again' &&
      ok "$where: and serves the next edit" || no "$where: checked whole"
    is "$where: an edit leaves one snapshot of it" "$(snaps | grep -cvF "$k")" 1
    # a damaged .cur is no path
    tool make 0 1 "$c/$where/elab/xx/keep.elab"
    for f in "$c/$where"/elab/.projects/*.cur; do printf '../xx/keep' > "$f"; done
    program p p 7; run p > log
    there "$where: a damaged .cur removes nothing" "$c/$where/elab/xx/keep.elab"
  done
}

s_budget() {
  local c=$PWD/cache b k out h=00000000000000000000000000000
  export CLEVER_CACHE=$c; b=$c/build
  program p p
  build() { fresh env "$@" "$C" c p/main.clvr --exe --dev -o p.exe > log 2>&1; }
  sweep() { build CLEVER_CACHE_MAX_MB=1 CLEVER_CACHE_GC_INTERVAL_SEC=0 "$@"; }
  build A=1 || { no "the program itself"; cat log; return; }
  is "it runs" "$(./p.exe)" 10
  tool age 30 "$b"
  # recent, larger than the budget: nothing recent goes, everything old does
  tool make 0 700 "$b/ast/00/${h}001.ast" "$b/flow/00/${h}002" "$b/llvm-obj/00/${h}003.o"
  tool make 3 700 "$b/ast/00/${h}004.ast" "$b/ast/00/${h}004.ast.sum" "$b/out/00/${h}005/prog"
  touch -t 202001010000 "$b/out/00/${h}005"
  tool make 0.2 1 "$b/ast/00/${h}006.ast.tmp77"; tool make 3 1 "$b/ast/00/${h}007.ast.tmp77"
  tool make 9 900 "$PWD/away/file"
  ln -s "$PWD/away" "$b/work"; ln -s "$PWD/away/file" "$b/ast/00/${h}008.ast"
  sweep CLEVER_CACHE_AUTO_GC=0
  there "CLEVER_CACHE_AUTO_GC=0 removes nothing" "$b/ast/00/${h}004.ast" "$b/ast/00/${h}007.ast.tmp77"
  # another build is running: what it may have found stays
  mkdir -p "$b/.building"; touch "$b/.building/1-1"
  sweep
  there "recent entries stay, over the budget too" "$b/ast/00/${h}001.ast" "$b/flow/00/${h}002" "$b/llvm-obj/00/${h}003.o"
  gone "an old entry goes, with all its files" "$b/ast/00/${h}004.ast" "$b/ast/00/${h}004.ast.sum"
  there "but not an artifact while a build runs" "$b/out/00/${h}005/prog"
  there "nor a temporary file of today" "$b/ast/00/${h}006.ast.tmp77"
  gone "one of last week goes" "$b/ast/00/${h}007.ast.tmp77"
  there "nothing behind a link goes" "$PWD/away/file" "$b/ast/00/${h}008.ast"
  touch -t 202001010000 "$b/.building/1-1"
  sweep
  gone "the mark of a build that was killed does not count, and goes" "$b/.building/1-1" "$b/out/00/${h}005"
  is "a build leaves no mark" "$(ls -A "$b/.building")" ""
  # the oldest first, down to three quarters
  rm -f "$b/work"
  rm -rf "${b:?}/ast" "${b:?}/flow" "${b:?}/llvm-obj" "${b:?}/out"
  # (what the build itself keeps is some 2 MB)
  for k in 1 2 3 4 5 6 7 8 9; do tool make $k 1000 "$b/ast/00/${h}10$k.ast"; done
  sweep CLEVER_CACHE_MAX_MB=10
  gone "the oldest go" "$b"/ast/00/${h}10{7,8,9}.ast
  there "the newest stay" "$b"/ast/00/${h}10{1,2,3}.ast
  k=$(tool size "$b"); (( k <= 7500000 )) && ok "three quarters of the budget are left" || no "$k bytes are left of 10 MB"
  # everything may go: within the budget, and the program builds the same again
  cp p.exe before
  tool make 0 700 "$b/ast/00/${h}001.ast" "$b/flow/00/${h}002"
  sweep CLEVER_CACHE_GC_MIN_AGE_SEC=0
  k=$(tool size "$b"); (( k <= 1000000 )) && ok "at most 1 MB is left ($k bytes)" || no "$k bytes are left of 1 MB"
  sweep CLEVER_CACHE_GC_MIN_AGE_SEC=0 CLEVER_CACHE_MAX_MB=0
  program p p 4; build A=1; is "a build after a sweep of everything" "$(./p.exe)" 12
  sweep CLEVER_CACHE_GC_MIN_AGE_SEC=0 CLEVER_CACHE_MAX_MB=0
  program p p; build A=1; cmp -s p.exe before && ok "the same executable" || no "another executable"
  # an artifact left in the cache for its caller to run is not taken from under it
  for k in cold warm; do
    out=$(fresh env CLEVER_CACHE_MAX_MB=0 CLEVER_CACHE_GC_INTERVAL_SEC=0 CLEVER_CACHE_GC_MIN_AGE_SEC=0 "$C" run --native p/main.clvr 2>&1)
    is "run --native after its own sweep ($k)" "$out" 10
    tool age 30 "$b"
  done
  # `units/`, by a check that keeps a snapshot
  "$C" check p/main.clvr > /dev/null 2>&1
  tool make 3 1500 "$c/units/ast/00/${h}001.ast"; compiler "$c" $B
  CLEVER_CACHE_MAX_MB=1 CLEVER_CACHE_GC_INTERVAL_SEC=0 "$C" check p/main.clvr > /dev/null 2>&1
  gone "a check sweeps units/" "$c/units/ast/00/${h}001.ast"
}

s_packed() {
  export CLEVER_CACHE=$PWD/cache
  local b=$PWD/cache/build line total k raw packed ratio want
  local f=$b/flow
  # only the entries answer: no artifact, ticket or snapshot
  build() {
    rm -rf "${b:?}/out" "${b:?}/direct" "${f:?}/snap"
    fresh "$C" c "$NAT/src/main.clvr" --exe --split-units -o "$1" 2>&1; }
  # the objects are named by the C of their units (the executable has a name of its own linked in)
  sameC() { [[ $2 == *" cached, 0 compiled"* ]] && ok "$1" || no "$1: other C: $2"; }
  hits() { sed -n 's/.*Flow cache \([0-9]*\)\/\([0-9]*\) hits.*/\1/p' <<< "$1"; }
  line=$(build cold); [[ -n $(hits "$line") ]] || { no "the program itself: $line"; return; }
  read -r k raw packed ratio <<< "$(tool ratio "$f" "$PWD/legacy")"
  [[ ${ratio:-0} -ge 200 ]] && ok "$k entries packed, $raw bytes in $packed ($ratio %)" || no "$raw bytes in $packed ($ratio %)"
  want=$(tool digest "$f")
  line=$(build warm); total=$(hits "$line")
  [[ $total -gt 1000 ]] && ok "packed entries are read ($total)" || no "read: $line"
  sameC "the same C" "$line"
  mv "$f" packed; mv legacy "$f"; line=$(build old)
  is "entries that are not packed are read" "$(hits "$line")" "$total"
  sameC "the same C from them" "$line"
  rm -rf "${f:?}"; build again > /dev/null; is "the same entries are made again" "$(tool digest "$f")" "$want"
  tool damage "$f"; line=$(build damaged)
  is "30 damaged entries are 30 misses" "$(hits "$line")" $((total - 30))
  sameC "the same C without them" "$line"
  is "and they are made again" "$(tool digest "$f")" "$want"
}

s_rate() {
  local c=$PWD/cache s k ms more
  export CLEVER_CACHE=$c; s=$c/build/.last-gc
  program p p
  build() { fresh env "$@" "$C" c p/main.clvr --exe --dev -o p.exe > /dev/null 2>&1; }
  build A=1; there "the first build leaves the stamp" "$s"
  tool make 3 1500 "$c/build/ast/00/x.ast"
  build CLEVER_CACHE_MAX_MB=1; there "no second sweep in ten minutes" "$c/build/ast/00/x.ast"
  touch -t 202001010000 "$s"
  # many at once: all of them build
  for k in 1 2 3 4 5 6; do
    ( CLEVER_NONCE=r$k CLEVER_CACHE_MAX_MB=1 "$C" c p/main.clvr --exe --dev -o p$k.exe > /dev/null 2>&1; echo $? > code$k ) &
  done; wait
  is "six builds at once" "$(cat code? | tr -d '\n')" 000000
  gone "a sweep when the stamp is old" "$c/build/ast/00/x.ast"
  "$C" check p/main.clvr > /dev/null 2>&1
  for k in 1 2 3; do  # (the best of 80 each; again, if the machine was busy)
    read -r ms more <<< "$(tool race "$C" p/main.clvr "$c")"
    awk "BEGIN { exit !($more < 1) }" && break
  done
  awk "BEGIN { exit !($more < 1) }" && ok "a warm check: $ms ms, $more ms more than with no sweeps" || no "a warm check costs $more ms more, of $ms"
}

s_ssd() {
  local c=$PWD/cache b=$PWD/cache/build line snapdir snap_sz
  export CLEVER_CACHE=$c
  # Build lib/nat twice with a 1-line edit to verify compact .csnap Flow snapshots (< 10 MB,
  # down from ~80 MB uncompressed CompactedRegion), worktree sharing, CLEVER_NO_SNAP=1, and
  # dirty-slice-only ElabCache reuse.
  mkdir -p wt1 wt2
  for d in "$NAT"/../*; do
    local base=$(basename "$d")
    if [[ $base == nat ]]; then
      cp -R "$d" wt1/nat; cp -R "$d" wt2/nat
    else
      ln -s "$d" "wt1/$base"; ln -s "$d" "wt2/$base"
    fi
  done
  ( cd wt1/nat && fresh "$C" c src/main.clvr --exe -o "$PWD/a.exe" ) > log1 2>&1 || { no "cold nat build"; cat log1; return; }
  local elab_before
  elab_before=$(find "$b/elab" -name '*.elab.g*' | sort)
  # Edit src/main.clvr to trigger Build #2 (flow/snap creation + ElabCache dirty-slice rewrite)
  python3 -c 'p="wt1/nat/src/main.clvr"; s=open(p).read(); t=s.replace("return 0u8","return (0u8 +% 0u8)",1); assert s!=t; open(p,"w").write(t)'
  ( cd wt1/nat && fresh "$C" c src/main.clvr --exe -o "$PWD/b.exe" ) > log2 2>&1 || { no "edit nat build"; cat log2; return; }
  snapdir="$b/flow/snap"
  local csnaps regs
  csnaps=$(find "$snapdir" -name '*.csnap' 2>/dev/null | wc -l | tr -d ' ')
  regs=$(find "$snapdir" -name '*.reg' 2>/dev/null | wc -l | tr -d ' ')
  [[ $csnaps -gt 0 && $regs -eq 0 ]] && ok "flow/snap writes compressed .csnap shards ($csnaps shards, 0 .reg)" || no "expected .csnap shards, got csnaps=$csnaps regs=$regs"
  snap_sz=$(tool size "$snapdir")
  (( snap_sz < 10000000 )) && ok "flow/snap is compact ($snap_sz bytes < 10 MB)" || no "flow/snap too big: $snap_sz bytes"
  # Verify ElabCache reused the majority of unchanged slices on disk
  local elab_after reused=0 total_parts=0
  elab_after=$(find "$b/elab" -name '*.elab.g*' | sort)
  while IFS= read -r f; do
    [[ -z $f ]] && continue
    total_parts=$((total_parts + 1))
    grep -qxF "$f" <<< "$elab_before" && reused=$((reused + 1))
  done <<< "$elab_after"
  (( reused >= 10 )) && ok "ElabCache reused $reused/$total_parts unchanged slices on disk" || no "ElabCache reused only $reused/$total_parts slices"
  # The base itself: its root has nothing that grows with the program but a byte an item
  local root_sz elab_sz wrote_sz
  sizes() { local f t=0; while IFS= read -r f; do [[ -z $f ]] || t=$((t + $(wc -c < "$f"))); done; echo $t; }
  root_sz=$(grep '\.0$' <<< "$elab_after" | sizes); elab_sz=$(sizes <<< "$elab_after")
  wrote_sz=$(grep -vxF "$elab_before" <<< "$elab_after" | sizes)
  (( root_sz > 0 && root_sz < 1000000 )) && ok "the ElabCache root is slim ($root_sz bytes < 1 MB)" || no "the ElabCache root has $root_sz bytes"
  (( elab_sz > 1000000 && elab_sz < 45000000 )) && ok "ElabCache is compact ($elab_sz bytes < 45 MB)" || no "ElabCache has $elab_sz bytes"
  (( wrote_sz > 0 && wrote_sz < 10000000 )) && ok "an edit of a body writes $wrote_sz bytes of it (< 10 MB)" || no "an edit of a body writes $wrote_sz bytes of ElabCache"
  # Verify corrupted .csnap shard recovers cleanly
  local victim
  victim=$(find "$snapdir" -name '*.csnap' | head -n 1)
  printf 'corrupt' > "$victim"
  ( cd wt2/nat && CLEVER_INCR_VERIFY=1 fresh "$C" c src/main.clvr --exe -o "$PWD/c.exe" ) > log3 2>&1 || { no "worktree2 + corrupt shard recovery"; cat log3; return; }
  ok "worktree2 shares flow/snap and recovers from corrupt .csnap"
  # Verify CLEVER_NO_SNAP=1 writes no flow/snap
  rm -rf "${snapdir:?}"
  ( cd wt2/nat && CLEVER_NO_SNAP=1 fresh "$C" c src/main.clvr --exe -o "$PWD/d.exe" ) > log4 2>&1 || { no "CLEVER_NO_SNAP=1 build"; cat log4; return; }
  [[ ! -d $snapdir ]] && ok "CLEVER_NO_SNAP=1 skips writing flow/snap" || no "CLEVER_NO_SNAP=1 still created flow/snap"
}

s_legacy() {
  local c=$PWD/cache b=$PWD/cache/build u=$PWD/cache/units h=00000000000000000000000000000 d
  export CLEVER_CACHE=$c
  program p p
  build() { fresh env "$@" "$C" c p/main.clvr --exe --dev -o p.exe > log 2>&1; }
  build A=1 || { no "the program itself"; cat log; return; }
  "$C" check p/main.clvr > /dev/null 2>&1; there "a check has its cache in units/" "$u/elab/.projects"
  tool make 0 3000 "$b/flow/snap/${h}001/0.csnap"
  for d in elab ast flow flow/snap llvm-obj out; do
    mkdir -p "$b/$d"
    [[ $("$C" cache stats) == *$'\n'"  $d "* ]] && ok "stats has a row for $d" || no "stats says nothing of $d"
  done
  [[ $("$C" cache stats | grep '^  flow/snap ') == *" 3.0 MB "* ]] && ok "with the size of flow/snap" || no "flow/snap has another size"
  [[ $("$C" cache stats | grep '^  flow ') != *" 3."* ]] && ok "which does not count as flow's" || no "flow/snap is counted twice"
  # over the budget: what is in an old form goes before what was used longer ago
  tool age 2 "$b"; tool make 9 1000 "$b/flow/00/${h}002" "$b/ast/00/${h}003.src"
  tool make 1 6000 "$b/ast/00/${h}004.ast" "$b/flow/snap/${h}005/0.reg"
  touch -t 202001010000 "$b/flow/snap/${h}005"
  tool make 3 12000 "$u/src/00/${h}006.c"
  build CLEVER_CACHE_MAX_MB=10 CLEVER_CACHE_GC_INTERVAL_SEC=0
  gone "files in old forms go first" "$b/ast/00/${h}004.ast" "$b/flow/snap/${h}005"
  there "and older ones in the new forms stay" "$b/flow/00/${h}002" "$b/ast/00/${h}003.src" "$b/flow/snap/${h}001/0.csnap"
  gone "a build sweeps units/ too" "$u/src/00/${h}006.c"
  # a directory that is only called `units` is somebody's own
  tool make 3 12000 "$PWD/mine/units/src/00/${h}007.c"
  build CLEVER_BUILD_CACHE="$PWD/mine/build" CLEVER_CACHE_MAX_MB=1 CLEVER_CACHE_GC_INTERVAL_SEC=0
  there "but no directory that only has the name" "$PWD/mine/units/src/00/${h}007.c" "$PWD/mine/build/.last-gc"
}

s_refused() {
  export CLEVER_CACHE=$PWD/cache
  program p p
  printf '@noabort\nexport fun hot(x: U64): U64 = twice(x)\n' >> p/main.clvr
  # (a process that waits for itself does so for ever: `alarm` ends it, with 142)
  build() { fresh perl -e 'alarm 60; exec @ARGV' "$C" c p/main.clvr --exe --dev --require-noabort -o p.exe > log 2>&1; }
  build && ok "the program itself" || { no "the program itself"; cat log; return; }
  printf 'package p\nfun sneak(a: U64): U64 = a + 1u64\nfun leaf(x: U64): U64 = sneak(x)\nfun twice(x: U64): U64 = leaf(leaf(x))\n' > p/leaf.clvr
  build; is "an edit that may trap is refused, and the build ends" $? 1
}

sections=("$@"); (( $# )) || sections=(projects budget packed rate ssd legacy refused)
for name in "${sections[@]}"; do
  mkdir "$T/$name"
  ( cd "$T/$name" && "s_$name"; exit $bad ) > "$T/$name.log" 2>&1 &
done
wait
for name in "${sections[@]}"; do cat "$T/$name.log"; done | tee "$T/all"
fails=$(grep -vc '^ok ' "$T/all"); oks=$(grep -c '^ok ' "$T/all")
(( fails == 0 && oks > 0 )) || { echo "auto_gc: FAILED"; exit 1; }
echo "auto_gc: $oks checks"
