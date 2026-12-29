#!/usr/bin/env python3
"""The incremental cache of `cleverc exe --cache DIR`: exe_incr_cache.py COMPILER [LEVEL ..], from
the repository root. After every edit the image must be that of a clean build, byte for byte, and
the program must print what the edited source says. A small edit must leave > 90% of the functions
alone. Levels -O0, --dev and -O2 on the host; -O2 for the Linux targets, images only."""
import concurrent.futures, os, pathlib, platform, re, shutil, subprocess, sys
C = os.path.abspath(sys.argv[1])
W = pathlib.Path(f"lib/cleverc/out/incr-{os.getpid()}")
HOST = sys.platform == "darwin" and platform.machine() == "arm64"

SHAPE = '''package shop
const SCALE: U64 = 7
data Item(val id: U64, val price: U32, val count: U16)
data Total(val sum: U64, val seen: U64)
value class Small(val v: U64) requires v < 1000
trait Priced { fun cost(&this): U64 }
data Flat(val c: U64)
data Bulk(val c: U64, val n: U64)
impl Priced for Flat { fun cost(&this): U64 = this.c }
impl Priced for Bulk { fun cost(&this): U64 = this.c *% this.n }
enum Kind { Plain, Heavy }
'''
CALC = '''package shop
inline fun scaled(x: U64): U64 = x *% SCALE
inline fun twice(x: U64): U64 = scaled(x) +% scaled(x)
fun small(x: U64): U64 = x ^ 21
fun leaf(x: U64): U64 {
  var h = x
  for (i in 0u64 until 5u64) { h = (h *% 31) ^ (h >> 7) }
  // too long to inline
  for (i in 0u64 until x % 9) { h = (h *% 33) ^ (h >> 3); h = (h *% 35) ^ (h >> 11); h = (h *% 37) ^ (h >> 13); h = (h *% 39) ^ (h >> 17) }
  for (i in 0u64 until x % 5) { h = (h *% 43) ^ (h >> 3); h = (h *% 45) ^ (h >> 11); h = (h *% 47) ^ (h >> 13); h = (h *% 49) ^ (h >> 17) }
  h
}
fun mix(a: U64, b: U64): U64 = leaf(a) +% (b << 3)
fun itemCost(i: &Item): U64 = i.price.toU64() *% i.count.toU64() +% i.id
fun <T: Priced> costTwice(x: &T): U64 = x.cost() +% x.cost()
fun weight(k: Kind): U64 = when (k) { Kind.Heavy -> 50u64  else -> 1u64 }
partial fun down(n: U64): U64 = if (n == 0) 1u64 else n
partial fun up(n: U64): U64 = down(n / 2) +% 1
fun sameA(n: U64): U64 = leaf(n) *% 9
fun sameB(n: U64): U64 = leaf(n) *% 10
fun checked(x: U64): U64 = Small(x).v +% 1
fun text(n: U64): String = "n=${n}"
'''
MAIN = '''package shop
partial fun main(io: Io) {
  val items = [Item(1, 10, 2), Item(2, 20, 3), Item(3, 30, 4)]
  var t = Total(0, 0)
  for (k in 0u64 until 3u64) { t.sum += itemCost(items[k]); t.seen += 1 }
  io.out.println("items ${t.sum} ${t.seen}".utf8)
  io.out.println("calc ${twice(5)} ${small(4)} ${mix(3, 4)} ${checked(6)}".utf8)
  io.out.println("cost ${costTwice(Flat(4))} ${costTwice(Bulk(4, 5))}".utf8)
  io.out.println("kind ${weight(Kind.Plain)} ${weight(Kind.Heavy)} ${up(9)}".utf8)
  io.out.println("same ${sameA(2)} ${sameB(2)}".utf8)
  io.out.println(text(8).utf8)
  io.out.println("many ${many(3)}".utf8)
}
'''
N = 160
MANY = "package shop\n" + "".join(
    f"fun many{k}(x: U64): U64 = {'leaf(x)' if k % 3 else 'small(x)'} *% {2 * k + 3} +% {'scaled(x)' if k % 40 == 0 else 'x'}\n" for k in range(N)
) + "fun many(x: U64): U64 {\n  var h = x\n" + "".join(f"  h = h ^ many{k}(h)\n" for k in range(N)) + "  h\n}\n"
FILES = {"shape.clvr": SHAPE, "calc.clvr": CALC, "main.clvr": MAIN, "many.clvr": MANY}

# name, file, old text, new text, least share of functions whose key must still hold
EDITS = [
    ("function body", "calc.clvr", "h >> 7", "h >> 9", .9),
    ("inline fun body", "calc.clvr", "x *% SCALE", "(x +% 1) *% SCALE", .9),
    ("signature", "calc.clvr", "fun mix(a: U64, b: U64): U64 = leaf(a) +% (b << 3)",
     "fun mix(b: U64, a: U64, c: U64 = 2): U64 = leaf(a) +% (b << 3) +% c", .9),
    ("data layout", "shape.clvr", "val id: U64, val price: U32, val count: U16", "val id: U64, val price: U64, val count: U32", .9),
    ("const", "shape.clvr", "SCALE: U64 = 7", "SCALE: U64 = 11", .9),
    ("back to the original", None, None, None, .9),
    ("inlined small function", "calc.clvr", "x ^ 21", "x ^ 22", .6),
    ("requires", "shape.clvr", "v < 1000", "v < 10", .9),
    ("trait impl", "shape.clvr", "this.c *% this.n", "this.c +% this.n", .9),
    ("enum case added", "shape.clvr", "Plain, Heavy", "None, Plain, Heavy", .9),
    ("recursion appears", "calc.clvr", "if (n == 0) 1u64 else n", "if (n == 0) 1u64 else up(n - 1)", .9),
    ("recursion goes", "calc.clvr", "up(n - 1)", "n - 1", .9),
    ("two functions become equal", "calc.clvr", "leaf(n) *% 10", "leaf(n) *% 9", .9),
    ("and differ again", "calc.clvr", "sameB(n: U64): U64 = leaf(n) *% 9", "sameB(n: U64): U64 = leaf(n) *% 12", .9),
    ("grows past the inline limit", "calc.clvr", "= x ^ 22", "{\n  var h = x\n" + "".join(f"  h = (h *% {k}) ^ (h >> {k % 9 + 1})\n" for k in range(3, 70)) + "  h\n}", .6),
    ("128-bit appears", "calc.clvr", '"n=${n}"', '"n=${(n.toU128() *% 0xFFFFFFFFFFFFFFFFu128 / 7u128).truncU64()}"', .9),
    ("literals renumbered", "main.clvr", 'io.out.println("items', 'io.out.println(b"a first line")\n  io.out.println("items', .9),
    ("function gone", "main.clvr", '  io.out.println("kind ${weight(Kind.Plain)} ${weight(Kind.Heavy)} ${up(9)}".utf8)\n', "", .9),
    ("lines shift", "calc.clvr", "package shop\n", "package shop\n// a comment\n\n\n", 1),
    ("back to the original", None, None, None, .6),
]

def exe(out, src, flags, cache=None):
    cmd = [C, "exe", str(src / "main.clvr"), "-o", str(out), "--toolchain", ".", "--time", *flags]
    if cache: cmd += ["--cache", str(cache)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode: raise AssertionError(f"exit {r.returncode}: {r.stderr[:160]}")
    return r.stderr

def stats(text):
    m = re.search(r"\[incr\] funcs=(\d+) hits=(\d+) reused=(\d+) compiled=(\d+)", text)
    return [int(x) for x in m.groups()] if m else None

def lane(level, target):
    name = f"{level} {target or 'host'}"
    d = W / name.replace(" ", "")
    src = d / "p"
    src.mkdir(parents=True)
    (src / "clever.toml").write_text('[package]\nname = "shop"\n')
    flags = [level] + (["--platform", target] if target else []) + ["--rt-cache", str(d / "rt")]
    now = dict(FILES)
    lines, bad = [], 0
    outputs = {}
    def write():
        for f, t in now.items():
            if not (src / f).exists() or (src / f).read_text() != t: (src / f).write_text(t)
    def step(why, least, cache=d / "c"):
        nonlocal bad
        try:
            write()
            text = exe(d / "a", src, flags, cache)
            exe(d / "b", src, flags)
            a, b = (d / "a").read_bytes(), (d / "b").read_bytes()
            if a != b: raise AssertionError(f"not the clean image: {len(a)} and {len(b)} bytes")
            s = stats(text)
            if s is None: raise AssertionError("no [incr] line")
            if s[1] < least * s[0]: raise AssertionError(f"hits {s[1]} of {s[0]}")
            if not target and HOST:
                outputs[why] = subprocess.run([str(d / "a")], capture_output=True, text=True, timeout=20).stdout
            lines.append(f"ok  {name}: {why}: {s[1]} of {s[0]} functions unchanged, {s[3]} compiled")
        except AssertionError as e:
            bad += 1
            lines.append(f"BAD {name}: {why}: {e}")
    step("cold", 0)
    if bad: return lines, bad
    for why, f, old, new, least in EDITS:
        if f is None: now = dict(FILES)
        else:
            assert old in now[f], (why, old)
            now[f] = now[f].replace(old, new, 1)
        step(why, least)
    if outputs:
        # what the edits must show, against a cache that serves old code to both builds alike
        seen = [outputs["cold"], *(outputs.get(w) for w in ("function body", "inline fun body", "signature", "data layout", "const"))]
        want = "items 206 3" if "items 206 3" in seen[0] else None
        for k, w in ((1, "function body"), (2, "inline fun body"), (3, "signature"), (5, "const")):
            if seen[k] == seen[k - 1]: bad += 1; lines.append(f"BAD {name}: {w}: the output did not change")
        if outputs["back to the original"] != outputs["cold"] or want is None: bad += 1; lines.append(f"BAD {name}: output of the original\n{seen[0]}")
    # a damaged or foreign pack is no pack
    for p in (d / "c").glob("incr-*"):
        good = p.read_bytes()
        now["calc.clvr"] = CALC.replace("h >> 7", "h >> 5")
        p.write_bytes(good[:len(good) // 2]); step("pack cut short", 0)
        now["calc.clvr"] = CALC.replace("h >> 7", "h >> 6")
        good = bytearray(p.read_bytes()); good[len(good) // 2] ^= 1; p.write_bytes(good); step("a bit of the pack flipped", 0)
        now["calc.clvr"] = CALC
        p.write_bytes(b""); step("pack empty", 0)
    # an error leaves the cache usable
    now["calc.clvr"] = CALC.replace("h >> 7", "h >> nothing")
    write()
    r = subprocess.run([C, "exe", str(src / "main.clvr"), "-o", str(d / "a"), "--toolchain", ".", *flags, "--cache", str(d / "c")], capture_output=True)
    if r.returncode != 1: bad += 1; lines.append(f"BAD {name}: a wrong program: exit {r.returncode}")
    now["calc.clvr"] = CALC.replace("h >> 7", "h >> 4")
    step("after an error", .9)
    return lines, bad

LANES = [(x, None) for x in ("-O0", "--dev", "-O2")] + [("-O2", "linux-x86_64"), ("-O2", "linux-arm64")]
if len(sys.argv) > 2: LANES = [x for x in LANES if x[0] in sys.argv[2:]]
shutil.rmtree(W, ignore_errors=True)
total = 0
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for lines, bad in pool.map(lambda x: lane(*x), LANES):
        print("\n".join(lines), flush=True)
        total += bad
print(f"{total} checks fail" if total else "all checks pass")
if not total: shutil.rmtree(W)
sys.exit(total != 0)
