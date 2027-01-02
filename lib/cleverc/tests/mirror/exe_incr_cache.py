#!/usr/bin/env python3
"""The incremental cache of `cleverc exe --cache DIR`: exe_incr_cache.py COMPILER [--work DIR]
[LEVEL ..], from the repository root. After every edit the image must be that of a clean build, byte for byte, and
the program must print what the edited source says. A small edit must leave > 90% of the functions
alone. Levels -O0, --dev, -O2 and -O3 on the host; -O2 for the Linux targets, images only."""
import argparse, concurrent.futures, ctypes, hashlib, os, pathlib, platform, re, shutil, subprocess, sys
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("levels", nargs="*", metavar="LEVEL", help="O0, dev, O2 or O3: only these")
ap.add_argument("--work", default=f"lib/cleverc/out/incr-{os.getpid()}")
opts = ap.parse_args()
C = os.path.abspath(opts.compiler)
W = pathlib.Path(opts.work)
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
fun seed(x: U64): U64 = x *% 3
const SEED: U64 = seed(5)
fun seeded(x: U64): U64 = x +% SEED
private fun hidden(x: U64): U64 = leaf(x) ^ 77
fun Item.worth(&this): U64 = hidden(this.id) *% 5
partial fun name(n: U64): Bytes {
  var b = Bytes()
  b.append(b"name ")
  b.push((n % 10).truncU8() + 48)
  b
}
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
  io.out.println("seeded ${seeded(1)} ${items[1].worth()}".utf8)
  io.out.println(name(4))
  io.out.println("many ${many(3)}".utf8)
  io.out.println(vectors().utf8)
}
'''
N = 160
MANY = "package shop\n" + "".join(
    f"fun many{k}(x: U64): U64 = {'leaf(x)' if k % 3 else 'small(x)'} *% {2 * k + 3} +% {'scaled(x)' if k % 40 == 0 else 'x'}\n" for k in range(N)
) + "fun many(x: U64): U64 {\n  var h = x\n" + "".join(f"  h = h ^ many{k}(h)\n" for k in range(N)) + "  h\n}\n"
VEC = '''package shop
fun lanes(x: U32): U32 {
  val v = Vec<U32, 4>.splat(x) +% Vec<U32, 4>(1, 2, 3, 4)
  v.lane(0) ^ v.lane(3)
}
fun split(x: U64): U64 = x *% 3
fun pickA(x: U8): U8 = x ^ 1
fun pickB(x: U8): U8 = x ^ 2
fun turned(x: U32): U32 = x *% 5
partial fun vectors(): String = "${lanes(3)} ${split(4)} ${pickA(5)} ${pickB(6)} ${turned(9)}"
'''
PICK = "{\n  val r = lookup32(Vec<U8, 32>(%s), Vec<U8, 16>.splat(x & 31))\n  r.lane(2)\n}"
def pick(k): return PICK % ", ".join(str((j * k + 1) % 251) for j in range(32))
TURN = "= passes(Vec<U32, 4>.splat(x), x).lane(1)\nfun passes(v: Vec<U32, 4>, n: U32): Vec<U32, 4> {\n  var h = v\n" + "".join(
    f"  for (i in 0u32 until n) {{ h = rotl(h ^ Vec<U32, 4>.splat(i), {k}) +% v }}\n" for k in (3, 5, 7, 11, 13)) + "  h\n}"
FILES = {"vec.clvr": VEC, "shape.clvr": SHAPE, "calc.clvr": CALC, "main.clvr": MAIN, "many.clvr": MANY}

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
# How the back end treats vectors and 128-bit integers depends on all functions together, and tables of
# lookups are numbered over the program.
MODES = [
    ("vector body", "vec.clvr", "1, 2, 3, 4", "1, 2, 3, 5", .9),
    ("a vector that is split", "vec.clvr", "x *% 3", "{\n  val v = Vec<U64, 4>.splat(x) +% Vec<U64, 4>(5, 6, 7, 8)\n  v.lane(1) ^ v.lane(3)\n}", .9),
    ("body beside it", "calc.clvr", "h >> 7", "h >> 9", .9),
    ("a table", "vec.clvr", "= x ^ 2", pick(3), .9),
    ("a table before it", "vec.clvr", "= x ^ 1", pick(5), .9),
    ("another table", "vec.clvr", pick(5), pick(7), .9),
    ("the same table twice", "vec.clvr", pick(7), pick(3), .9),
    ("a vector in a signature", "vec.clvr", "= x *% 5", TURN, .9),
    ("128-bit beside vectors", "calc.clvr", '"n=${n}"', '"n=${(n.toU128() *% 0xFFFFFFFFFFFFFFFFu128 / 7u128).truncU64()}"', .9),
    ("body with both", "vec.clvr", "1, 2, 3, 5", "1, 2, 3, 6", .9),
    ("no 128-bit", "calc.clvr", '"n=${(n.toU128() *% 0xFFFFFFFFFFFFFFFFu128 / 7u128).truncU64()}"', '"n=${n}"', .9),
    ("no table", "vec.clvr", pick(3), "= x ^ 1", .9),
]
# The same, and whether the front end may compile a slice of the program (slice.clvr): it must, or
# it must not. None: either.
SLICES = [
    ("body", "calc.clvr", "h >> 7", "h >> 9", True),
    ("the same body again", "calc.clvr", "h >> 9", "h >> 10", True),
    ("a new literal", "calc.clvr", 'b"name "', 'b"another name "', True),
    ("a literal the program has", "calc.clvr", 'b"another name "', 'b"name "', True),
    ("private function", "calc.clvr", "leaf(x) ^ 77", "leaf(x) ^ 78", True),
    ("method", "calc.clvr", "hidden(this.id) *% 5", "hidden(this.id) *% 6", True),
    ("two functions", "calc.clvr", None, [("leaf(x) ^ 78", "leaf(x) ^ 79"), ("(b << 3)", "(b << 4)")], True),
    ("a call of a function the program has", "calc.clvr", "(b << 4)", "small(b << 4)", True),
    ("without the call", "calc.clvr", "small(b << 4)", "(b << 4)", None),
    ("function that a constant uses", "calc.clvr", "x *% 3", "x *% 4", False),
    ("constant's function behind another", "calc.clvr", "fun seed(x: U64): U64 = x *% 4", "fun seed(x: U64): U64 = seed2(x)\nfun seed2(x: U64): U64 = x *% 6", False),
    ("the other", "calc.clvr", "x *% 6", "x *% 7", False),
    ("a trap appears", "calc.clvr", "leaf(n) *% 9", "leaf(n) / n", None),
    ("recursion appears", "calc.clvr", "if (n == 0) 1u64 else n", "if (n == 0) 1u64 else up(n - 1)", False),
    ("body in the group", "calc.clvr", "down(n / 2) +% 1", "down(n / 2) +% 3", None),
    ("a function more", "calc.clvr", "fun seeded", "fun extra(x: U64): U64 = x\nfun seeded", False),
    ("inline fun", "calc.clvr", "x *% SCALE", "(x +% 1) *% SCALE", False),
    ("body after full builds", "calc.clvr", "h >> 10", "h >> 11", True),
    ("main", "main.clvr", "many(3)", "many(4)", None),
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
    last = None
    def write():
        for f, t in now.items():
            if not (src / f).exists() or (src / f).read_text() != t: (src / f).write_text(t)
    def step(why, least, cache=d / "c", sliced=None):
        nonlocal bad, last
        same, last = last == now, dict(now)
        try:
            write()
            text = exe(d / "a", src, flags, cache)
            exe(d / "b", src, flags)
            a, b = (d / "a").read_bytes(), (d / "b").read_bytes()
            if a != b: raise AssertionError(f"not the clean image: {len(a)} and {len(b)} bytes")
            # -O3 runs whole-program Flow inlining, with a ticket but no pack.
            if level == "-O3":
                lines.append(f"ok  {name}: {why}: identical clean image")
                return
            s = stats(text)
            if s is None and same:
                # nothing changed and the files are older than ticketTick: the ticket has the image
                lines.append(f"ok  {name}: {why}: the same sources, a ticket")
                return
            if s is None: raise AssertionError("no [incr] line")
            m = re.search(r"\[slice\] (.*): funcs=", text)
            if sliced is not None and (m[1] == "used") != sliced: raise AssertionError(f"slice: {m[1]}")
            if s[1] < least * s[0]: raise AssertionError(f"hits {s[1]} of {s[0]}")
            if not target and HOST:
                outputs[why] = subprocess.run([str(d / "a")], capture_output=True, text=True, timeout=20).stdout
            lines.append(f"ok  {name}: {why}: {s[1]} of {s[0]} functions unchanged, {s[3]} compiled; slice {m[1]}")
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
    if level == "-O3": return lines, bad
    if outputs:
        # what the edits must show, against a cache that serves old code to both builds alike
        seen = [outputs["cold"], *(outputs.get(w) for w in ("function body", "inline fun body", "signature", "data layout", "const"))]
        want = "items 206 3" if "items 206 3" in seen[0] else None
        for k, w in ((1, "function body"), (2, "inline fun body"), (3, "signature"), (5, "const")):
            if seen[k] == seen[k - 1]: bad += 1; lines.append(f"BAD {name}: {w}: the output did not change")
        if outputs["back to the original"] != outputs["cold"] or want is None: bad += 1; lines.append(f"BAD {name}: output of the original\n{seen[0]}")
    now = dict(FILES)
    step("modes: original", 0)
    for why, f, old, new, least in MODES:
        assert old in now[f], (why, old)
        now[f] = now[f].replace(old, new, 1)
        step(f"modes: {why}", least)
    now = dict(FILES)
    step("bodies: original", 0)
    for why, f, old, new, sliced in SLICES:
        for a, b in [(old, new)] if old else new:
            assert a in now[f], (why, a)
            now[f] = now[f].replace(a, b, 1)
        step(f"bodies: {why}", 0, sliced=sliced)
    now = dict(FILES)
    step("bodies: back to the original", 0)
    # a damaged or foreign pack or snapshot is none
    for p in (d / "c").glob("incr-*"):
        good = p.read_bytes()
        now["calc.clvr"] = CALC.replace("h >> 7", "h >> 5")
        p.write_bytes(good[:len(good) // 2]); step(f"{p.suffix} cut short", 0)
        now["calc.clvr"] = CALC.replace("h >> 7", "h >> 6")
        good = bytearray(p.read_bytes()); good[len(good) // 2] ^= 1; p.write_bytes(good); step(f"a bit of {p.suffix} flipped", 0)
        now["calc.clvr"] = CALC
        p.write_bytes(b""); step(f"{p.suffix} empty", 0)
    # an error leaves the cache usable
    now["calc.clvr"] = CALC.replace("h >> 7", "h >> nothing")
    write()
    r = subprocess.run([C, "exe", str(src / "main.clvr"), "-o", str(d / "a"), "--toolchain", ".", *flags, "--cache", str(d / "c")], capture_output=True)
    if r.returncode != 1: bad += 1; lines.append(f"BAD {name}: a wrong program: exit {r.returncode}")
    now["calc.clvr"] = CALC.replace("h >> 7", "h >> 4")
    step("after an error", .9)
    return lines, bad

def page_edits():
    import struct
    d = W / "pages"
    src = d / "p"
    src.mkdir(parents=True)
    (src / "clever.toml").write_text('[package]\nname = "shop"\n')
    for f, body in FILES.items():
        (src / f).write_text(body)
    cache, out = d / "cache", d / "app"
    trap = struct.pack("<I", 0xd4200000)
    prev = None
    for flags in (["-O0"], ["-O2"], ["-O3"], ["--dev", "--require-noabort"], ["--dev", "--backend=wasm", "--platform", "wasm32"]):
        rejected = subprocess.run([C, "exe", src / "main.clvr", "-o", out, "--cache", cache,
                                   "--page-patch", *flags], capture_output=True)
        assert rejected.returncode and b"--page-patch needs" in rejected.stderr
    probe = d / "clone-probe"
    can_clone = ctypes.CDLL(None).clonefile(os.fsencode(src / "main.clvr"), os.fsencode(probe), 0) == 0
    if can_clone:
        probe.unlink()
    for i in range(31):
        if i in (26, 27, 28):
            path = out if i == 28 else next(cache.glob("*.snap" if i == 26 else "*.pack"))
            damaged = bytearray(path.read_bytes())
            damaged[len(damaged)//2] ^= 1
            replacement = d / "corrupt"
            replacement.write_bytes(damaged)
            replacement.replace(path)
        body = CALC.replace("h >> 7", f"h >> {7+i}")
        if i >= 29:
            body = body.replace("leaf(a) +% (b << 3)", "leaf(a) +% (b << 4)")
        if i == 30:
            body = body.replace('b"name "', 'b"person "')
        if i in (2, 3):
            body = body.replace("  h\n}", "  h = (h *% 31) ^ (h >> 7)\n"*16 + "  h\n}", 1)
        if i == 23:
            path = next(cache.glob("*.pages"))
            damaged = bytearray(path.read_bytes())
            damaged[-10] ^= 1
            path.write_bytes(damaged)
        if i == 24:
            # Same size and mtime, new inode. The old ticket must not win.
            calc = src / "calc.clvr"
            stamp = calc.stat().st_mtime_ns
            replacement = src / "replacement"
            replacement.write_text(body)
            os.utime(replacement, ns=(stamp, stamp))
            replacement.replace(calc)
        else:
            if i == 25:
                body = (src / "calc.clvr").read_text().replace("fun leaf", "// moved\n\nfun leaf")
            (src / "calc.clvr").write_text(body)
        old = out.open("rb") if i else None
        log = exe(out, src, ["--dev", "--page-patch"], cache)
        if old:
            if i != 28:
                assert old.read() == img
            old.close()
        assert out.stat().st_mode & 0o777 == 0o755
        match = re.search(r"\[pages\] generation=(\d+) hashed=(\d+) overflow=(\d+)", log)
        assert match, log
        gen, hashed, spill = map(int, match.groups())
        if i <= 25: assert gen == (i-23 if i >= 23 else i % 21), log
        if i in (1, 2, 3, 4, 20, 22, 24, 25, 29):
            assert "selective=true" in log, log
            if can_clone and i != 25:
                assert "cloned=true" in log, log
        if i in (21, 23, 27, 28, 30): assert "selective=false" in log, log
        if i == 25: assert hashed == 0 and "[slice] used: funcs=0 changed=0" in log and "cloned=false" in log, log
        if i == 1: assert 0 < hashed <= 3, log
        assert bool(spill) == (i in (2, 3)), log
        subprocess.run(["codesign", "-v", "--strict", out], check=True)
        if i == 25:
            assert out.stat().st_ino == prev
        else:
            assert out.stat().st_ino != prev
        prev = out.stat().st_ino
        clean = d / "clean"
        exe(clean, src, ["--dev", "--rt-cache", str(cache)])
        assert subprocess.check_output([out]) == subprocess.check_output([clean])
        img = out.read_bytes()
        table = next(cache.glob("*.pages")).read_bytes()
        count, = struct.unpack_from("<I", table, 12)
        signature = img.rindex(bytes.fromhex("fade0c02"))
        assert img[signature+39] == 12
        hash_offset, = struct.unpack_from(">I", img, signature+16)
        hashes = b"".join(hashlib.sha256(img[p:min(p+4096, signature-20)]).digest()
                          for p in range(0, signature-20, 4096))
        assert img[signature+hash_offset:] == hashes
        assert len(table) >= 16+12*count+48
        assert struct.unpack_from("<Q", table, 16+12*count+16)[0] == signature-20
        slots = [struct.unpack_from("<III", table, 16+12*j) for j in range(count)]
        text, = struct.unpack_from("<I", img, img.index(b"__text\0")+48)
        end = text + sum(cap for _, cap, _ in slots)
        tail = end
        for _, cap, used in slots:
            if used > cap:
                branch, = struct.unpack_from("<I", img, text)
                assert branch == 0x14000000 | ((tail-text)//4)
                tail += used
                used = 4
            assert img[text+used:text+cap] == trap*((cap-used)//4)
            text += cap
        assert tail == end + spill
        reserve = ((sum(cap for _, cap, _ in slots)//10+15)//16)*16
        assert img[tail:end+reserve] == trap*((reserve-spill)//4)
        assert cache.stat().st_mode & 0o077 == 0
        for ext in ("snap", "pack", "pages"):
            assert next(cache.glob("*."+ext)).stat().st_mode & 0o077 == 0
        print(f"ok  pages edit {i}: generation={gen} hashed={hashed} overflow={spill}", flush=True)

    files = list(cache.iterdir())
    assert all((f.stat().st_mode & 0o777) == 0o600 for f in files)
    keep = cache / "unrelated.pack"
    keep.write_bytes(b"keep")
    link = cache / ("incr-" + "f"*32 + ".snap")
    link.symlink_to(keep.name)
    stats = subprocess.check_output([C, "cache-stats", cache], text=True)
    counts = dict(x.split("=") for x in stats.split())
    assert int(counts["total"]) == sum(f.stat().st_size for f in files), stats
    for ext in (".snap", ".pack", ".pages"):
        assert int(counts[ext]) == sum(f.stat().st_size for f in files if f.suffix == ext)
    assert subprocess.run([C, "cache-gc", cache, "--max-mb", "bad"], capture_output=True).returncode
    oldest = cache / ("ticket-" + "1"*32)
    oldest.write_bytes(b"0" * (2**20))
    os.utime(oldest, (1, 1))
    subprocess.run([C, "cache-gc", cache, "--max-mb", "2"], check=True)
    assert not oldest.exists() and all(f.exists() for f in files)
    subprocess.run([C, "cache-gc", cache, "--max-mb", "0"], check=True)
    assert set(cache.iterdir()) == {keep, link}
    assert keep.read_bytes() == b"keep" and link.is_symlink()

LANES = [(x, None) for x in ("-O0", "--dev", "-O2", "-O3")] + [("-O2", "linux-x86_64"), ("-O2", "linux-arm64")]
if opts.levels: LANES = [x for x in LANES if x[0].lstrip("-") in opts.levels]
if not LANES: sys.exit("no such level")
shutil.rmtree(W, ignore_errors=True)
total = 0
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for lines, bad in pool.map(lambda x: lane(*x), LANES):
        print("\n".join(lines), flush=True)
        total += bad
if HOST and ("--dev", None) in LANES: page_edits()
print(f"{total} checks fail" if total else "all checks pass")
if not total: shutil.rmtree(W)
sys.exit(total != 0)
