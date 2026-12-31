#!/usr/bin/env python3
"""Files of `--cache DIR` that a build must not trust or keep: exe_cache_damage.py COMPILER, from the repository root.

  slabs     snapshots, packs and pieces (base/slab.clvr) cut to 0..160 bytes, and with headers that lie but have the
            right checksum: the build is a clean one, and writes the file anew
  build id  a change in each part of the compiler changes it (scripts/embed_nat_rt.py --check), and a compiler
            with another one takes no pieces, machine code or tickets
  leftovers what a killed build did not finish goes when it is an hour old, and not before
"""
import concurrent.futures as cf, os, pathlib, re, shutil, struct, subprocess, sys, time
C = os.path.abspath(sys.argv[1])
W = pathlib.Path(f"lib/cleverc/out/damage-{os.getpid()}")
W.mkdir(parents=True)
bad = []
MASK = 2**64 - 1

def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else str(more)[:400], flush=True)
    if not ok: bad.append(why)

SRC = W / "p.clvr"
SRC.write_text("partial fun step(x: U64, n: U64): U64 {\n  var h = x\n  for (i in 0u64 until n % 9 + 3) { h = (h *% 31) ^ (h >> 7) }\n  h\n}\n"
               'partial fun main(io: Io) { io.out.println("${step(io.args.len(), 5u64)}".utf8) }\n')

def exe(cache, *flags, cc=C, out="a"):
    r = subprocess.run([cc, "exe", str(SRC), "-o", str(cache / out), "--toolchain", ".", "--jobs", "2", "--time", "--rt-cache", str(W / "rt"),
                        *(["--cache", str(cache / "c")] if out == "a" else []), *flags], capture_output=True, text=True, timeout=60)
    return r.returncode, r.stderr

# slabSum of base/slab.clvr
def slab_sum(b):
    M = 0x9FB21C651E98DF25
    s = [0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F, 0x165667B19E3779F9, 0x27D4EB2F165667C5 ^ len(b)]
    p = 0
    while p + 32 <= len(b):
        for k, v in enumerate(struct.unpack_from("<4Q", b, p)):
            s[k] = (s[k] ^ v) * M & MASK
            s[k] ^= s[k] >> 29
        p += 32
    for c in b[p:]:
        s[0] = (s[0] ^ c) * M & MASK
        s[0] ^= s[0] >> 29
    h = s[0]
    for v in s[1:]:
        h = (h ^ v) * 0xD6E8FEB86659FD93 & MASK
        h ^= h >> 32
    return h

def lies(b):
    """The file with header fields changed, each with a checksum that fits: what is said is wrong, not damaged."""
    size, end, front, blocks = struct.unpack_from("<4Q", b, 8)
    at = 104 + 12 * blocks
    def header(size=size, end=end, front=front, blocks=blocks, table=b[104:at], rest=b[at + 8:]):
        h = b[:8] + struct.pack("<4Q", size & MASK, end & MASK, front & MASK, blocks & MASK) + b[40:104] + table
        return h + struct.pack("<Q", slab_sum(h)) + rest
    assert header() == b, "the header is not what this test takes it to be"
    yield "no blocks", header(blocks=0, table=b"", size=112, end=0, front=0)
    yield "no blocks and no more", header(blocks=0, table=b"", size=112, end=0, front=0, rest=b"")
    yield "no blocks, a length", header(blocks=0, table=b"", size=112)
    for big in 2**32, 2**63, MASK, MASK - 7:
        for field in "size", "end", "front", "blocks": yield f"{field} {big:#x}", header(**{field: big})
    for field, v in ("size", size), ("end", end), ("blocks", blocks):
        for d in -1, 1: yield f"{field} {d:+}", header(**{field: v + d})
    n, = struct.unpack_from("<I", b, 104)
    for m in 0, 1, n - 1, 0xFFFFFFFF: yield f"a block of {m}", header(table=struct.pack("<I", m) + b[108:at])
    # blocks with the right checksum that are none
    body = b[at + 8:size]
    first, others = body[:n], body[n:] + b[size:]
    for name, x in (("empty", b""), ("a zero", b"\0"), ("a kind there is not", b"\7" * 300), ("a one", b"\1"), ("ones", b"\xff" * 400), ("coded, all zeros", b"\1" + bytes(400)),
                    ("coded, too short", b"\1" + bytes(264)), ("coded, long streams", b"\1" + struct.pack("<6I", 9, 2, *[0xFFFFFFFF] * 4) + bytes(400)),
                    ("stored, cut", first[:-1]), ("stored, longer", first + b"x")):
        yield f"a block, {name}", header(size=size - n + len(x), table=struct.pack("<IQ", len(x), slab_sum(x)) + b[116:at], rest=x + others)

# files: which of the cache; flags: a build that reads them
def slabs(name, pattern, *flags):
    d = W / name
    d.mkdir()
    code, err = exe(d, *flags)
    whole = {f.name: f.read_bytes() for f in (d / "c").iterdir()}
    files = [f for f in whole if re.fullmatch(pattern, f)]
    check(code == 0 and len(files) == 1 and whole[files[0]][:8] == b"CLVSLAB1", f"slabs: {name}: there is one file", (code, err, list(whole)))
    exe(d, *flags, out="clean")
    clean = (d / "clean").read_bytes()
    file = whole[files[0]]
    cases = [(f"{n} bytes", file[:n]) for n in [*range(0, 161)] if n < len(file)] + [("the magic, then zeros", file[:8] + bytes(n)) for n in (0, 96, 97, 104, 152)]
    cases += [("zeros", bytes(104)), ("a byte short", file[:-1]), *lies(file)]
    def lane(k):
        x = W / f"{name}{k}"
        shutil.copytree(d, x)
        wrong = []
        for why, b in cases[k::4]:
            for f in (x / "c").iterdir(): f.unlink()
            for f, t in whole.items():
                if not f.startswith("ticket-"): (x / "c" / f).write_bytes(b if f == files[0] else t)
            (x / "a").unlink(missing_ok=True)
            code, err = exe(x, *flags)
            if code or "trap" in err or (x / "a").read_bytes() != clean: wrong.append((why, code, err[-200:]))
            # the next build has a cache to use again
            elif len([f for f in (x / "c").iterdir() if re.fullmatch(pattern, f.name) and f.read_bytes()[:8] == b"CLVSLAB1" and f.stat().st_size > 160]) == 0: wrong.append((why, "not written anew"))
        return wrong
    with cf.ThreadPoolExecutor(4) as pool: wrong = sum(pool.map(lane, range(4)), [])
    check(not wrong, f"slabs: {name}: {len(cases)} damaged files, always the clean image", f"{len(wrong)}: {wrong[:3]}")

def build_id():
    t = (W / "tree").resolve()
    parts = {"lib/cleverc/src": "main.clvr", "lib/cleverc/rt": "flow_fs.clvr", "lib/nat/src": "shard.clvr", "lib/isa/src": "arm64.clvr",
             "lib/weave/src": "checker.clvr", "lib/std/src": "strings/strings.clvr"}
    for p in [*parts, "lib/cleverc/scripts"]: shutil.copytree(p, t / p)
    (t / "Clever").mkdir()
    shutil.copy("Clever/Toolchain.lean", t / "Clever")
    embed = lambda *a: subprocess.run([sys.executable, t / "lib/cleverc/scripts/embed_nat_rt.py", *a], capture_output=True).returncode
    check(embed("--check") == 0, "build id: that of this tree is current")
    for p, f in parts.items():
        f = t / p / f
        text = f.read_text()
        f.write_text(text + "// changed\n")
        check(embed("--check") == 1, f"build id: {p} counts")
        f.write_text(text)
    # this compiler with another id
    rt = t / "lib/cleverc/src/flow/nat_rt.clvr"
    text = rt.read_text()
    rt.write_text(re.sub(r'(natBuildId\(\): String = ")\w+', r"\g<1>" + "0" * 32, text))
    assert rt.read_text() != text
    other = W / "other"
    shutil.copy("lib/cleverc/clever.toml", t / "lib/cleverc")
    for p in "nat", "isa", "weave", "std":
        for f in pathlib.Path("lib", p).glob("*.toml"): shutil.copy(f, t / "lib" / p)
    r = subprocess.run([C, "exe", str(W / "tree/lib/cleverc/src/main.clvr"), "-o", str(other), "--toolchain", ".", "--dev", "--jobs", "6"], capture_output=True, text=True)
    check(r.returncode == 0, "build id: a compiler with another one", r.stderr)
    for level in "-O2", "-O3":
        d = W / f"ids{level}"
        d.mkdir()
        hits = lambda e: (re.search(r"\[(?:incr|flow)\] funcs=\d+ hits=(\d+)", e) or [0, "?"])[1]
        first = exe(d, level)
        (d / "a").unlink()
        for f in (d / "c").glob("ticket-*"): f.unlink()
        again = exe(d, level)
        (d / "a").unlink()
        code, err = exe(d, level, cc=str(other.resolve()))
        check(code == 0 and "unchanged" not in err and hits(err) == "0" != hits(again[1]), f"build id: {level}: another compiler finds nothing of this one", (hits(again[1]), hits(err), err[-300:]))

def leftovers():
    c = W / "left"
    c.mkdir()
    h = "0123456789abcdef" * 2
    ours = [f"incr-{h}.pack.tmp123456789", f"incr-{h}.snap.tmp1", f"incr-{h}.pages.tmp77", f"ticket-{h}.tmp99", f"rt-{h[:16]}-{h[:16]}.nco.tmp-55", f"llvm-{h}.o.tmp12-3"]
    others = [f"incr-{h}.pack.tmp", f"incr-{h}.pack.tmp12x", "notes.tmp123", f"x-{h}.pack.tmp123", ".tmp123", "tmp1", "1", "-", f"incr-{h}.pack.tmp5-", f"incr-{h}.pack.tmp5.tmp"]
    now = time.time()
    def put(age):
        for n in ours + others:
            (c / n).write_bytes(b"x" * 1000)
            os.utime(c / n, (now - age, now - age))
    def command(*a):
        r = subprocess.run([C, *a], capture_output=True, text=True)
        return r.returncode, dict(x.split("=") for x in r.stdout.split() if "=" in x), r.stderr
    names = lambda: {f.name for f in c.iterdir()}
    for age, why in (0, "new"), (3000, "50 minutes old"), (-9000, "from the future"):
        put(age)
        s, g = command("cache-stats", c), command("cache-gc", c, "--max-mb", "0")
        check(s[0] == g[0] == 0 and s[1]["total"] == "0" and names() == {*ours, *others}, f"leftovers: {why}: another build may be at them", (s, g))
    put(4000)
    s = command("cache-stats", c)
    check(s[1].get("unfinished") == s[1].get("total") == "6000", "leftovers: cache-stats counts old ones", s)
    (c / f"incr-{h}.pack").write_bytes(b"x" * 500)
    g = command("cache-gc", c, "--max-mb", "1")
    check(g[0] == 0 and g[1]["evicted"] == "6000" and g[1]["total"] == "500" and names() == {*others, f"incr-{h}.pack"}, "leftovers: cache-gc removes old ones, and nothing else", (g, names()))
    # and so does a build
    d = W / "build"
    (d / "c").mkdir(parents=True)
    old, new = d / "c" / ours[0], d / "c" / ours[1]
    for f, age in (old, 4000), (new, 10):
        f.write_bytes(b"x")
        os.utime(f, (now - age, now - age))
    r = exe(d, "-O2")
    check(r[0] == 0 and not old.exists() and new.exists(), "leftovers: a build removes old ones", r)

def part(f, *a):
    try: f(*a)
    except Exception as e: check(False, f.__name__, repr(e))
(W / "rt0").mkdir()
for level in "-O2", "-O3": exe(W / "rt0", level)      # the runtimes, once
with cf.ThreadPoolExecutor(5) as pool:
    jobs = [pool.submit(part, slabs, "snapshot", r"incr-\w+\.snap", "-O2"), pool.submit(part, slabs, "pack", r"incr-\w+\.pack", "-O2"),
            pool.submit(part, slabs, "pieces", r"pieces-\w+\.bin", "-O3"), pool.submit(part, build_id), pool.submit(part, leftovers)]
    for j in jobs: j.result()
print(f"{len(bad)} checks fail" if bad else "all checks pass")
shutil.rmtree(W)
sys.exit(bool(bad))
