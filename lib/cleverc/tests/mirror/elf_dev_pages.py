#!/usr/bin/env python3
"""ELF64 `--dev --page-patch` (`buildFew`, `patchSlots`, overflow trampolines,
dirty-page cloning, and clean-vs-patched parity) for both `linux-arm64` and
`linux-x86_64`.

Usage:
  python3 lib/cleverc/tests/mirror/elf_dev_pages.py COMPILER [--work DIR] [--platform TARGET ...]

When run on a matching Linux host, every patched ELF binary is executed and its
stdout is verified against a fresh clean `--dev` build (including overflow
trampolines, shrink-back, globals, comment-only edits, and corruption recovery).
When run on macOS or another arch, both Linux targets are cross-compiled and
structurally verified byte-for-byte (ELF headers, slot table, trap padding,
branch/JMP rel32 trampolines, selective/buildFew/cloned flags).
"""
import argparse, os, pathlib, platform, re, shutil, struct, subprocess, sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--work", default=f"lib/cleverc/out/elf-pages-{os.getpid()}")
ap.add_argument("--platform", action="append", dest="platforms",
                help="linux-arm64 and/or linux-x86_64 (default: both)")
opts = ap.parse_args()

C = os.path.abspath(opts.compiler)
W = pathlib.Path(opts.work)
TARGETS = opts.platforms or ["linux-arm64", "linux-x86_64"]

def host_platform():
    if sys.platform == "linux":
        m = platform.machine().lower()
        if m in ("aarch64", "arm64"):
            return "linux-arm64"
        if m in ("x86_64", "amd64"):
            return "linux-x86_64"
    return None

HOST_TARGET = host_platform()

SHAPE = '''package shop
const SCALE: U64 = 7
data Item(val id: U64, val price: U32, val count: U16)
data Total(val sum: U64, val seen: U64)
'''

CALC = '''package shop
const TAG0: Bytes = b"tag_zero_payload_for_elf_pages!!"
const TAG1: Bytes = b"tag_one__payload_for_elf_pages!!"
inline fun scaled(x: U64): U64 = x *% SCALE
fun leaf(x: U64): U64 {
  var h = x +% TAG0[x % TAG0.len].toU64() +% TAG1[(x +% 3) % TAG1.len].toU64()
  for (i in 0u64 until 5u64) { h = (h *% 31) ^ (h >> 7) }
  for (i in 0u64 until x % 9) { h = (h *% 33) ^ (h >> 3); h = (h *% 35) ^ (h >> 11); h = (h *% 37) ^ (h >> 13); h = (h *% 39) ^ (h >> 17) }
  h
}
fun mix(a: U64, b: U64): U64 = leaf(a) +% (b << 3)
partial fun down(n: U64, acc: U64): U64 = if (n == 0) acc else down(n - 1, (acc *% 7) +% n)
fun itemCost(i: &Item): U64 = i.price.toU64() *% i.count.toU64() +% i.id
partial fun label(n: U64): Bytes {
  var b = Bytes()
  b.append(b"item ")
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
  io.out.println("calc ${scaled(5)} ${mix(3, 4)} ${down(10, 1)}".utf8)
  io.out.println(label(4))
  io.out.println("many ${many(3)}".utf8)
}
'''

N = 120
MANY = (
    "package shop\n"
    + "".join(f"fun many{k}(x: U64): U64 = leaf(x) *% {2 * k + 3} +% x\n" for k in range(N))
    + "fun many(x: U64): U64 {\n  var h = x\n"
    + "".join(f"  h = h ^ many{k}(h)\n" for k in range(N))
    + "  h\n}\n"
)

FILES = {"shape.clvr": SHAPE, "calc.clvr": CALC, "main.clvr": MAIN, "many.clvr": MANY}

def exe(out, src, flags, cache=None):
    cmd = [C, "exe", str(src / "main.clvr"), "-o", str(out), "--toolchain", ".", "--time", *flags]
    if cache:
        cmd += ["--cache", str(cache)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        raise AssertionError(f"exit {r.returncode}: {r.stderr[:400]}")
    return r.stderr

def verify_elf_layout(target, img, pages_bytes, spill):
    assert img[:4] == b"\x7fELF", "not an ELF image"
    e_machine, = struct.unpack_from("<H", img, 18)
    assert e_machine == (62 if target == "linux-x86_64" else 183), f"bad e_machine {e_machine}"
    e_entry, = struct.unpack_from("<Q", img, 24)
    text_off = 64 + 2 * 56
    assert e_entry == 0x400000 + text_off, f"bad entry {hex(e_entry)}"

    assert len(pages_bytes) >= 80
    map_size, = struct.unpack_from("<Q", pages_bytes, len(pages_bytes) - 16)
    table = pages_bytes[:map_size]
    count, = struct.unpack_from("<I", table, 12)
    meta = 16 + 12 * count
    assert len(table) >= meta + 48
    sig, co, da = struct.unpack_from("<QQQ", table, meta + 16)
    assert sig == len(img), f"sig {sig} != img.len {len(img)}"
    assert co <= da < sig

    slots = [struct.unpack_from("<III", table, 16 + 12 * j) for j in range(count)]
    stub = 32 if target == "linux-x86_64" else 20
    x64 = target == "linux-x86_64"
    trap_a64 = struct.pack("<I", 0xd4200000)

    cur = text_off + stub
    end = cur + sum(cap for _, cap, _ in slots)
    tail = end
    for _, cap, used in slots:
        assert cap > 0 and cap % 64 == 0
        if used > cap:
            if x64:
                assert img[cur] == 0xE9, f"expected E9 jmp at {hex(cur)}, got {hex(img[cur])}"
                rel, = struct.unpack_from("<i", img, cur + 1)
                assert cur + 5 + rel == tail, f"x64 trampoline target {cur + 5 + rel} != {tail}"
                assert img[cur + 5 : cur + cap] == b"\xcc" * (cap - 5)
            else:
                branch, = struct.unpack_from("<I", img, cur)
                assert branch == (0x14000000 | ((tail - cur) // 4)), f"bad a64 branch {hex(branch)}"
                assert img[cur + 4 : cur + cap] == trap_a64 * ((cap - 4) // 4)
            tail += used
        else:
            if x64:
                assert img[cur + used : cur + cap] == b"\xcc" * (cap - used)
            else:
                assert img[cur + used : cur + cap] == trap_a64 * ((cap - used) // 4)
        cur += cap
    assert tail == end + spill, f"tail {tail} != end+spill {end + spill}"
    reserve = ((sum(cap for _, cap, _ in slots) // 10 + 15) // 16) * 16
    if x64:
        assert img[tail : end + reserve] == b"\xcc" * (end + reserve - tail)
    else:
        assert img[tail : end + reserve] == trap_a64 * ((end + reserve - tail) // 4)

def run_target(target):
    d = W / target
    src = d / "p"
    src.mkdir(parents=True)
    (src / "clever.toml").write_text('[package]\nname = "shop"\n')
    for f, body in FILES.items():
        (src / f).write_text(body)
    cache, out = d / "cache", d / "app"
    flags = ["--dev", "--page-patch", "--platform", target]
    prev_ino = None
    img = None

    # 30 edits mirroring exe_incr_cache.py::page_edits:
    #   0: cold build
    #   1: 1-fn body edit -> buildFew (selective=true, compiled=1)
    #   2, 3: leaf grows > cap -> patchSlots overflow trampoline (spill > 0, selective=true)
    #   4: leaf shrinks back <= cap -> patchSlots clears spill (spill == 0, selective=true)
    #   5..20: 1-fn edits -> buildFew up to generation=20
    #   21: generation wrap -> fresh layout (generation=0, selective=false)
    #   22: 1-fn edit -> buildFew (generation=1, selective=true)
    #   23: corrupt .pages -> clean rebuild (generation=0, selective=false)
    #   24: same size & mtime, new inode -> buildFew (generation=1, selective=true)
    #   25: comment-only edit -> no dirty pages, inode preserved
    #   26..28: corrupt .snap, .pack, and out binary -> recovery
    #   29: 2-fn body edit -> buildFew (selective=true, compiled=2)
    #   30: new literal -> fallback to full layout (selective=false)
    for i in range(31):
        if i in (26, 27, 28):
            path = out if i == 28 else next(cache.glob("*.snap" if i == 26 else "*.pack"))
            damaged = bytearray(path.read_bytes())
            damaged[len(damaged) // 2] ^= 1
            rep = d / "corrupt"
            rep.write_bytes(damaged)
            rep.replace(path)
        body = CALC.replace("h >> 7", f"h >> {7 + (i % 17)}")
        if i >= 29:
            body = body.replace("leaf(a) +% (b << 3)", "leaf(a) +% (b << 4)")
        if i == 30:
            body = body.replace('b"item "', 'b"product "')
        if i in (2, 3):
            body = body.replace("  h\n}", "  h = (h *% 31) ^ (h >> 7)\n" * 24 + "  h\n}", 1)
        if i == 23:
            path = next(cache.glob("*.pages"))
            damaged = bytearray(path.read_bytes())
            damaged[-10] ^= 1
            path.write_bytes(damaged)
        if i == 24:
            calc = src / "calc.clvr"
            stamp = calc.stat().st_mtime_ns
            rep = src / "replacement"
            rep.write_text(body)
            os.utime(rep, ns=(stamp, stamp))
            rep.replace(calc)
        else:
            if i == 25:
                body = (src / "calc.clvr").read_text().replace("fun leaf", "// moved\n\nfun leaf")
            (src / "calc.clvr").write_text(body)

        old = out.open("rb") if i else None
        log = exe(out, src, flags, cache)
        if old:
            if i != 28:
                assert old.read() == img, f"{target} edit {i}: old open fd was mutated in place!"
            old.close()
        assert out.stat().st_mode & 0o777 == 0o755
        m = re.search(r"\[pages\] generation=(\d+) hashed=(\d+) overflow=(\d+) selective=(true|false) cloned=(true|false)", log)
        assert m, f"{target} edit {i}: missing [pages] line:\n{log}"
        gen, hashed, spill = int(m.group(1)), int(m.group(2)), int(m.group(3))
        selective = m.group(4) == "true"
        cloned = m.group(5) == "true"
        assert hashed == 0, f"{target} edit {i}: ELF should have hashed=0, got {hashed}"
        if i <= 25:
            assert gen == (i - 23 if i >= 23 else i % 21), f"{target} edit {i}: gen={gen}\n{log}"
        if i in (1, 2, 3, 4, 20, 22, 24, 25, 29):
            assert selective, f"{target} edit {i}: expected selective=true\n{log}"
        if i in (1, 2, 3, 4, 20, 22, 24, 29):
            # On Linux, __fs_clone (FICLONE / copy_file_range / read-write) always succeeds.
            if HOST_TARGET is not None:
                assert cloned, f"{target} edit {i}: expected cloned=true on Linux\n{log}"
        if i in (1, 5, 22, 24, 29):
            # Confirm buildFew (not just patchSlots): compiled == changed
            ms = re.search(r"\[slice\] used: funcs=\d+ changed=(\d+)", log)
            mi = re.search(r"\[incr\] .*compiled=(\d+)", log)
            assert ms and mi and ms.group(1) == mi.group(1), f"{target} edit {i}: buildFew did not fire:\n{log}"
        if i in (21, 23, 27, 28, 30):
            assert not selective, f"{target} edit {i}: expected selective=false\n{log}"
        if i == 25:
            assert "[slice] used: funcs=0 changed=0" in log and not cloned, log
        assert bool(spill) == (i in (2, 3)), f"{target} edit {i}: spill={spill}\n{log}"
        if i == 25:
            assert out.stat().st_ino == prev_ino
        else:
            assert out.stat().st_ino != prev_ino
        prev_ino = out.stat().st_ino

        img = out.read_bytes()
        pages_bytes = next(cache.glob("*.pages")).read_bytes()
        verify_elf_layout(target, img, pages_bytes, spill)

        if HOST_TARGET == target:
            clean = d / "clean"
            exe(clean, src, ["--dev", "--platform", target, "--rt-cache", str(cache)])
            got = subprocess.check_output([str(out)], timeout=20)
            want = subprocess.check_output([str(clean)], timeout=20)
            assert got == want, f"{target} edit {i}: stdout mismatch:\ngot:  {got!r}\nwant: {want!r}"
            if i == 1:
                assert b"items 206 3" in got
        print(f"ok  elf {target} edit {i:2d}: gen={gen:2d} spill={spill:4d} sel={selective} cloned={cloned}", flush=True)

shutil.rmtree(W, ignore_errors=True)
for t in TARGETS:
    run_target(t)
shutil.rmtree(W, ignore_errors=True)
print("all elf page-patch checks pass", flush=True)
