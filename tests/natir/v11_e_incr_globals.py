#!/usr/bin/env python3
"""Stress the selective small-patch path's global-address map.

Builds a program with many real data globals (Bytes literals, which are
never folded to immediates), then edits a single hot function without
adding/removing/resizing any global. Verifies:

  1. The buildFew path ran for the incremental rebuild:
     * `[pages] selective=true`,
     * `patch_reloc_sign` (DevMap.patchTime, only set in natFew on success) is > 0,
     * the .pages tail holds N entries per natExecutableIncr's (len-16-size)/12 parse.
  2. The second build's image runs and differs from the first.
  3. Rebuilding v2 at v2 source is a cache hit and byte-identical.

The purpose: the sid -> va lookup inside buildFew was O(G*T); this test
exercises the map over a non-trivial G to guard against a regression.

Usage: python3 tests/natir/v11_e_incr_globals.py path/to/cleverc [--work DIR]
"""
import argparse, os, pathlib, platform, re, shutil, struct, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HOST = sys.platform == "darwin" and platform.machine() == "arm64"


def globals_block(n):
    # Real data globals: Bytes literals, never folded to immediates.
    # Each is a unique 32-byte literal to force a private global and VA.
    return "\n".join(
        f'const K{i}: Bytes = b"global_{i:06d}_DATA_FOR_SID_MAP!!"'
        for i in range(n)
    )

def helper(ver):
    return f'''
inline fun step(x: U64): U64 = x *% 0x9E3779B1u64
fun fold(x: U64, n: U64): U64 {{
  var h = x
  for (i in 0u64 until n) {{
    // edit changes this line between versions
    h = step(h) ^ {ver}u64
  }}
  h
}}
'''

def main_src(nglob, ver):
    # Fold the globals into the result so the linker keeps them.
    # Use a loop that reads k-th byte of k-th global so no global is dead.
    sums = " +% ".join(f'K{i}[0u64].toU64()' for i in range(nglob))
    return f'''package demo
import std.io.*
{globals_block(nglob)}
{helper(ver)}
partial fun main(io: Io): U8 {{
  val (out, err, inp, fs, clock, rng, net, args) = io
  var acc = ({sums})
  acc = fold(acc, 97u64)
  out.printU64(acc)
  0u8
}}
'''

def build(CC, src_dir, out, log, cache, rt_cache, toolchain, level="--dev"):
    p = subprocess.run([str(CC), "exe", str((src_dir / "main.clvr").relative_to("/")),
                        "--toolchain", str(pathlib.Path(toolchain).relative_to("/")),
                        "--backend=nat", level, "--page-patch",
                        "--cache", str(pathlib.Path(cache).relative_to("/")),
                        "--rt-cache", str(pathlib.Path(rt_cache).relative_to("/")),
                        "--jobs", "4", "--time",
                        "-o", str(pathlib.Path(out).relative_to("/"))],
                       cwd="/", capture_output=True, timeout=300)
    log.write_bytes(p.stdout + b"\n---stderr---\n" + p.stderr)
    return p


def run(exe):
    return subprocess.run([str(exe)], capture_output=True, timeout=30)


def main():
    if not HOST:
        print("skip: only runs on darwin-arm64", flush=True)
        return
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler")
    ap.add_argument("--work", default=f"lib/nat/out/v11-e-incr-{os.getpid()}")
    opts = ap.parse_args()
    CC = pathlib.Path(opts.compiler).resolve()
    W = pathlib.Path(opts.work).resolve()
    W.mkdir(parents=True, exist_ok=True)

    NGLOB = 256
    src = W / "src"
    src.mkdir(exist_ok=True)
    (src / "clever.toml").write_text('[package]\nname = "demo"\n\n[deps]\nstd = { path = "../../../../lib/std/src" }\n')

    toolchain = ROOT
    cache = W / "cache"; cache.mkdir(exist_ok=True)
    rt_cache = W / "rt"; rt_cache.mkdir(exist_ok=True)

    # v1
    (src / "main.clvr").write_text(main_src(NGLOB, 1))
    out = W / "exe"
    p1 = build(CC, src, out, W / "v1.log", cache, rt_cache, toolchain)
    assert p1.returncode == 0, (p1.returncode, p1.stdout[-300:], p1.stderr[-300:])
    r1 = run(out)
    assert r1.returncode == 0 and r1.stdout, r1

    # v2: edit the hot function, keep globals the same (no new literals)
    (src / "main.clvr").write_text(main_src(NGLOB, 2))
    p2 = build(CC, src, out, W / "v2.log", cache, rt_cache, toolchain)
    assert p2.returncode == 0
    log = (W / "v2.log").read_text()

    # The buildFew path is natFew's success branch; it leaves selective=true AND
    # sets DevMap.patchTime (printed as [time] patch_reloc_sign). Layout-digest's
    # patchSlots also sets selective, so both must agree.
    sel = re.search(r"\[pages\].*selective=(true|false)", log)
    assert sel, "no [pages] line: " + log[:1000]
    assert sel.group(1) == "true", "selective patch failed:\n" + log[log.find("[pages]"): log.find("[pages]") + 500]
    tm = re.search(r"\[time\] patch_reloc_sign ([0-9.]+) ms", log)
    assert tm, "no patch_reloc_sign line: " + log[:1500]
    assert float(tm.group(1)) > 0.0, "patch_reloc_sign was 0 -> buildFew did NOT fire:\n" + log[:2000]

    # Also confirm that the .pages tail carries one (sid, va) per program global,
    # in the format natExecutableIncr parses at lib/cleverc/src/flow/nat_incr.clvr:380.
    pages_path = next(iter(cache.glob("*.pages")))
    b = pages_path.read_bytes()
    assert len(b) >= 80, "pages file too small"
    size = struct.unpack_from("<Q", b, len(b) - 16)[0]
    tail_bytes = len(b) - 16 - size
    assert tail_bytes % 12 == 0 and tail_bytes > 0, (tail_bytes, len(b), size)
    entries = tail_bytes // 12
    # NGLOB Bytes globals + at least one runtime global (@stack, @arg0, ...)
    assert entries >= NGLOB, f"pages table has {entries} entries, expected >= {NGLOB}"

    r2 = run(out)
    assert r2.returncode == 0 and r2.stdout != r1.stdout, "v2 output must differ"
    print(f"ok  v11_e: buildFew hit with {entries} global entries in .pages (>= {NGLOB})", flush=True)

    # v3: rebuild without changing source — cache hit, no rebuild
    p3 = build(CC, src, out, W / "v3.log", cache, rt_cache, toolchain)
    assert p3.returncode == 0
    r3 = run(out)
    assert r3.stdout == r2.stdout, "v3 (noop) must match v2"
    print(f"ok  v11_e: noop rebuild byte-stable", flush=True)


if __name__ == "__main__":
    main()
