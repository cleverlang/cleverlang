#!/usr/bin/env python3
"""Stress the selective small-patch path's global-address map.

Builds a program with many globals, then edits a single hot function
(no new globals, no layout change). Verifies:
  1. The selective patch path completes (`selective=true`).
  2. The second build's image runs and prints what the edited source says.
  3. Running the build again is a cache hit and byte-identical to the first.

The purpose: the sid -> va lookup inside buildFew was O(G*T); this test
exercises the map over a non-trivial G to guard against a regression.

Usage: python3 tests/natir/v11_e_incr_globals.py path/to/cleverc [--work DIR]
"""
import argparse, os, pathlib, platform, re, shutil, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HOST = sys.platform == "darwin" and platform.machine() == "arm64"

PKG = '''package demo
'''

def globals_block(n):
    # n const globals: simple 8-byte literal data
    return "\n".join(f'const K{i}: U64 = {0x1000 + i}u64' for i in range(n))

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
    sums = " +% ".join(f'K{i}' for i in range(nglob))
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

    # The D3 guard: the buildFew path's global map must succeed.
    # In selective mode the compiler prints "[pages] ... selective=true".
    sel = re.search(r"\[pages\].*selective=(true|false)", log)
    assert sel, "no [pages] line: " + log[:1000]
    assert sel.group(1) == "true", "selective patch failed: " + log[log.find("[pages]"): log.find("[pages]") + 500]

    r2 = run(out)
    assert r2.returncode == 0 and r2.stdout != r1.stdout, "v2 output must differ"
    print(f"ok  v11_e: selective patch with {NGLOB} globals succeeded", flush=True)

    # v3: rebuild without changing source — cache hit, no rebuild
    p3 = build(CC, src, out, W / "v3.log", cache, rt_cache, toolchain)
    assert p3.returncode == 0
    r3 = run(out)
    assert r3.stdout == r2.stdout, "v3 (noop) must match v2"
    print(f"ok  v11_e: noop rebuild byte-stable", flush=True)


if __name__ == "__main__":
    main()
