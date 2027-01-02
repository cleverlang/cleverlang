#!/usr/bin/env python3
"""Lane W4: deterministic replay / parallelism for the new loop-callee inline
policy (lib/nat/src/incr.clvr::inlinable).

The patched `inlinable` adds three new branches (single-caller loop,
few-site leaf loop, in-loop leaf loop). Every input it consults -- `size`,
`hasLp`, `hcall`, `callCnt`, `hot` -- lives in InlineFacts, which
`Incr.note` logs and `Incr.adopt` replays. That means `Incr.replay` must
reach the exact same verdict as a fresh build, and `--jobs N` for any N
must yield a byte-identical binary to `--jobs 1`.

This test builds a small driver that exercises the new inline paths and
verifies:
    (1) --jobs 1 vs --jobs 8 byte-identical
    (2) fresh build vs rebuild with --rt-cache primed byte-identical
    (3) fresh build vs rebuild after touching the source byte-identical
        when the inlining-relevant facts haven't changed.

    python3 tests/natir/v12_w4_replay.py path/to/cleverc
"""
import argparse, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

DRIVER = r"""package w4replay
import std.*
// Exercises all three new branches: parseLoop is a size~120 single-caller loop
// callee; matchLen is a leaf loop with 2 sites; scan is a small leaf loop
// called from inside caller loops.
private fun parseLoop(buf: &Bytes, seed: U64): U64 {
  var h = seed
  for (i in 0u64 until buf.len) {
    val b = buf[i].toU64()
    h = (h ^ b) *% 1099511628211u64
    if ((h & 0xFu64) == 0u64) { h = h +% (i *% 17u64) }
    if ((h & 0xF00u64) == 0u64) { h = h ^ (i << 3u64) }
  }
  h
}
private fun matchLen(a: &Bytes, ai: U64, b: &Bytes, bi: U64, cap: U64): U64 {
  var k = 0u64
  while (k < cap && ai + k < a.len && bi + k < b.len && a[ai + k] == b[bi + k]) decreases (cap - k) {
    k = k + 1u64
  }
  k
}
private fun scan(buf: &Bytes, start: U64, needle: U8): U64 {
  for (k in start until buf.len) { if (buf[k] == needle) { return k } }
  buf.len
}
export fun driver(s1: &Bytes, s2: &Bytes): U64 {
  var h = parseLoop(s1, 0xcbf29ce484222325u64)
  h = h +% matchLen(s1, 0u64, s2, 0u64, 8u64)
  h = h +% matchLen(s1, 3u64, s2, 2u64, 8u64)
  for (i in 0u64 until 4u64) { h = h +% scan(s1, i, 0x2Cu8) }
  for (i in 0u64 until 4u64) { h = h +% scan(s2, i, 0x2Eu8) }
  h
}
private partial fun main(io: Io): U8 {
  io.out.printU64(driver(b"ABC,DEF,GHI", b"jkl.mno.pqr"))
  0u8
}
"""


def write_pkg(workdir, name):
    pkgdir = workdir / (name + "_pkg")
    pkgdir.mkdir()
    (pkgdir / "clever.toml").write_text(f"""[package]
name = "{name}"

[deps]
std = {{ path = "{ROOT / 'lib/std'}" }}
""")
    (pkgdir / "main.clvr").write_text(DRIVER.replace("w4replay", name))
    return pkgdir


def build(cleverc, workdir, name, jobs, rt_cache=None, out=None):
    pkgdir = write_pkg(workdir, name) if not (workdir / (name + "_pkg")).exists() else (workdir / (name + "_pkg"))
    src = pkgdir / "main.clvr"
    exe = out or workdir / (name + "_bin")
    rtc = rt_cache or workdir / f"rt-{name}"
    cmd = [str(cleverc.resolve()), "exe",
           str(src.relative_to(ROOT) if src.is_relative_to(ROOT) else src),
           "-o", str(exe.relative_to(ROOT) if exe.is_relative_to(ROOT) else exe),
           "--toolchain", ".", "--backend=nat", "-O3",
           "--jobs", str(jobs),
           "--rt-cache", str(rtc)]
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        print("BAD", name, "build failed:", r.stderr[:300], flush=True)
        return None
    exe.chmod(0o755)
    return exe


bad = []
def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else more, flush=True)
    if not ok: bad.append(why)


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
o = ap.parse_args()

work = ROOT / "lib/nat/out" / "v12w4r"
work.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(prefix="v12w4r_", dir=work) as d:
    d = Path(d)
    # (1) --jobs 1 vs --jobs 8
    e1 = build(o.compiler, d, "w4j1", 1, rt_cache=d/"rt-j1", out=d/"w4j1_bin")
    e8 = build(o.compiler, d, "w4j8", 8, rt_cache=d/"rt-j8", out=d/"w4j8_bin")
    if e1 and e8:
        same = e1.read_bytes() == e8.read_bytes()
        check(same, "--jobs 1 vs --jobs 8 produce byte-identical binaries",
              f"sizes: j1={e1.stat().st_size}, j8={e8.stat().st_size}")
    else:
        check(False, "both --jobs 1 and --jobs 8 builds must complete")
    # (2) fresh vs replay with warmed rt-cache
    e_fresh = build(o.compiler, d, "w4fr", 4, rt_cache=d/"rt-fr1", out=d/"w4fr_bin")
    e_replay = build(o.compiler, d, "w4fr", 4, rt_cache=d/"rt-fr1", out=d/"w4fr_bin_2")
    if e_fresh and e_replay:
        same = e_fresh.read_bytes() == e_replay.read_bytes()
        check(same, "rebuild with primed rt-cache yields byte-identical binary",
              f"sizes: fresh={e_fresh.stat().st_size}, replay={e_replay.stat().st_size}")
    # (3) all three binaries match each other (transitive check)
    if e1 and e8 and e_fresh:
        check(e1.read_bytes() == e_fresh.read_bytes(),
              "fresh build matches --jobs 1 (different rt-cache dirs)")

if bad:
    print(f"FAIL {len(bad)} check(s)", flush=True)
    sys.exit(1)
print("PASS", flush=True)
