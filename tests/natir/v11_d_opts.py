#!/usr/bin/env python3
"""Lane D v11 Pass-2 unit tests (focused on what actually lands in the commit):

* 16-bit BSWAP fusion at T_I16/T_I32/T_I64 both operand orders, and the
  `(x<<8)|(x>>8)` rotate-8 canonicalisation that catches `loadBe16`'s
  expanded form. Verified end-to-end: compile a driver program that uses
  hand-rolled `(b0<<8)|b1` reads at T_I64 width, run it, check the value.
  The driver's disassembly is grepped for REV16 (arm64) / `rol $0x8, %xw` /
  `bswap` (x86-64) to confirm the backend emitted the fused form.
* Local (root, disp, width) forwarding: a driver that stores to a stack
  slot and reads back from the same (slot, offset, width) in the same block
  returns the stored value (the load is forwarded away); a read after an
  overlapping store gets the new value (forwarding correctly declined).
* __rt_memset end-to-end byte correctness is already covered in depth by
  v9_b_rt_mem.py for 0..257, 1000..1089, page boundaries, overlapping
  copies and reuse. Re-invoke it here so v11_d_opts is a one-shot gate.

    python3 tests/natir/v11_d_opts.py path/to/cleverc
"""
import argparse, os, re, shutil, subprocess, sys, tempfile, platform
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLATFORMS = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}
HERE = PLATFORMS[(platform.system(), platform.machine())]

bad = []
def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else more, flush=True)
    if not ok: bad.append(why)


def compile_driver(cleverc, workdir, src_text, name):
    pkgdir = workdir / (name + "_pkg")
    pkgdir.mkdir()
    (pkgdir / "clever.toml").write_text(f"""[package]
name = "{name}"

[deps]
std = {{ path = "{ROOT / 'lib/std'}" }}
""")
    src = pkgdir / "main.clvr"
    src.write_text(src_text)
    exe = workdir / (name + "_bin")
    r = subprocess.run([str(cleverc.resolve()), "exe",
                        str(src.relative_to(ROOT) if src.is_relative_to(ROOT) else src),
                        "-o", str(exe.relative_to(ROOT) if exe.is_relative_to(ROOT) else exe),
                        "--toolchain", ".", "--backend=nat", "-O3",
                        "--jobs", "2",
                        "--rt-cache", str(workdir / f"rt-cache-{name}")],
                       cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        check(False, f"{name}: compiles", r.stderr[:400])
        return None
    exe.chmod(0o755)
    return exe


def bswap_fusion_test(cleverc, workdir):
    """(b0<<8)|b1 read pattern at T_I64 width should compile to a single i16
    load + REV16 (arm64) or `rol r16,8` (x86-64); the extra chain of
    zext+shl+zext+or should collapse into one wide load + swap."""
    src = r"""package bswap
import std.*
// Hand-rolled BE16 at T_I64: mirrors `__net_readBE` in flow_net.clvr and the
// port extractor at natrt.clvr:2392. The OR/SHL chain is at T_I64 because of
// `.toU64()`.
private fun readBe16Wide(p: &Bytes, o: U64): U64 = (p[o].toU64() << 8) | p[o +% 1u64].toU64()
// The other operand order, which comes out of some frontends after commutation.
private fun readBe16Flipped(p: &Bytes, o: U64): U64 = p[o +% 1u64].toU64() | (p[o].toU64() << 8)
export fun driver(p: &Bytes, o: U64): U64 = readBe16Wide(p, o) +% readBe16Flipped(p, o +% 2u64)
private partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val b = b"ABCD"
  out.printU64(driver(b, 0u64))
  0u8
}
"""
    exe = compile_driver(cleverc, workdir, src, "bswap")
    if not exe:
        return
    r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=20)
    # 'ABCD' = 0x41,0x42,0x43,0x44; BE16(0)=0x4142=16706; BE16(2)=0x4344=17220; sum=33926
    check(r.returncode == 0 and r.stdout.strip() == "33926",
          "bswap driver: runs and returns 0x4142 + 0x4344 = 33926",
          f"exit {r.returncode}, stdout={r.stdout!r}")
    try:
        dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", str(exe)],
                             capture_output=True, text=True)
    except FileNotFoundError:
        check(True, "bswap driver: skipping llvm-objdump check (tool not installed)")
        return
    if dis.returncode == 0:
        txt = dis.stdout
        if HERE.endswith("arm64"):
            hits = len(re.findall(r"\brev16\b", txt))
            check(hits >= 1, f"bswap driver: REV16 present in arm64 disassembly (count={hits})")
        elif HERE == "linux-x86_64":
            hits = len(re.findall(r"\brol\b.*\b(?:0x8|\$0x8|\$8)\b", txt))
            hits += len(re.findall(r"\brorw\b|\brolw\b|\bbswap\b", txt, re.I))
            check(hits >= 1, f"bswap driver: REV16 or bswap present in x86 disassembly (count={hits})")


def forwarding_test(cleverc, workdir):
    """Same-block store-then-load to a stack slot: the load should be forwarded
    to the stored value; a read after an overlapping store must see the new
    value, never the earlier one. This is a correctness check; the perf effect
    is picked up by the app-level benchmarks."""
    src = r"""package fwd
import std.*
// Two loads from the same stack slot offset: the first is after a store of `x`,
// the second is after a store of `y` to a DIFFERENT offset (no aliasing), the
// third is after a store to the SAME offset (aliases -> no forward).
export fun fwdOk(x: U64, y: U64): U64 {
  var slot: Array<U64, 4> = [0u64; 4]
  slot[1] = x
  val a = slot[1]
  slot[2] = y
  val b = slot[1]
  slot[1] = a +% b
  val c = slot[1]
  a +% b +% c
}
private partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  // x=7, y=11 => a=7, b=7, slot[1]=14, c=14, total = 7+7+14 = 28
  out.printU64(fwdOk(7u64, 11u64))
  0u8
}
"""
    exe = compile_driver(cleverc, workdir, src, "fwd")
    if not exe:
        return
    r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=20)
    check(r.returncode == 0 and r.stdout.strip() == "28",
          "forwarding driver: runs and returns 28 (x + x + 2x = 28)",
          f"exit {r.returncode}, stdout={r.stdout!r}")


def memset_end_to_end(cleverc):
    """Re-invoke v9_b_rt_mem.py so v11_d_opts is a one-shot gate: memset bytes,
    aligned and unaligned, 0..257 + 1000..1089 + page boundaries + reuse."""
    r = subprocess.run([sys.executable, str(ROOT / "tests/natir/v9_b_rt_mem.py"), str(cleverc.resolve())],
                       capture_output=True, text=True, timeout=1800)
    ok = r.returncode == 0
    # summarise the inner test's own lines here so the outer runner shows one line per check
    for line in r.stdout.splitlines():
        if line.startswith("BAD"):
            bad.append(f"v9_b_rt_mem: {line[4:].strip()}")
    check(ok, "v9_b_rt_mem: every target/length/alignment", "see v9_b_rt_mem output" if not ok else "")


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
o = ap.parse_args()

work = ROOT / "lib/nat/out" / "v11d"
work.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(prefix="v11d", dir=work) as d:
    d = Path(d)
    bswap_fusion_test(o.compiler, d)
    forwarding_test(o.compiler, d)

memset_end_to_end(o.compiler)

sys.exit(1 if bad else 0)
