#!/usr/bin/env python3
"""The fills and copies of lib/nat's runtime at every small size and alignment (v9_b_rt_mem.clvr), and their
code: x86-64 writes 16 bytes at a time in __rt_zeroed and __rt_memcpy, arm64 uses no vector register there.

    python3 tests/natir/v9_b_rt_mem.py path/to/cleverc                 # build, look at the code, run here
    python3 tests/natir/v9_b_rt_mem.py path/to/cleverc --keep DIR      # and leave the images of all targets in DIR
    python3 tests/natir/v9_b_rt_mem.py --images DIR                    # only run the images of this machine in DIR
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}[platform.system(), platform.machine()]
PARTS = ["zeroed", "memcpy", "memmove", "calloc after free"]
MAIN = """fun @main(i64,i64): i64 noinline {
b0:
  %0 = param i64 #0
  %1 = const i64 #1
  %2 = sub i64 %0, %1
  %3 = call i64 @__t_part %2
  ret %3
}
"""
bad = []


def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else more, flush=True)
    if not ok:
        bad.append(why)


def bodies(image, listing, x64):
    """the code of each function: its bytes up to the next one"""
    data = image.read_bytes()
    at = sorted((int(a, 16), n) for a, n in (l.split() for l in listing.splitlines()))
    # (the map counts from the start of the text in an ELF image, and from 4 GiB in a Mach-O one)
    base = 0xB0 if x64 else -(1 << 32)
    ends = [a for a, _ in at[1:]] + [at[-1][0]]
    return {n: data[a + base:e + base] for (a, n), e in zip(at, ends)}


def code(name, image, listing, x64):
    f = bodies(image, listing, x64)
    if not x64:
        for n in ["__rt_zeroed", "__rt_memcpy"]:
            words = [int.from_bytes(f[n][i:i + 4], "little") for i in range(0, len(f[n]), 4)]
            # loads and stores with bit 26 set are those of vector registers, 0x0e000000 are vector operations
            check(not any((w & 0x0E000000) == 0x0C000000 or (w & 0x0E000000) == 0x0E000000 for w in words), f"{name}: {n} without vector registers")
        return
    # movdqu [m], xmm / movdqu xmm, [m]; mov qword [m], imm32
    stores = {n: len(re.findall(rb"\xf3[\x40-\x4f]?\x0f\x7f", f[n], re.S)) for n in f}
    loads = {n: len(re.findall(rb"\xf3[\x40-\x4f]?\x0f\x6f", f[n], re.S)) for n in f}
    words = len(re.findall(rb"[\x48\x49]\xc7[\x00-\x07\x40-\x47]", f["__rt_zeroed"], re.S))
    # 16 for the sizes from 32 on, and the 6 words of the sizes 8 .. 31
    check((stores["__rt_zeroed"], loads["__rt_zeroed"], words) == (16, 0, 6), f"{name}: __rt_zeroed is packed", (stores["__rt_zeroed"], words))
    check((stores["__rt_memcpy"], loads["__rt_memcpy"]) == (8, 8), f"{name}: __rt_memcpy is packed", (stores["__rt_memcpy"], loads["__rt_memcpy"]))
    for n in ["__rt_memmove", "__rt_copy"]:
        check(n not in f or stores[n] + loads[n] == 0, f"{name}: {n} is left alone")


def run(images):
    with ThreadPoolExecutor(4) as ex:
        jobs = [(i, k, ex.submit(subprocess.run, [i, *["x"] * k], capture_output=True, text=True, timeout=300)) for i in images for k in range(len(PARTS))]
        for i, k, j in jobs:
            check(j.result().returncode == 0, f"{i.name}: {PARTS[k]}", f"exit {j.result().returncode}: {j.result().stdout.strip()}")


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path, nargs="?")
ap.add_argument("--keep", type=Path)
ap.add_argument("--images", type=Path)
o = ap.parse_args()
if o.images:
    run(sorted(o.images.resolve().glob(f"rtmem.{HERE}*")))
    sys.exit(bool(bad))
(ROOT / "lib/nat/out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="v9b", dir=ROOT / "lib/nat/out") as d:
    d = Path(d).relative_to(ROOT)
    subprocess.run([o.compiler.resolve(), "exe", "lib/nat/src/main.clvr", "-o", d / "nat", "--toolchain", "."], cwd=ROOT, check=True)
    (ROOT / d / "nat").chmod(0o755)
    (ROOT / d / "rt").write_bytes((ROOT / "lib/nat/rt/natrt.clvr").read_bytes() + (ROOT / "tests/natir/v9_b_rt_mem.clvr").read_bytes())
    (ROOT / d / "main.natir").write_text(MAIN)
    images = []
    for target, more in [("darwin-arm64", ["-O2"]), ("darwin-arm64", ["-O3"]), ("linux-arm64", ["-O2"]), ("linux-x86_64", ["-O2"]),
                         ("linux-x86_64", ["-O3"]), ("linux-x86_64", ["-O2", "--cpu=v3"]), ("linux-x86_64", ["-O2", "--regalloc=linear"])]:
        exe = d / ("rtmem." + target + "".join(m.replace("--", "-") for m in more))
        r = subprocess.run([ROOT / d / "nat", "compile-ir", d / "main.natir", "-o", exe, "--target", target, *more, "--verify", "--map", "--no-rt-cache", "--rt", d / "rt"],
                           cwd=ROOT, capture_output=True, text=True)
        check(r.returncode == 0, f"{exe.name}: compiles", r.stderr)
        if r.returncode == 0:
            (ROOT / exe).chmod(0o755)
            code(exe.name, ROOT / exe, r.stdout, target == "linux-x86_64")
            images.append(ROOT / exe)
    run([i for i in images if i.name.startswith("rtmem." + HERE)])
    if o.keep:
        o.keep.mkdir(parents=True, exist_ok=True)
        for i in images:
            shutil.copy(i, o.keep / i.name)
sys.exit(bool(bad))
