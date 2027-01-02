#!/usr/bin/env python3
"""Run with cleverc and optionally a v9_a_replay compiler as the second argument."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TEST = Path("tests/natir")
CC = Path(sys.argv[1]).resolve()
MASK = (1 << 64) - 1


def run(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True, timeout=240)


def checksum(a, b=None):
    t = [0] * 8
    for i in range(4):
        carry = 0
        for j in range(0 if b else i + 1, 4):
            p = a[i] * (b or a)[j]
            carry, t[i+j] = divmod(t[i+j] + (p & MASK) + carry, 1 << 64)
            if b:
                t[i+j+1] = (t[i+j+1] + (p >> 64)) & MASK
        t[i+4] = (t[i+4] + carry) & MASK if b else carry
    h = 0
    for v in t:
        h = ((h * 31) & MASK) ^ v
    return h


def oracle():
    x = MASK
    for i in range(96):
        a = [x, (x + 1) & MASK, MASK ^ x, x * 7 & MASK]
        b = [x, MASK ^ x, x * 11 & MASK, (x - 1) & MASK]
        lanes = (i * x & 255) | ((i * (i - 1) // 2 & 255) << 16)
        yield f"{checksum(a,b)} {checksum(a)} {lanes}"
        x = (x * 6364136223846793005 + 1) & MASK


def body(ir, name):
    match = re.search(rf"^fun @f\d+_{name}\(.*?^}}", ir, re.M | re.S)
    assert match, name
    return match.group()


with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    work = Path(tmp).relative_to(ROOT)
    mem = work / "main.clvr"
    shutil.copyfile(ROOT / TEST / "v12_w2_memory.clvr", ROOT / mem)
    dep = os.path.relpath(ROOT / "lib/nat/src", tmp)
    (ROOT / work / "clever.toml").write_text(f'[deps]\nnat = {{ path = "{dep}" }}\n')
    loops = TEST / "v12_w2_loops.clvr"
    exe, driver, ir = (work / x for x in ("test", "nat", "loops.ir"))
    flags = ("--toolchain", ".", "--backend=nat", "--rt-cache", work / "rt")
    for level in ("-O0", "-O2", "-O3"):
        run(CC, "exe", loops, *flags, level, "-o", exe)
        assert run(ROOT / exe).splitlines() == list(oracle()), level
        run(CC, "exe", mem, *flags, level, "-o", exe)
        assert run(ROOT / exe) == "ok\n", level
        print("pass", level, "products, triangular carries, packed result and memory")
    run(CC, "exe", "lib/nat/src/main.clvr", *flags, "-O2", "-o", driver)
    run(CC, "natir", loops, "--toolchain", ".", "-O3", "-o", ir)
    for target in ("darwin-arm64", "linux-x86_64"):
        opt = run(ROOT / driver, "compile-ir", ir, "-o", exe, "--target", target,
                  "-O3", "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
        for name in ("product", "triangle"):
            code = body(opt, name)
            assert "slotaddr" not in code and " cbr " not in code and " adc " in code, name
        code = body(opt, "lanes")
        assert " lshr " not in code and code.count(" phi i64 ") >= 3
        assert code.index(" or i64 ") > code.rindex(" cbr ")
        if len(sys.argv) == 3:
            for source in (loops, mem):
                run(Path(sys.argv[2]).resolve(), "exe", source, "--toolchain", ".", "--backend=nat",
                    "--platform", target, "-O3", "--rt-cache", work / ("rt-" + target), "-o", exe)
        print("pass", target, "scalarized slots, split phis, exit reconstruction")
