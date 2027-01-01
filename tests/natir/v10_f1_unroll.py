#!/usr/bin/env python3
"""Check both expansion decisions. Run with a path to cleverc as the only argument."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CC = Path(sys.argv[1]).resolve()


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=180)


def body(ir, name):
    match = re.search(rf"^fun @f\d+_{name}\(.*?^}}", ir, re.M | re.S)
    assert match, f"missing function {name}"
    return match.group()


# Compare the same work with different storage and coverage. The body exceeds
# the ordinary budget at 52 trips. Its four lags all forward within the loop.
def recurrence(name, borrowed=False, size=60):
    param = ", w: &mut Array<U32, 60>" if borrowed else ""
    local = "" if borrowed else f"var w = [0u32; {size}]"
    return f"""
export fun {name}(seed: U32{param}): U32 {{
  {local}
  for (i in 0u64 until 8) {{ w[i] = seed +% i.truncU32() }}
  for (i in 8u64 until 60) {{
    val x = w[i - 5]
    val y = w[i - 3]
    val a = rotr(x, 3) ^ rotr(x, 6) ^ (x >> 2)
    val b = rotr(y, 9) ^ rotr(y, 13) ^ (y >> 4)
    w[i] = w[i - 8] +% a +% w[i - 1] +% b
  }}
  w[59]
}}
"""


def vector(name, hint=""):
    return f"""
export fun {name}(a: &mut Array<U32, 176>) {{
  {hint} for (i in 0u64 until 11) {{
    val j = 16 * i
    val x = Vec<U32, 16>.load(a, j)
    val y = x +% x
    val z = x ^ y
    val t = z +% y
    val v = t ^ x
    (v +% z).store(a, j)
  }}
}}
"""


def table(name, hint=""):
    reads = "\n".join(f"    s = s +% values[keys[8 * i + {j}]]" for j in range(8))
    return f"""
export fun {name}(values: &Array<U32, 16>, keys: &Array<U64, 88>): U32 {{
  var s = 0u32
  {hint} for (i in 0u64 until 11) {{
{reads}
  }}
  s
}}
"""


src = (recurrence("full") + recurrence("partialWrite", size=61) + recurrence("external", True)
       + vector("wide") + vector("forced", "@unroll") + table("indirect") + table("expand", "@unroll")
       + """
export fun tiny(x: U32): U32 {
  var y = x
  for (i in 0u64 until 11) { y = y *% 3 +% i.truncU32() }
  y
}
export fun keep(x: U32): U32 {
  var y = x
  @rolled for (i in 0u64 until 11) { y = y *% 3 +% i.truncU32() }
  y
}
fun main(io: Io) {
  var w = [0u32; 60]
  val x = io.args.len().truncU32()
  var a = [x; 176]
  var b = [x; 176]
  wide(a)
  forced(b)
  for (i in 0u64 until 176) { if (a[i] != b[i]) { io.out.println("wide mismatch") } }
  val keys = [1u64; 88]
  val values = [x; 16]
  if (indirect(values, keys) != expand(values, keys)) { io.out.println("table mismatch") }
  if (tiny(x) != keep(x)) { io.out.println("hint mismatch") }
  io.out.println("${full(x)} ${partialWrite(x)} ${external(x, w)}")
}
""")

with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    d = Path(tmp).relative_to(ROOT)
    source, image, ir, nat = (d / s for s in ["test.clvr", "test", "test.natir", "nat"])
    (ROOT / source).write_text(src)
    # One command-line argument seeds the eight initial elements.
    mask = (1 << 32) - 1

    def rotate(x, k):
        return ((x >> k) | (x << (32 - k))) & mask

    words = list(range(1, 9))
    for i in range(8, 60):
        x, y = words[i - 5], words[i - 3]
        a = rotate(x, 3) ^ rotate(x, 6) ^ (x >> 2)
        b = rotate(y, 9) ^ rotate(y, 13) ^ (y >> 4)
        words.append((words[i - 8] + a + words[i - 1] + b) & mask)

    for level in ["-O0", "-O2", "-O3"]:
        run(CC, "exe", source, "--toolchain", ".", "--backend=nat", level, "-o", image)
        output = run(ROOT / image, "seed").split()
        assert output == [str(words[-1])] * 3, (level, output, words[-1])
    run(CC, "natir", source, "--toolchain", ".", "-O3", "-o", ir)
    raw = (ROOT / ir).read_text()
    for name in ["wide", "indirect", "keep", "expand", "tiny"]:
        assert (" cbr " in body(raw, name)) == (name in ["wide", "indirect", "keep"]), name
    print("pass Flow pressure, indirect loads, small scalar loop and hints")
    run(CC, "exe", "lib/nat/src/main.clvr", "--toolchain", ".", "--backend=nat", "-O2", "-o", nat)
    for target in ["darwin-arm64", "linux-x86_64"]:
        opt = run(ROOT / nat, "compile-ir", ir, "-o", image, "--target", target, "-O3",
                  "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
        for name in ["full", "external", "partialWrite"]:
            assert " cbr " in body(raw, name), name
            assert (" phi " in body(opt, name)) == (name != "full"), name
        assert "__rt_memset" not in body(opt, "full")
        print("pass", target, "local recurrence, borrowed array and partial overwrite")
