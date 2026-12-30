#!/usr/bin/env python3
"""Functions with the same code share it (lib/cleverc/src/flow/nat_fold.clvr, lib/nat/src/icf.clvr), but a
function of secrets never with one of public values: exe_fold.py COMPILER [--work DIR], from the
repository root. Every pair of functions below has a constant of its own. How often the image has the
constant is how many copies of the code there are. At every level the image must be the same for one
and for twelve jobs and with --cache, and the program must print the same."""
import argparse, concurrent.futures, os, pathlib, platform, re, shutil, struct, subprocess, sys
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--work", default=f"lib/cleverc/out/fold-{os.getpid()}")
opts = ap.parse_args()
C = os.path.abspath(opts.compiler)
W = pathlib.Path(opts.work)
HOST = sys.platform == "darwin" and platform.machine() == "arm64"

# more than -O2 inlines: a function that is inlined everywhere has no code of its own to count
ROUNDS = "\n".join(f"    h = (h *% {31 + 2 * j}) ^ (h >> {7 + j})" for j in range(16))
def mix(name, params, result, k, start="x"):
    return f"""fun {name}({params}): {result} {{
  var h = {start} ^ {k}
  for (i in 0u64 until 40u64) {{
{ROUNDS}
  }}
  h
}}
"""
S, P = "Secret<U64>", "U64"
# name, copies of the code, functions (K: the constant), what main prints (two equal numbers)
CASES = [
    ("public and public", 1, lambda k: mix("a", f"x: {P}", P, k) + mix("b", f"y: {P}", P, k, "y"), "a(3)", "b(3)"),
    ("secret and public", 2, lambda k: mix("a", f"x: {S}", S, k) + mix("b", f"x: {P}", P, k), "declassify(a(3))", "b(3)"),
    ("public and secret", 2, lambda k: mix("a", f"x: {P}", P, k) + mix("b", f"x: {S}", S, k), "a(3)", "declassify(b(3))"),
    ("secret and secret", 1, lambda k: mix("a", f"x: {S}", S, k) + mix("b", f"x: {S}", S, k), "declassify(a(3))", "declassify(b(3))"),
    ("another parameter is secret", 2,
     lambda k: mix("a", f"x: {S}, y: {P}", S, k, "(x +% y)") + mix("b", f"x: {P}, y: {S}", S, k, "(x +% y)"), "declassify(a(3, 4))", "declassify(b(3, 4))"),
    ("only the result is secret", 2, lambda k: mix("a", f"x: {P}", S, k) + mix("b", f"x: {P}", P, k), "declassify(a(3))", "b(3)"),
    # the callers are the same but for what they call
    ("callers of a secret and a public function", 2,
     lambda k: mix("a0", f"x: {S}", S, 77) + mix("b0", f"x: {P}", P, 77)
     + mix("a", f"x: {S}", S, k, "(a0(x) ^ a0(x +% 1))") + mix("b", f"x: {P}", P, k, "(b0(x) ^ b0(x +% 1))"), "declassify(a(3))", "b(3)"),
    # the same after their callees are
    ("callers of equal functions", 1,
     lambda k: mix("a0", f"x: {P}", P, 78) + mix("b0", f"x: {P}", P, 78) + mix("a", f"x: {P}", P, k, "a0(x)") + mix("b", f"x: {P}", P, k, "b0(x)"),
     "a(3)", "b(3)"),
    ("functions that call each other", 1,
     lambda k: "".join(f"partial fun {p}(n: U64): U64 = if (n == 0) {k}u64 else {q}(n - 1) *% 3\npartial fun {q}(n: U64): U64 = if (n == 0) 5u64 else {p}(n - 1) +% 7\n"
                       for p, q in (("a", "a1"), ("b", "b1"))), "a(6)", "b(6)"),
    ("one generic function for two types", 1,
     lambda k: "data A(val n: U64)\ndata B(val m: U64)\n" + f"""fun <T> a(x: &T, n: U64): U64 {{
  var h = n ^ {k}
  for (i in 0u64 until 40u64) {{
{ROUNDS}
  }}
  h
}}
""", "a(A(1), 2)", "a(B(1), 2)"),
]
KS = [0x5A01 + 0x11 * j for j in range(len(CASES))]

def source():
    out, calls = "", ""
    for j, (_, _, body, x, y) in enumerate(CASES):
        # each case in names of its own
        names = {n: f"c{j}{n}" for n in ("a0", "b0", "a1", "b1", "a", "b", "A", "B")}
        def own(s):
            return re.sub(r"\b(a0|b0|a1|b1|a|b|A|B)(?=[(: ])", lambda m: names[m[1]] if m[1] in names else m[1], s)
        out += own(body(KS[j]))
        calls += f'  io.out.println("${{{own(x)}}} ${{{own(y)}}}".utf8)\n'
    return out + "partial fun main(io: Io) {\n" + calls + "}\n"

# a constant is the operand of a move (movz, movk) on arm64
def copies(image, k):
    n = 0
    for (w,) in struct.iter_unpack("<I", image[:len(image) // 4 * 4]):
        if (w & 0x1F800000) == 0x12800000 and (w >> 5 & 0xFFFF) == k and (w >> 29 & 3) in (2, 3): n += 1
    return n

def lane(level, target):
    name = f"{level} {target or 'host'}"
    d = W / name.replace(" ", "")
    d.mkdir(parents=True)
    src = d / "a.clvr"
    src.write_text(source())
    lines, bad = [], 0
    def say(ok, what):
        nonlocal bad
        bad += not ok
        lines.append(f"{'ok ' if ok else 'BAD'} {name}: {what}")
    def exe(out, *flags):
        cmd = [C, "exe", str(src), "-o", str(d / out), "--toolchain", ".", level, *flags, *(["--platform", target] if target else []), "--rt-cache", str(d / "rt")]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode: raise SystemExit(f"{name}: exit {r.returncode}: {r.stderr[:400]}")
        return (d / out).read_bytes()
    one = exe("one", "--jobs", "1")
    say(one == exe("many", "--jobs", "12"), "one job and twelve give the same image")
    say(one == exe("cold", "--cache", str(d / "c")), "a build with a cache gives the same image")
    # an edit of one of two equal functions, and back
    text = src.read_text()
    hidden = text.replace("fun c0b(y: U64): U64", f"fun c0b(y: {S}): {S}").replace("${c0b(3)}", "${declassify(c0b(3))}")
    assert hidden.count(f"{S}): {S}") == text.count(f"{S}): {S}") + 1
    for what, new, want in (("one of two equal functions differs", text.replace(f"y ^ {KS[0]}", f"y ^ {KS[0] + 0x1000}"), 1), ("they are equal again", text, 1),
                            ("one of them is secret now", hidden, 2), ("both are public again", text, 1)):
        src.write_text(new)
        warm = exe("warm", "--cache", str(d / "c"))
        say(warm == exe("clean"), f"{what}: the cached image is that of a clean build")
        if "arm64" in (target or "arm64"): say(copies(warm, KS[0]) == want, f"{what}: {want} copies of its code")
    if "arm64" in (target or "arm64"):
        for (what, want, *_), k in zip(CASES, KS):
            got = copies(one, k)
            say(got == want, f"{what}: {got} of {want} copies")
    if not target and HOST:
        r = subprocess.run([str(d / "one")], capture_output=True, text=True, timeout=20)
        rows = [x.split() for x in r.stdout.splitlines()]
        say(r.returncode == 0 and len(rows) == len(CASES) and all(len(x) == 2 and x[0] == x[1] for x in rows), "the output")
    return lines, bad

LANES = [(x, None) for x in (["-O0", "--dev", "-O2"] if HOST else [])] + [("--dev", "linux-arm64"), ("-O2", "linux-arm64"), ("--dev", "linux-x86_64")]
shutil.rmtree(W, ignore_errors=True)
total = 0
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for lines, bad in pool.map(lambda x: lane(*x), LANES):
        print("\n".join(lines), flush=True)
        total += bad
print(f"{total} checks fail" if total else "all checks pass")
if not total: shutil.rmtree(W)
sys.exit(total != 0)
