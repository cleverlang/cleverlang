#!/usr/bin/env python3
"""NatIR for linux-x86_64, portable and with --cpu=v3: exe_x64_cpu.py COMPILER [--work DIR], from the repository root.

Programs: random loops over many 64-bit words (rotations, shifts by variables, and-not, products with both halves,
chains of carries and borrows), so that registers run out and carries cross other work. Each must print what the
model below computes, at -O0 to -O3 and with --cpu=v3 at -O2 and -O3. On other machines than Linux x86-64 the
images are built, not run, and the host's own code runs instead.

Code: a portable image must not have one VEX-coded BMI1 or BMI2 instruction, a v3 image must have each kind that --cpu=v3 adds. (Needs
objdump or llvm-objdump; without them this part is skipped, and says so.)

Command line: --cpu where it does not belong, unknown CPUs, and a cache that both kinds of build share."""
import argparse, concurrent.futures as cf, os, pathlib, platform, random, re, shutil, subprocess, sys

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler")
ap.add_argument("--work", default=f"lib/cleverc/out/x64-cpu-{os.getpid()}")
opts = ap.parse_args()
C, W = os.path.abspath(opts.compiler), pathlib.Path(opts.work)
LINUX = sys.platform == "linux" and platform.machine() == "x86_64"
FLAGS = set(re.search(r"^flags\s*:(.*)$", open("/proc/cpuinfo").read(), re.M)[1].split()) if LINUX else set()
V3 = {"avx", "avx2", "bmi1", "bmi2", "f16c", "fma", "abm", "movbe"} <= FLAGS
M = (1 << 64) - 1
bad = 0

def check(name, ok, note=""):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name + (f": {note}" if note else ""), flush=True)

# ---- programs and what they compute ----
def program(seed):
    """source of `fun kSEED(n: U64): U64`, and the function in Python"""
    r = random.Random(seed)
    words = r.choice([5, 9, 16, 25])
    src, ops = [], []
    fresh = 0
    for _ in range(r.randrange(20, 70)):
        kind = r.choice("rrxxnnsSpcccb")
        a, b, c, d = (r.randrange(words) for _ in range(4))
        k = r.randrange(1, 64)
        if kind == "r":
            src.append(f"w{d} = w{a} ^ rotl(w{b}, {k}u32)")
            ops.append(lambda w, a=a, b=b, d=d, k=k: w.__setitem__(d, w[a] ^ (((w[b] << k) | (w[b] >> (64 - k))) & M)))
        elif kind == "x":
            src.append(f"w{d} = (w{a} ^ w{b}) +% w{c}")
            ops.append(lambda w, a=a, b=b, c=c, d=d: w.__setitem__(d, ((w[a] ^ w[b]) + w[c]) & M))
        elif kind == "n":
            src.append(f"w{d} = w{a} ^ ((w{b} ^ 0xFFFFFFFFFFFFFFFF) & w{c})")
            ops.append(lambda w, a=a, b=b, c=c, d=d: w.__setitem__(d, w[a] ^ (~w[b] & w[c] & M)))
        elif kind in "sS":
            op = "<<" if kind == "s" else ">>"
            src.append(f"w{d} = w{a} +% (w{b} {op} (w{c} & 63))")
            ops.append(lambda w, a=a, b=b, c=c, d=d, left=kind == "s":
                       w.__setitem__(d, (w[a] + (w[b] << (w[c] & 63) if left else w[b] >> (w[c] & 63))) & M))
        elif kind == "p":
            e = (d + 1) % words
            src.append(f"val lo{fresh} = w{a} *% w{b}\n    val hi{fresh} = mulHi(w{a}, w{b})\n    w{d} = w{c} ^ lo{fresh}\n    w{e} = w{e} +% hi{fresh}")
            def product(w, a=a, b=b, c=c, d=d, e=e):
                p = w[a] * w[b]
                w[d] = w[c] ^ (p & M)
                w[e] = (w[e] + (p >> 64)) & M
            ops.append(product)
        else:
            # a sum (difference) of several words, with other work between the links in half of them
            n, sub, mixed = r.randrange(2, 5), kind == "b", r.random() < 0.5
            xs, ys = [r.randrange(words) for _ in range(n)], [r.randrange(words) for _ in range(n)]
            f, lines, carry = "subBorrow" if sub else "addCarry", [], "false"
            for q in range(n):
                y = f"w{ys[q]} *% w{a}" if mixed else f"w{ys[q]}"
                lines.append(f"val (s{fresh}_{q}, c{fresh}_{q}) = {f}(w{xs[q]}, {y}, {carry})")
                carry = f"c{fresh}_{q}"
            lines += [f"w{(d + q) % words} = s{fresh}_{q}" for q in range(n)]
            lines.append(f"w{c} = w{c} +% (if ({carry}) 1 else 0)")
            src.append("\n    ".join(lines))
            def chain(w, n=n, sub=sub, mixed=mixed, xs=xs, ys=ys, a=a, c=c, d=d):
                carry, out = 0, []
                for x, y in zip(xs, ys):
                    y = w[y] * w[a] & M if mixed else w[y]
                    t = w[x] - y - carry if sub else w[x] + y + carry
                    out.append(t & M)
                    carry = int(t < 0 or t > M)
                for q in range(n): w[(d + q) % words] = out[q]
                w[c] = (w[c] + carry) & M
            ops.append(chain)
        fresh += 1
    init = [r.getrandbits(64) for _ in range(words)]
    text = (f"partial fun k{seed}(n: U64): U64 {{\n" + "".join(f"  var w{i} = {v:#x}u64 +% n\n" for i, v in enumerate(init))
            + "  for (i in 0u64 until n) {\n    w0 = w0 ^ i\n    " + "\n    ".join(src) + "\n  }\n  var h = 0u64\n"
            + "".join(f"  h = (h ^ w{i}) *% 0x100000001b3u64\n" for i in range(words)) + "  h\n}\n")
    def model(n):
        w = [(v + n) & M for v in init]
        for i in range(n):
            w[0] ^= i
            for f in ops: f(w)
        h = 0
        for x in w: h = ((h ^ x) * 0x100000001B3) & M
        return h
    return text, model

SEEDS = range(1, 49)
PROGRAMS = [program(s) for s in SEEDS]
SOURCE = ("".join(t for t, _ in PROGRAMS) + "partial fun main(io: Io) {\n  val n = io.args.len() +% 7\n"
          + "".join(f'  io.out.println("${{k{s}(n)}} ${{k{s}(n *% 5)}}".utf8)\n' for s in SEEDS) + "}\n")
# (the arguments do not count the program itself)
WANT = "".join(f"{m(7)} {m(35)}\n" for _, m in PROGRAMS)

def exe(out, *flags):
    r = subprocess.run([C, "exe", str(W / "p.clvr"), "-o", str(W / out), "--backend=nat", "--toolchain", ".", "--jobs", "2", "--rt-cache", str(W / "rt"), *flags],
                       capture_output=True, text=True)
    return r.returncode, (r.stderr + r.stdout).strip()

shutil.rmtree(W, ignore_errors=True)
W.mkdir(parents=True)
(W / "p.clvr").write_text(SOURCE)
X64 = ["--platform", "linux-x86_64"]
BUILDS = {**{f"x64{l}": [*X64, l] for l in ("-O0", "-O1", "-O2", "-O3")}, **{f"v3{l}": [*X64, l, "--cpu=v3"] for l in ("-O2", "-O3")}}
if not LINUX: BUILDS |= {f"host{l}": [l] for l in ("-O0", "-O2", "-O3")}
with cf.ThreadPoolExecutor(3) as pool:
    for name, (code, log) in zip(BUILDS, pool.map(lambda n: exe(n, *BUILDS[n]), BUILDS)):
        if code: check(f"{name} builds", False, log[:300])
        elif name.startswith("v3") and LINUX and not V3: print(f"skip {name}: this CPU lacks x86-64-v3")
        elif LINUX or name.startswith("host"):
            r = subprocess.run([str(W / name)], capture_output=True, text=True, timeout=60)
            got, want = r.stdout.splitlines(), WANT.splitlines()
            wrong = [str(s) for s, g, w in zip(SEEDS, got, want) if g != w]
            check(f"{name} prints what the model says", r.returncode == 0 and len(got) == len(want) and not wrong, f"{len(SEEDS)} loops" if not wrong else "wrong: k" + ", k".join(wrong))

# ---- instructions ----
BMI = ("andn", "rorx", "shlx", "shrx", "sarx", "mulx", "bzhi", "bextr", "blsr", "blsi", "blsmsk", "pdep", "pext")      # (portable images have lzcnt, tzcnt and popcnt)
dump = shutil.which("objdump") if LINUX else next((p for p in ("/opt/homebrew/opt/llvm/bin/llvm-objdump", shutil.which("llvm-objdump")) if p and os.path.exists(p)), None)
if not dump: print("skip the instructions: no objdump")
else:
    for name in (n for n in BUILDS if not n.startswith("host")):
        if not (W / name).exists(): continue
        text = subprocess.run([dump, "-d", "--no-show-raw-insn", str(W / name)], capture_output=True, text=True).stdout
        seen = {k: n for k in BMI if (n := len(re.findall(rf"\t{k}[lq]?\s", text)))}
        if name.startswith("x64"): check(f"{name} is portable", "\tret" in text and not seen, str(seen or "no BMI instruction"))
        else: check(f"{name} uses BMI1 and BMI2", {"andn", "rorx", "shlx", "shrx", "mulx"} <= set(seen), str(seen))

# ---- the command line, and a cache for both ----
for why, flags, part in (("on arm64", ["--platform", "linux-arm64", "--cpu=v3"], "--cpu belongs to"), ("an unknown one", [*X64, "--cpu=v5"], "unknown CPU v5"),
                         ("without a name", [*X64, "--cpu"], "missing value for --cpu")):
    code, log = exe("no", *flags)
    check(f"--cpu {why} is refused", code != 0 and part in log, log[:120])
same = lambda a, b: (W / a).read_bytes() == (W / b).read_bytes()
for name, flags in (("a", []), ("b", ["--cpu", "v3"]), ("c", ["--cpu=x86-64"]), ("d", ["--cpu=x86-64-v3"])):
    code, log = exe(name, *X64, "-O2", "--cache", str(W / "cache"), *flags)
    check(f"with a cache, {flags or 'no --cpu'}: the clean image", code == 0 and same(name, "v3-O2" if name in "bd" else "x64-O2"), log[:120])
code, log = exe("n", *X64, "-O2", "--cpu=native")
if LINUX: check("--cpu=native is this machine", code == 0 and same("n", "v3-O2" if V3 else "x64-O2"), log[:120])
else: check("--cpu=native needs a Linux x86-64 host", code != 0 and "needs a linux-x86_64 host" in log, log[:120])
if not bad: shutil.rmtree(W)
print("all passed" if not bad else f"{bad} FAILED (kept: {W})")
sys.exit(bad != 0)
