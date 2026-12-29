#!/usr/bin/env python3
"""Machine code of the native back ends (lib/nat/src/{isel,emit}_{a64,x64}*.clvr) next to LLVM's:
exe_codegen_perf.py COMPILER [--base OLD_COMPILER] [--runs N] [--no-llvm] [--no-linux] [--work DIR],
from the repository root.

The kernels below are programs of a few hot loops: the dispatch of a VM, a lexer, bit fields, conditions,
narrow integers, multiply-add and copies of a state. For each one the test checks that
  - nat -O0, -O2, -O3 and LLVM -O2 print the same, and so does Linux x86-64 and arm64 (with Docker);
  - the -O2 code has the instructions the kernel is about, a jump table for one (`br`), and none in a
    function of secrets with the same switch;
  - one job, twelve jobs and a cached build give the same image.
Then it prints the smallest cycle and instruction counts of N runs (macOS). With --base the table has the
code of another compiler too. The numbers are for reading: a busy machine cannot fail the test."""
import argparse, concurrent.futures as cf, os, pathlib, platform, re, shutil, subprocess, sys
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler")
ap.add_argument("--base")
ap.add_argument("--runs", type=int, default=7)
ap.add_argument("--no-llvm", action="store_true")
ap.add_argument("--no-linux", action="store_true")
ap.add_argument("--work", default=f"lib/cleverc/out/codegen-{os.getpid()}")
o = ap.parse_args()
C, BASE = os.path.abspath(o.compiler), o.base and os.path.abspath(o.base)
W = pathlib.Path(o.work)
shutil.rmtree(W, ignore_errors=True)
W.mkdir(parents=True)
HOST = sys.platform == "darwin" and platform.machine() == "arm64"
OBJDUMP = shutil.which("llvm-objdump") or "/opt/homebrew/opt/llvm/bin/llvm-objdump"

# ---- the kernels: (functions, the call that main prints, patterns the arm64 -O2 code must have) ----
OPS = ["a +% b", "a -% b", "a ^ b", "a & b", "a | b", "a *% 31u64", "(a << 7u32) | (a >> 57u32)", "a >> 3u32",
       "b +% 1u64", "a +% pc", "a ^ (b >> 9u32)", "a -% 77u64", "b ^ pc", "(a ^ b) +% 5u64", "a | 1u64", "a *% b"]
def switch(name, params, result, wild, start=0, more=""):
    arms = "\n".join(f"    {start + i}u8 -> {e}" for i, e in enumerate(OPS))
    return f"fun {name}({params}): {result} {{\n  when (op) {{\n{arms}\n{more}    else -> {wild}\n  }}\n}}\n"
FILL = """partial fun fill(n: U64, m: U64): Buf<U8> {
  var b = Buf<U8>()
  var s = 88172645463325252u64
  for (i in 0u64 until n) {
    s = s ^ (s << 13u32)
    s = s ^ (s >> 7u32)
    s = s ^ (s << 17u32)
    b.push((s % m).truncU8())
  }
  b
}
"""
def loop(name, body, state="var a = 1u64\n  var b = 2u64", result="a ^ b"):
    return f"""partial fun {name}(code: &Buf<U8>, n: U64): U64 {{
  {state}
  for (r in 0u64 until n) {{
    var pc = 0u64
    while (pc < code.len) {{
{body}
      pc = pc + 1u64
    }}
  }}
  {result}
}}
"""
STEP = """      val t = step(code[pc], a, b, pc)
      b = a
      a = t"""
KERNELS = {
    "vm": (switch("step", "op: U8, a: U64, b: U64, pc: U64", "U64", "a") + loop("run", STEP), 16, 260, [r"\bbr\tx"]),
    "vm-16k": None,
    "vm-1m": None,
    "sparse": (switch("step", "op: U8, a: U64, b: U64, pc: U64", "U64", "a", 60,
                      "    200u8 -> a +% 9u64\n    220u8 -> b\n    3u8 -> a ^ 5u64\n") + loop("run", STEP), 256, 260, [r"\bbr\tx"]),
    "lexer": (loop("run", """      val c = code[pc]
      if ((c >= 48u8 && c <= 57u8) || c == 95u8) { digits = digits + 1u64 }
      else if ((c >= 97u8 && c <= 122u8) || (c >= 65u8 && c <= 90u8)) { words = words + (c & 1u8).toU64() }
      else if (c == 32u8 || c == 9u8 || c == 10u8 || c == 13u8) { blank = blank + 1u64 }
      else if ((c & 64u8) != 0u8) { other = other +% pc }""",
                   "var digits = 0u64\n  var words = 0u64\n  var blank = 0u64\n  var other = 0u64",
                   "digits +% words *% 3u64 +% blank *% 5u64 +% other *% 7u64"), 128, 260, [r"\bccmp\b"]),
    "bits": (loop("run", """      val x = a ^ code[pc].toU64()
      a = ((x >> 11u32) & 0x3FFu64) +% ((x << 21u32) | (x >> 43u32))
      if ((b & 16u64) != 0u64) { b = b +% a } else { b = b ^ (a >> 5u32) }"""), 256, 260, [r"\bubfx\b", r"\b(ror|extr)\b", r"\btbn?z\b"]),
    "madd": (loop("run", """      val c = code[pc].toU64()
      a = a *% 6364136223846793005u64 +% c
      b = c -% a *% b"""), 256, 260, [r"\bmadd\b", r"\bmsub\b"]),
    "narrow": ("""partial fun butterfly(p: &mut Buf<U16>, z: U16) {
  var i = 0u64
  while (i + 8u64 < p.len) {
    val t = p[i + 8u64] *% z
    val u = p[i]
    p[i + 8u64] = u -% t
    p[i] = u +% t +% 3u16
    i = i + 1u64
  }
}
""" + """partial fun run(code: &Buf<U8>, n: U64): U64 {
  var p = Buf<U16>()
  for (i in 0u64 until code.len) { p.push(code[i].toU16()) }
  for (r in 0u64 until n) { butterfly(p, 17u16) }
  var h = 0u64
  for (i in 0u64 until p.len) { h = h *% 31u64 +% p[i].toU64() }
  h
}
""", 256, 700, []),
    "state": ("""data St(val a: U64, val b: U64, val c: U64, val d: U64, val e: U64, val f: U64)
partial fun mix(s: &St, x: U64): St = St(s.b, s.c, s.d, s.e, s.f, s.a ^ x)
""" + loop("run", """      s = mix(s, code[pc].toU64())""", "var s = St(1u64, 2u64, 3u64, 4u64, 5u64, 6u64)",
           "s.a ^ s.b *% 3u64 ^ s.c *% 5u64 ^ s.d *% 7u64 ^ s.e *% 9u64 ^ s.f"), 256, 80, [r"\bldp\b", r"\bstp\b"]),
}
# The length of a random program decides what a table is worth. A branch predictor knows the targets of a
# short one; it learns 16K operations as the branches of a chain but not as the targets of one `br`, so
# there a chain is faster (LLVM's tables lose there too); it knows nothing about a million.
SIZE = {"vm": 256, "vm-1m": 1 << 20}
for n in ("vm-16k", "vm-1m"): KERNELS[n] = KERNELS["vm"]
def program(name):
    fns, mod, reps, _ = KERNELS[name]
    size = SIZE.get(name, 1 << 14)
    reps = reps * (1 << 14) // size
    return f"""import std.io.*
{FILL}{fns}
partial fun main(io: Io): U8 {{
  val (out, err, inp, fs, clock, rng, net, args) = io
  out.printU64(run(fill({size}u64, {mod}u64), {reps}u64))
  0u8
}}
"""
# the switch of `vm` in a function of secrets, on a public value: no table, no indirect branch
SECRET = "import std.io.*\n" + switch("step", "op: U8, a: Secret<U64>, b: Secret<U64>, pc: U64", "Secret<U64>", "a") + """
partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  var a: Secret<U64> = 1u64
  var b: Secret<U64> = 2u64
  for (i in 0u64 until 100u64) {
    val t = step(((i *% 7u64) % 17u64).truncU8(), a, b, i)
    b = a
    a = t
  }
  out.printU64(declassify(a))
  0u8
}
"""
PUBLIC = SECRET.replace("Secret<U64>", "U64").replace("declassify(a)", "a")

# ---- building and running ----
bad = []
def say(ok, what, detail=""):
    print(("ok   " if ok else "FAIL ") + what + ("" if ok else f"  {detail}"), flush=True)
    if not ok: bad.append(what)
def sh(*a, **k): return subprocess.run([str(x) for x in a], capture_output=True, text=True, timeout=600, **k)
def exe(cc, src, out, *flags):
    r = sh(cc, "exe", src, "-o", out, "--toolchain", ".", "--backend=nat", "--rt-cache", W / ("rt-base" if cc == BASE else "rt"), *flags)
    return "" if r.returncode == 0 else (r.stderr or r.stdout)[:400]
def llvm(src, stem, target="darwin-arm64"):
    r = sh(C, "bundle", src, "-o", f"{stem}.b", "--toolchain", ".", "--platform", target, "--standalone-opt")
    if r.returncode: return (r.stderr or r.stdout)[:400]
    for l in ("-O2", "-O3"):
        r = sh("sh", "lib/cleverc/scripts/link-llvm.sh", l, f"{stem}.b.ll", f"{stem}.llvm{l}")
        if r.returncode: return r.stderr[:400]
    return ""
def code(f): return sh(OBJDUMP, "-d", "--no-show-raw-insn", f).stdout
def tables(f): return len(re.findall(r"\bbr\tx1[67]\b|\bjmpq\t\*%r", code(f)))

for d in ("rt", "rt-base"): (W / d).mkdir()
names = list(KERNELS)
for n in names: (W / f"{n}.clvr").write_text(program(n))
(W / "secret.clvr").write_text(SECRET)
(W / "public.clvr").write_text(PUBLIC)

def build(n):
    src, stem = W / f"{n}.clvr", W / n
    why = [exe(C, src, f"{stem}.nat{l}", l) for l in ("-O0", "-O2", "-O3")]
    if BASE: why.append(exe(BASE, src, f"{stem}.base-O2", "-O2"))
    if HOST and not o.no_llvm: why.append(llvm(src, stem))
    why += [exe(C, src, f"{stem}.linux-{t}", "-O2", "--platform", f"linux-{t}") for t in ("x86_64", "arm64")]
    return n, " / ".join(w for w in why if w)
built = True
with cf.ThreadPoolExecutor(4) as pool:
    for n, why in pool.map(build, [*names, "secret", "public"]):
        if why: built = False; say(False, f"{n} builds", why)
if not built: sys.exit(1)

want = {}
VARIANTS = ["nat-O0", "nat-O2", "nat-O3"] + (["base-O2"] if BASE else []) + (["llvm-O2", "llvm-O3"] if HOST and not o.no_llvm else [])
for n in [*names, "secret", "public"]:
    if not HOST: break
    outs = {v: sh(W / f"{n}.{v}") for v in VARIANTS}
    want[n] = outs["nat-O0"].stdout
    say(want[n] != "" and all(r.returncode == 0 and r.stdout == want[n] for r in outs.values()),
        f"{n}: {', '.join(VARIANTS)} print the same", {v: (r.returncode, r.stdout[:40]) for v, r in outs.items()})

# ---- the instructions ----
for n in names:
    text = code(W / f"{n}.nat-O2") if HOST else code(W / f"{n}.linux-arm64")
    missing = [p for p in KERNELS[n][3] if not re.search(p, text)]
    say(not missing, f"{n}: the arm64 code has {len(KERNELS[n][3])} expected instruction kinds", missing)
for t in ("linux-x86_64", "linux-arm64"):
    pub, sec = tables(W / f"public.{t}"), tables(W / f"secret.{t}")
    say(pub == sec + 1, f"{t}: the public switch is a jump table, the one of secrets is not", (pub, sec))

# ---- the same image each time ----
src = W / "vm.clvr"
for t in ("linux-x86_64", "darwin-arm64"):
    imgs = []
    for d, flags in (("j1", ["--jobs", "1"]), ("j12", ["--jobs", "12"]), ("c1", ["--cache", W / f"cache-{t}"]), ("c2", ["--cache", W / f"cache-{t}"])):
        (W / d).mkdir(exist_ok=True)
        why = exe(C, src, W / d / "vm", "-O2", "--platform", t, *flags)
        imgs.append(why or (W / d / "vm").read_bytes())
    say(isinstance(imgs[0], bytes) and all(i == imgs[0] for i in imgs), f"{t}: --jobs 1, --jobs 12, a clean and a cached build are identical")

# ---- Linux ----
if o.no_linux or not shutil.which("docker") or sh("docker", "info").returncode: print("skip Linux: no Docker")
else:
    every = [*names, "secret", "public"]
    for t, p in (("x86_64", "linux/amd64"), ("arm64", "linux/arm64")):
        r = sh("docker", "run", "--rm", "--platform", p, "-v", f"{W.resolve()}:/w:ro", "alpine", "sh", "-c",
               "for n in " + " ".join(every) + f"; do echo $n $(/w/$n.linux-{t}); done")
        got = dict(l.split(" ", 1) for l in r.stdout.splitlines() if " " in l)
        say(r.returncode == 0 and all(want.get(n, got.get(n, "")).strip() == got.get(n) for n in every), f"Linux {t} prints the same", r.stderr[:200] or got)

# ---- cycles ----
if HOST:
    cols = [v for v in VARIANTS if v != "nat-O0"]
    print(f"\nMcycles / Minstructions, least of {o.runs} runs\n{'':7}" + "".join(f"{v:>18}" for v in cols))
    for n in names:
        best = {v: [1 << 62, 1 << 62] for v in cols}
        for _ in range(o.runs):
            for v in cols:
                e = sh("/usr/bin/time", "-l", W / f"{n}.{v}").stderr
                for k, unit in enumerate(("cycles elapsed", "instructions retired")):
                    m = re.search(rf"(\d+)\s+{unit}", e)
                    if m: best[v][k] = min(best[v][k], int(m[1]))
        print(f"{n:7}" + "".join(f"{best[v][0] / 1e6:>10.2f} /{best[v][1] / 1e6:6.1f}" for v in cols), flush=True)
    print(f"{'bytes':7}" + "".join(f"{sum((W / f'{n}.{v}').stat().st_size for n in names):>18}" for v in cols))
print(f"\n{len(bad)} failed" if bad else "\nall checks pass")
if not bad: shutil.rmtree(W, ignore_errors=True)
sys.exit(1 if bad else 0)
