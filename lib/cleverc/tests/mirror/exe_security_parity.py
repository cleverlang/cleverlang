#!/usr/bin/env python3
"""Hardening of executables that lib/nat makes (lib/nat/src/scrub.clvr, src/flow/nat_secure.clvr,
rt/flow_sandbox.clvr): exe_security_parity.py COMPILER [--no-linux] [--only PARTS] [--work DIR], from the root.
Secret erasure, --dit, constant time of lib/crypto, --sandbox, @limits and stack bounds, caches.
exe_security_probe.c looks at the finished images from outside: on macOS as an inserted library,
on Linux (docker) as a ptrace parent. Without either, what needs it is reported as skipped."""
import argparse, concurrent.futures as cf, os, pathlib, re, shutil, struct, subprocess, sys, time
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--only", default="")
ap.add_argument("--no-linux", action="store_true")
ap.add_argument("--work", default=f"lib/cleverc/out/security-{os.getpid()}")
opts = ap.parse_args()
C = os.path.abspath(opts.compiler)
W = pathlib.Path(opts.work); shutil.rmtree(W, ignore_errors=True); W.mkdir(parents=True)
MAC = sys.platform == "darwin"
HERE = pathlib.Path(__file__).parent
passed, failed, skipped = 0, [], []

def check(name, ok, note=""):
    global passed
    if ok: passed += 1
    else: failed.append(name)
    print(("ok   " if ok else "FAIL ") + name + (f"  {note}" if note else ""), flush=True)
def skip(name): skipped.append(name); print("skip " + name, flush=True)
def sh(args, **kw):
    kw.setdefault("timeout", 300)
    return subprocess.run([str(a) for a in args], capture_output=True, text=True, **kw)
def cleverc(src, out, *flags): return sh([C, "exe", src, "-o", out, "--toolchain", ".", *flags])
def build(src, out, *flags):
    r = cleverc(src, out, *flags)
    if r.returncode: check(f"build {out.name} {' '.join(flags)}", False, (r.stderr + r.stdout)[:400])
    return r.returncode == 0
def program(name, text): p = W / f"{name}.clvr"; p.write_text(text); return p

HEAD = "fun main(io: Io): U8 {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n"
KEY = "[0x0123456789abcdefu64, 0xfedcba9876543210u64, 0x0f1e2d3c4b5a6978u64, 0x8796a5b4c3d2e1f0u64]"
WAIT = "  inp.read(line)\n"
def residue(src, fn): return pathlib.Path(src).read_text() + HEAD + f"""  var line = Bytes.zeros(1)
  var key: Array<Secret<U64>, 4> = {KEY}
  var digest: Array<Secret<U64>, 4> = [0, 0, 0, 0]
  {fn}(digest, key)
  out.println(b"done")
{WAIT}  out.println("${{declassify(digest[0])}}".utf8)
  0u8
}}
"""
# `main` is public; `rounds` is called by it and by `outer`, which is secret
DIT = """fun rounds(k: Secret<U64>, n: U64): Secret<U64> {
  var x = k
  for (i in 0u64 until n) { x = (x ^ (x >> 7u32)) *% 0x100000001b3u64 +% i }
  x
}
fun outer(k: Secret<U64>, few: U64, n: U64): Secret<U64> {
  var x = rounds(k, few)
  for (i in 0u64 until n) { x = (x ^ (x >> 9u32)) *% 0x100000001b3u64 +% i }
  x
}
fun size(b: &Bytes): U64 {
  var n = 0u64
  for (j in 0u64 until b.len) { n = n *% 10 +% (b[j] - 48u8).toU64() }
  n
}
""" + HEAD + """  var line = Bytes.zeros(1)
  val n = size(args.bytes(0))
  out.println(b"a")
  inp.read(line)
  val x = rounds(args.len(), n)
  out.println(b"b")
  inp.read(line)
  val y = outer(x, 10u64, n)
  out.println("${declassify(y)}".utf8)
  inp.read(line)
  0u8
}
"""
zero = program("zero", residue("tests/sec/zeroize.clvr", "seal"))
deep = program("deep", residue("tests/sec/zeroize_deep.clvr", "sealDeep"))
dit = program("dit", DIT)

# ---- lib/crypto: known answers of tests/crypto/*.expect as programs ----
SHAPES = {   # function: (file, results, parameters after them)
    "x25519": ("x25519", ["S32"], ["S32", "P32"]), "x25519_base": ("x25519", ["P32"], ["S32"]), "x25519_iter": ("x25519", ["S32"], ["U32"]),
    "aes128_expand": ("aes", ["S176"], ["S16"]), "aes128_expand_dec": ("aes", ["S176"], ["S176"]),
    "aes128_encrypt": ("aes", ["S16"], ["S176", "S16"]), "aes128_decrypt": ("aes", ["S16"], ["S176", "S16"]),
    "aes128_ctr32": ("aes", ["B"], ["B", "S176", "P16"]),
    "chacha20poly1305_seal": ("chacha20poly1305", ["B", "P16"], ["S32", "P12", "B", "B"])}
# no branch on the output either: it is printed by code that runs with DIT
HEX = """fun digit(x: U8): U8 = x + 48u8 + (x + 118u8) / 128u8 * 39u8
fun hex(b: &mut Buf<U8>, x: U8) { b.push(digit(x / 16u8)); b.push(digit(x & 15u8)) }
"""
def vectors(name):
    out, lines = [], pathlib.Path(f"tests/crypto/{name}.expect").read_text().splitlines()
    for j, line in enumerate(lines):
        if not line.startswith(">>>"): continue
        fn, *rest = line[4:].split(" ")
        args = [[int(x) for x in a[1:-1].split(",") if x] if a[0] == "[" else int(a) for a in rest]
        want, k = [], j + 2
        while k < len(lines) and " = [" in lines[k]: want.append([int(x) for x in lines[k].split(" = ")[1][1:-1].split(",") if x.strip()]); k += 1
        if want: out.append((fn, args, want))   # the rest expect a refusal
    return out
def value(name, shape, v, flip=False):
    if shape == "U32": return f"  val {name} = {v}u32\n"
    if shape == "B":
        s = f"  var {name} = Bytes.zeros({len(v)})\n"
        return s + "".join(f"  {name}[{j}] = {x}u8\n" for j, x in enumerate(v) if x)
    n, ty = int(shape[1:]), "Secret<U8>" if shape[0] == "S" else "U8"
    s = f"  var {name}: Array<{ty}, {n}> = [" + ", ".join(f"{x}u8" for x in v) + "]\n"
    # the second run of the constant-time test has another key of the same length
    if flip and shape[0] == "S": s += f"  for (i in 0u64 until {n}u64) {{ {name}[i] = {name}[i] ^ flip }}\n"
    return s
def case(k, fn, args, flip=False):
    _, outs, ins = SHAPES[fn]
    s = f"fun case{k}(b: &mut Buf<U8>, flip: U8) {{\n"
    names = []
    for j, shape in enumerate(outs + ins):
        s += value(f"a{j}", shape, args[j], flip); names.append(f"a{j}")
    s += f"  {fn}({', '.join(names)})\n"
    for j, shape in enumerate(outs):
        x = f"a{j}[i]"
        s += f"  for (i in 0u64 until {len(args[j])}u64) {{ hex(b, {'declassify(' + x + ')' if shape[0] == 'S' else x}) }}\n"
    return s + "  b.push(10u8)\n}\n"
def answers(name, cases, flip=False):
    d = W / name; d.mkdir()
    (d / "clever.toml").write_text(f'[package]\nname = "kat"\n\n[deps]\ncrypto = {{ path = "{os.path.relpath("lib/crypto", d)}" }}\n')
    (d / "main.clvr").write_text("package kat\nimport crypto.ec.*\nimport crypto.aead.*\n" + HEX + "".join(case(k, fn, a, flip) for k, (fn, a, _) in enumerate(cases)) + HEAD +
        "  var b = Buf<U8>()\n  val word = args.bytes(0)\n  val flip = if (args.len() == 0) 0u8 else word[0]\n" + "".join(f"  case{k}(b, flip)\n" for k in range(len(cases))) + "  out.write(b)\n  0u8\n}\n")
    return d / "main.clvr"
KAT = {}
for name in ["x25519", "chacha20poly1305", "aes"]:
    vs = [v for v in vectors(name) if v[0] in SHAPES]
    if name == "x25519": vs = [v for v in vs if v[0] != "x25519"][:5] + [v for v in vs if v[0] == "x25519"][:12]
    want = "".join("".join("".join(f"{x:02x}" for x in w) for w in want) + "\n" for _, _, want in vs)
    first = {}
    for v in vs: first.setdefault(v[0], v)
    # RFC 7748 6.1 and RFC 8439 2.8.2 are among them; one of each function is traced
    KAT[name] = (answers("kat-" + name, vs), want, answers("ct-" + name, [v for v in first.values() if v[0] != "x25519_iter"], True), len(vs))

# ---- machine code of a Mach-O or ELF arm64 image, followed from its secret entries ----
MRS, SET, SCRUB = 0xD53B42B0, 0xD503415F, 0xCB3073F0
def code(path):
    b = path.read_bytes()
    if b[:4] == b"\xcf\xfa\xed\xfe":
        at = 32
        for _ in range(struct.unpack_from("<I", b, 16)[0]):
            cmd, size = struct.unpack_from("<II", b, at)
            if cmd == 0x19 and b[at + 8:at + 24].rstrip(b"\0") == b"__TEXT":
                off, n = struct.unpack_from("<I", b, at + 72 + 48)[0], struct.unpack_from("<Q", b, at + 72 + 40)[0]
                return struct.unpack_from(f"<{n // 4}I", b, off)
            at += size
    return struct.unpack(f"<{len(b) // 4}I", b[:len(b) // 4 * 4])
def sx(v, bits): return v - (1 << bits) if v >> (bits - 1) else v
def audit(path):
    ws = code(path)
    calls = {}
    for j, w in enumerate(ws):
        if w >> 26 == 0x25: calls.setdefault(j + sx(w & 0x3FFFFFF, 26), []).append(j)
    # the trap function: every call of it follows `mov w0, #code`
    traps = {t for t, js in calls.items() if len(js) > 8 and all(ws[j - 1] & 0xFFE0001F == 0x52800000 for j in js)}
    entries = [j for j, w in enumerate(ws) if w == MRS and ws[j + 1] == SET]
    seen, todo, div, scrub, clean = set(), list(entries), 0, 0, 0
    while todo:
        j = todo.pop()
        while j not in seen and 0 <= j < len(ws):
            seen.add(j); w = ws[j]
            div += w & 0x7FE0F800 == 0x1AC00800
            if w == SCRUB: scrub += 1; clean += ws[j - 1] & 0xFFE0001F == 0xD2800010 and ws[j - 1] != 0xD2800010
            if w >> 26 == 0x25:
                t = j + sx(w & 0x3FFFFFF, 26)
                if t in traps: break
                todo.append(t)
            elif w >> 26 == 5: todo.append(j + sx(w & 0x3FFFFFF, 26)); break
            elif w & 0xFF000010 == 0x54000000 or w & 0x7E000000 == 0x34000000: todo.append(j + sx(w >> 5 & 0x7FFFF, 19))
            elif w & 0x7E000000 == 0x36000000: todo.append(j + sx(w >> 5 & 0x3FFF, 14))
            elif w & 0xFFFFFC1F in (0xD65F0000, 0xD61F0000) or w & 0xFFE0001F == 0xD4200000 or w >> 16 == 0: break
            j += 1
    return len(entries), div, scrub, clean, len(seen)

lib = None
if MAC:
    lib = (W / "probe.dylib").resolve()
    r = sh(["xcrun", "clang", "-O1", "-Wno-deprecated-declarations", "-dynamiclib", HERE / "exe_security_probe.c", "-o", lib])
    if r.returncode: print(r.stderr[:500]); lib = None
def probed(mode, exe, *args, **env):
    e = {**os.environ, "PROBE": mode, "DYLD_INSERT_LIBRARIES": str(lib), **{k: str(v) for k, v in env.items()}}
    return sh([exe, *args], env=e, timeout=60)
class Watch:
    """a program with the library's thread in it, which answers what is on the main stack"""
    def __init__(self, exe, *args):
        self.ask, a = os.pipe(); b, self.answer = os.pipe()
        ask, answer = self.ask, self.answer
        def fds(): x, y = os.dup(ask), os.dup(answer); x, y = os.dup2(x, 60), os.dup2(y, 61); os.dup2(60, 3); os.dup2(61, 4)
        self.p = subprocess.Popen([str(exe), *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, preexec_fn=fds, close_fds=False,
            env={**os.environ, "PROBE": "watch", "DYLD_INSERT_LIBRARIES": str(lib)})
        self.w, self.r = a, os.fdopen(b)
    def look(self): os.write(self.w, b"x"); m = re.match(r"dit=(\d+) words=(\d+)", self.r.readline()); return int(m[1]), int(m[2])
    def line(self): return self.p.stdout.readline().decode().strip()
    def go(self): self.p.stdin.write(b"x"); self.p.stdin.flush()
    def end(self): self.p.stdin.close(); self.p.wait(20); return self.p.returncode

# ---- 1. secret stack erasure ----
def part1():
    for name, src in [("zero", zero), ("deep", deep)]:
        for level in ["-O0", "-O1", "-O2", "-O3"]:
            if name == "deep" and level != "-O2": continue
            got, answer = {}, {}
            for how, flags in [("erased", []), ("control", ["--no-zeroize-secrets"])]:
                exe = W / f"{name}-{how}{level}"
                if not build(src, exe, level, "--platform", "darwin-arm64", *flags) or not lib: continue
                w = Watch(exe); w.line(); got[how] = w.look()[1]; w.go(); answer[how] = w.line(); w.end()
            if not lib: skip(f"{name} {level}: words on the stack (macOS)"); continue
            check(f"{name}.clvr {level}: no word of the expanded key is left", got.get("erased") == 0, f"{got.get('erased')} words")
            check(f"{name}.clvr {level} --no-zeroize-secrets: the control finds them", got.get("control", 0) > 0 and answer["erased"] == answer["control"], f"{got.get('control')} words")
# ---- 2. --dit ----
def part2():
    exe = W / "dit"
    if build(dit, exe, "--dit", "--platform", "darwin-arm64"):
        ws = code(exe)
        n, div, scrub, clean, _ = audit(exe)
        check("msr dit, #1 in both entries, each with its scrub", n == 2 and scrub == 2 and clean == 2, f"{ws.count(SET)} msr dit, #1")
        if lib:
            w = Watch(exe, "1500000000"); w.line(); before = w.look()[0]; w.go(); time.sleep(.25); inside = w.look()[0]
            w.line(); after = w.look()[0]; w.go(); time.sleep(.25); nested = w.look()[0]; w.line(); last = w.look()[0]; w.go(); w.end()
            check("DIT is 0 before, 1 inside, 0 after", (before, inside, after) == (0, 1, 0), str((before, inside, after)))
            check("a secret caller still has it after a nested entry returned", (nested, last) == (1, 0), str((nested, last)))
        else: skip("PSTATE.DIT of a running program (macOS)")
    if build(dit, W / "nodit", "--platform", "darwin-arm64"): check("no DIT instruction without --dit", code(W / "nodit").count(SET) == 0 and code(W / "nodit").count(MRS) == 0)
    r = cleverc(dit, W / "x", "--dit", "--platform", "linux-x86_64"); check("--dit is refused for x86-64", r.returncode != 0 and "arm64" in r.stderr, r.stderr.strip())
    r = cleverc(dit, W / "x.wasm", "--sandbox"); check("--sandbox is refused for wasm", r.returncode != 0 and "--backend=nat" in r.stderr)
# ---- 3. lib/crypto with --dit -O2 ----
def part3():
    for name, (src, want, _, count) in KAT.items():
        exe = W / f"{name}.exe"
        if not build(src, exe, "--dit", "-O2", "--platform", "darwin-arm64"): continue
        n, div, scrub, clean, size = audit(exe)
        check(f"{name}: no udiv / sdiv in the code that secret entries reach", n > 0 and div == 0, f"{div} in {size} instructions")
        check(f"{name}: every entry sets DIT and erases its stack", n > 0 and scrub == n == clean, f"{n} entries")
        if MAC: r = sh([exe]); check(f"{name}: {count} known answers", r.stdout == want and r.returncode == 0)
# ---- 4. --sandbox ----
SB = {"pure": "fib(90) = 2880067194370816120", "fs": "read back: sandboxed hello", "net": "echoed: ping over loopback", "fsnet": "stored 22", "unix": "echoed: ping through a file"}
def part4():
    lean = pathlib.Path(".lake/build/bin/clever")
    for p in SB:
        r = sh([C, "exe", f"tests/sandbox/{p}.clvr", "--toolchain", ".", "--print-sandbox"])
        check(f"--print-sandbox {p}", r.returncode == 0 and r.stdout.startswith("capabilities this build can exercise") and "(deny default)" in r.stdout, r.stdout.split("\n")[0].split(": ")[-1])
        if lean.exists(): check(f"--print-sandbox {p} is what clever prints", sh([lean, "c", f"tests/sandbox/{p}.clvr", "--exe", "--print-sandbox"]).stdout == r.stdout)
    if lib:
        SBX = b"_sandbox_init"
        for p, line in SB.items():
            root, out = (W / f"root-{p}").resolve(), (W / f"outside-{p}").resolve(); root.mkdir(); out.mkdir()
            src = f"tests/sandbox/{p}.clvr"
            # a socket's path has few bytes
            run = pathlib.Path(f"/tmp/clvsec-{os.getpid()}") if p == "unix" else root
            run.mkdir(exist_ok=True)
            if not build(src, W / p, "--sandbox") or not build(src, W / f"{p}-open"): continue
            r = probed("sandbox", W / p, CLEVER_ROOT=run, PROBE_ROOT=run.resolve(), PROBE_OUT=out)
            f, n = ("ok" if p in ("fs", "fsnet", "unix") else "EPERM"), ("ok" if p in ("net", "fsnet", "unix") else "EPERM")
            check(f"{p}: its own work", r.returncode == 0 and line in r.stdout, r.stdout.strip())
            rule = f"probe open=EPERM create={f} outside=EPERM bind={n} connect={n} fork=EPERM exec=EPERM"
            check(f"{p}: the kernel refuses the rest", rule in r.stderr, r.stderr.strip())
            r = probed("open", W / f"{p}-open", CLEVER_ROOT=run, PROBE_ROOT=run.resolve(), PROBE_OUT=out)
            check(f"{p} without --sandbox: nothing is refused, no import", "EPERM" not in r.stderr and "exec=ok" in r.stderr and SBX in (W / p).read_bytes() and SBX not in (W / f"{p}-open").read_bytes(), r.stderr.strip())
            if p == "unix": shutil.rmtree(run)
        r = probed("refuse", W / "pure"); check("fail-closed: sandbox_init fails", r.returncode == 70 and r.stdout == "" and "not running without the kernel sandbox" in r.stderr, r.stderr.strip())
        r = sh([W / "fs"], env={**os.environ, "CLEVER_ROOT": str(W / "none")}); check("fail-closed: no Fs root", r.returncode == 70 and r.stdout == "" and "cannot resolve the Fs root" in r.stderr, r.stderr.strip())
        r = sh(["sandbox-exec", "-p", "(version 1)(allow default)", W / "pure"]); check("fail-closed: the kernel's own refusal", r.returncode == 70 and r.stdout == "", r.stderr.strip().split("\n")[-1])
        # threads work inside, and as many
        par = program("par", HEAD + """  var xs = Buf<U64>.zeros(4096)
      par for (i, x in xs.elements()) { x = i * i }
      var s = 0u64
      for (x in xs) { s += x }
      out.println("$s ${args.cpus()}".utf8)
      0u8
    }
    """)
        if build(par, W / "par", "--sandbox"):
            r = sh([W / "par"]); check("threads and the number of CPUs inside the sandbox", r.returncode == 0 and r.stdout == f"{sum(i * i for i in range(4096))} {os.cpu_count()}\n", r.stdout.strip())
    else: skip("Seatbelt (macOS)")
    for name, sig in [("Jit", "io: Io, jit: Jit"), ("Threads", "io: Io, threads: Threads"), ("NativeAddon", "io: Io, addon: NativeAddon")]:
        r = cleverc(program("cap" + name, f"fun main({sig}) {{ }}\n"), W / "x", "--sandbox"); check(f"--sandbox refuses a main with {name}", r.returncode != 0 and r.stderr.startswith("--sandbox: ") and name in r.stderr, r.stderr.strip())
    for flags in [[], ["--sandbox"], ["--print-sandbox"]]:
        r = cleverc("tests/sandbox/ports.clvr", W / "x", *flags); check(f"an @sandbox(..) policy is refused, not ignored {' '.join(flags)}", r.returncode != 0 and r.stdout == "" and "@sandbox(..)" in r.stderr, r.stderr.strip())
# ---- 5. @limits and stack bounds ----
def part5():
    heap = W / "heap.clvr"
    FILL = HEAD + "  var b = Buf<Buf<U8>>()\n  for (i in 0u64 until COUNTu64) { b.push(Buf<U8>.zeros(65536)) }\n  out.println(\"${b.len}\".utf8)\n  0u8\n}\n"
    def fill(limit, n): return f"@limits(heap = {limit})\n" + FILL.replace("COUNT", str(n))
    if MAC:
        for level in ["-O0", "-O1", "-O2", "-O3"]:
            for limit, n, want in [("4 MiB", 50, ("50\n", 0)), ("4 MiB", 70, ("trap: out of memory\n", 3)), ("16 MiB", 70, ("70\n", 0))]:
                heap.write_text(fill(limit, n))
                # the same cache: only the limit changes between the last two
                for flags in [[], ["--cache", W / "heap-cache"]]:
                    if build(heap, W / "heap", level, *flags):
                        r = sh([W / "heap"]); check(f"@limits(heap = {limit}), {n} x 64 KiB {level}{' cached' if flags else ''}", (r.stdout, r.returncode) == want, repr(r.stdout))
        down = "partial fun down(n: U64, x: U64): U64 = if (n == 0) x else down(n - 1, x ^ n) +% (x >> 3)\n"
        main = program("stack", down + "partial " + HEAD + '  out.println("${down(args.len() + 1000000000, 1)}".utf8)\n  0u8\n}\n')
        worker = program("stackw", down + "partial " + HEAD + """  var xs = Buf<U64>.zeros(64)
      par for (i, x in xs.elements()) { x = down(1000000000 + i, 1) }
      out.println("${xs[3]}".utf8)
      0u8
    }
    """)
        for name, src in [("the main thread", main), ("workers", worker)]:
            for flags in [[], ["--sandbox"]]:
                if build(src, W / "stack", *flags):
                    r = sh([W / "stack"], timeout=60); check(f"unbounded recursion on {name}{' in a sandbox' if flags else ''} traps once", (r.stdout, r.returncode) == ("trap: stack overflow\n", 3), repr(r.stdout) + f" {r.returncode}")
    else: skip("limits (macOS)")
# ---- 6. caches ----
def part6():
    MODES = {"plain": [], "sandbox": ["--sandbox"], "dit": ["--dit"], "keep": ["--no-zeroize-secrets"], "all": ["--sandbox", "--dit"]}
    for level in ["-O1", "-O2"]:
        clean = {}
        for m, flags in MODES.items():
            if build(dit, W / f"clean-{m}", level, "--platform", "darwin-arm64", *flags): clean[m] = (W / f"clean-{m}").read_bytes()
        check(f"{level}: the modes give different images", len(set(clean.values())) == len(MODES))
        for turn in range(2):
            for m, flags in MODES.items():
                # one output and one cache for all of them
                out = W / "one"
                build(dit, out, level, "--platform", "darwin-arm64", "--cache", W / f"modes{level}", *flags)
                check(f"{level} {m}, turn {turn + 1}: the image of a clean build", out.read_bytes() == clean.get(m))
        time.sleep(.06)
        r = cleverc(dit, W / "one", level, "--platform", "darwin-arm64", "--cache", W / f"modes{level}", *MODES["all"], "--time"); r = cleverc(dit, W / "one", level, "--platform", "darwin-arm64", "--cache", W / f"modes{level}", *MODES["all"], "--time")
        check(f"{level}: the same mode again is unchanged", "unchanged" in r.stderr)
    # An edit elsewhere makes a function an entry, or stops it being one. Its own code does not change.
    inner = "fun inner(k: Secret<U64>): Secret<U64> = (k ^ (k >> 7u32)) *% 31u64\nfun middle(k: Secret<U64>): Secret<U64> = inner(k) +% inner(k +% 1u64)\n"
    def edit(call): return inner + HEAD + f'  out.println("${{declassify({call})}}".utf8)\n  0u8\n}}\n'
    src = W / "edit.clvr"
    for level in ["-O1", "-O2"]:
        for flags in [[], ["--dit"]]:
            for k, call in enumerate(["middle(args.len())", "middle(args.len()) +% inner(args.len())", "inner(args.len())", "middle(args.len())"]):
                src.write_text(edit(call))
                if build(src, W / "e1", level, "--platform", "darwin-arm64", "--cache", W / "edits", *flags) and build(src, W / "e2", level, "--platform", "darwin-arm64", *flags):
                    check(f"{level} {' '.join(flags)} edit {k}: entries as in a clean build", (W / "e1").read_bytes() == (W / "e2").read_bytes())
    if MAC and os.uname().machine == "arm64":
        for k, n in enumerate([1, 2, 3]):
            src.write_text(edit(f"middle(args.len()) +% {n}u64"))
            if build(src, W / "e1", "--dev", "--cache", W / "pages", "--page-patch"):
                ws = code(W / "e1"); at = [j for j, w in enumerate(ws) if w == SCRUB]
                check(f"--page-patch edit {k}: scrub sizes are filled in", bool(at) and all(ws[j - 1] != 0xD2800010 for j in at) and sh([W / "e1"]).returncode == 0)
# ---- 7. Linux ----
def part7():
    docker = None if opts.no_linux else shutil.which("docker")
    if docker and sh([docker, "info"]).returncode: docker = None
    IMG = "alpine:3.20"
    clang = next((c for c in ["/opt/homebrew/opt/llvm/bin/clang", shutil.which("clang")] if c and os.path.exists(c)), None)
    def linux(script, arch="arm64"):
        return sh([docker, "run", "--rm", "--security-opt", "seccomp=unconfined", "--platform", f"linux/{'amd64' if arch == 'x86_64' else arch}", "-v", f"{W.resolve()}:/w", IMG, "sh", "-c", script])
    if not docker or not clang: skip("Linux: no docker or clang")
    else:
        r = sh([clang, "--target=aarch64-linux-gnu", "-O1", "-ffreestanding", "-fno-stack-protector", "-nostdlib", "-static", "-fuse-ld=lld", HERE / "exe_security_probe.c", "-o", W / "probe"])
        check("the probe", r.returncode == 0, r.stderr[:300])
        LA = ["--platform", "linux-arm64"]
        if "dit" in linux("grep -o -w dit /proc/cpuinfo | head -1").stdout:
            if build(dit, W / "ldit", "--dit", *LA):
                r = linux("echo xxx | /w/probe steps /w/ldit 100"); m = re.search(r"steps (\d+) inside (\d+) on (\d+) off (\d+)", r.stderr)
                check("--dit: on for two calls from public code, not for the nested one", bool(m) and m[3] == m[4] == "2", m and m[0])
            for name, (_, _, src, _) in KAT.items():
                if not build(src, W / f"ct-{name}.exe", "--dit", "-O2", *LA): continue
                hs = [re.search(r"inside (\d+) .*hash (\d+)", linux(f"/w/probe steps /w/ct-{name}.exe {k}").stderr) for k in "aZ"]
                check(f"{name}: two keys, the same instructions in the same order", all(hs) and int(hs[0][1]) > 1000 and hs[0].groups() == hs[1].groups(), " / ".join(h[0][:60] for h in hs if h))
        else: skip("Linux: a CPU with DIT")
        for name, (src, want, _, count) in KAT.items():
            for arch in ["arm64", "x86_64"]:
                if build(src, W / f"l{name}-{arch}", "--platform", f"linux-{arch}", *(["--dit"] if arch == "arm64" else [])):
                    r = linux(f"/w/l{name}-{arch}", arch); check(f"{name}: {count} known answers on linux-{arch}", r.stdout == want, r.stderr[:200])
        # the stack of a program that waits, by /proc/PID/mem; an emulator's guest stack is 64 MiB, rw or rwx
        WORDS = [struct.pack("<Q", ([0x0123456789abcdef, 0xfedcba9876543210, 0x0f1e2d3c4b5a6978, 0x8796a5b4c3d2e1f0][i & 3] ^ (i * 0x9E3779B97F4A7C15)) & (2**64 - 1)) for i in range(1, 64)]
        DUMP = r"""(sleep 3) | $1 > /dev/null & sleep 1
    for p in /proc/[0-9]*; do
      [ "$(tr '\0' ' ' < $p/cmdline 2>/dev/null | grep -c "$1")" = 1 ] || continue
      grep -E 'rw.p.*(\[stack\]|00:00 0 *$)' $p/maps | cut -d' ' -f1 | while IFS=- read a b; do
        n=$(( (0x$b - 0x$a) / 4096 )); [ $n -lt 20000 ] && dd if=$p/mem bs=4096 skip=$(( 0x$a / 4096 )) count=$n 2>/dev/null >> $2
      done
    done; wait"""
        (W / "dump.sh").write_text(DUMP)
        for arch in ["arm64", "x86_64"]:
            got = {}
            for how, flags in [("erased", []), ("control", ["--no-zeroize-secrets"])]:
                if build(zero, W / f"z-{how}-{arch}", "--platform", f"linux-{arch}", *flags):
                    d = W / f"mem-{how}-{arch}"; linux(f"sh /w/dump.sh /w/z-{how}-{arch} /w/{d.name}", arch)
                    b = d.read_bytes() if d.exists() else b""; got[how] = (sum(b.count(w) for w in WORDS), len(b))
            check(f"linux-{arch}: no word of the expanded key is left; the control finds them", got.get("erased", (1,))[0] == 0 and got["erased"][1] > 0 and got.get("control", (0,))[0] > 0, str(got))
        for p, line in SB.items():
            if not build(f"tests/sandbox/{p}.clvr", W / f"l{p}", "--sandbox", *LA): continue
            setup = "mkdir -p /tmp/root /tmp/out; export CLEVER_ROOT=/tmp/root; "
            r = linux(setup + f"/w/l{p}")
            if "Landlock is not available" in r.stderr: skip(f"Linux {p}: no Landlock here"); continue
            check(f"linux {p}: its own work", r.returncode == 0 and line in r.stdout, r.stdout.strip() + r.stderr.strip())
            r = linux(setup + f"/w/probe calls /w/l{p}")
            f, n = ("ok" if p in ("fs", "fsnet", "unix") else "EACCES"), ("ok bind=ok connect=ok" if p in ("net", "fsnet", "unix") else "EPERM")
            check(f"linux {p}: the kernel refuses the rest", f"probe open=EACCES create={f} outside=EACCES socket={n} wx=EPERM mprotect=EPERM io_uring=EPERM fork=EPERM exec=EPERM" in r.stderr, r.stderr.strip())
        if build("tests/sandbox/pure.clvr", W / "lopen", *LA):
            r = linux("mkdir -p /tmp/root /tmp/out; /w/probe calls /w/lopen"); check("linux pure without --sandbox: nothing is refused", "exec=ok" in r.stderr and "EPERM" not in r.stderr.replace("io_uring=EPERM", "") and "EACCES" not in r.stderr, r.stderr.strip())
        r = linux("CLEVER_ROOT=/none /w/lfs"); check("linux fail-closed: no Fs root", r.returncode == 70 and "cannot resolve the Fs root" in r.stderr and r.stdout == "", r.stderr.strip())
        # an amd64 container on arm64 has no Landlock: the program must not run there
        if build("tests/sandbox/pure.clvr", W / "xpure", "--sandbox", "--platform", "linux-x86_64"):
            r = linux("/w/xpure", "x86_64"); check("linux-x86_64: runs in a sandbox or not at all", (r.returncode, r.stdout) in [(70, ""), (0, SB["pure"] + "\n"), (0, SB["pure"])], f"exit {r.returncode} {r.stderr.strip()}")

# The parts do not share files, so they run side by side; --only picks some (--only 3,7).
parts = [part1, part2, part3, part4, part5, part6, part7]
with cf.ThreadPoolExecutor(4) as pool:
    for job in [pool.submit(p) for k, p in enumerate(parts) if not opts.only or str(k + 1) in opts.only.split(",")]: job.result()
print(f"{passed} passed, {len(failed)} failed, {len(skipped)} skipped")
for f in failed: print("  FAILED", f)
if not failed: shutil.rmtree(W, ignore_errors=True)
sys.exit(1 if failed else 0)
