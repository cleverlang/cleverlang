#!/usr/bin/env python3
"""Faults of lib/nat that the audit before 0.5.1 found, one check each:

    python3 tests/natir/regress_051.py path/to/cleverc

  swap       a callee that moves a shared buffer into a variable with a private one, after which the variable's
             buffer has a count of 2 (swap_cells.natir), and one that gets the same variable twice
  resident   vector constants in globals of which a worker has only the header, or nothing (--jobs)
  lanes      a parameter that goes to a vector register in a short entry block
  joins      the memory of the register allocator for thousands of pushes to one buffer
  no return  calls of functions that never come back, inlined, with one, two and no results
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import platform
import re
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TARGET = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}[platform.system(), platform.machine()]
CC = Path(sys.argv[1]).resolve()
bad = []


def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else str(more)[:400], flush=True)
    if not ok:
        bad.append(why)


def run(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True, timeout=100)
    return p.returncode, p.stdout, p.stderr


def swap(d, nat):
    src = (ROOT / "tests/natir/swap_cells.natir").read_text()
    # one variable for both parameters: `grow` puts a buffer of its own into the first and shares what the second has
    twice = src[:src.index("fun @swap")] + """fun @grow(i64,i64): void noinline {
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = load i64 %1
  %3 = load i64 %2
  %4 = const i64 #1
  %5 = add i64 %3, %4
  store %5, %2
  %6 = load i64 %0
  %7 = call i64 @f2_clv_buf_reserve %6, %4, %4, %4
  store %7, %0
  ret
}
fun @main(i64,i64): i64 noinline {
slot #0 size 8
b0:
  %0 = const i64 #1
  %1 = slotaddr i64 #0
  %2 = slotaddr i64 #0
  %3 = call i64 @f1_clv_buf_allocu %0, %0, %0
  %4 = const i64 #2
  store #16 %4, %3
  store %3, %1
  call @grow %1, %2
  %5 = load i64 %1
  %6 = load i64 #16 %5
  %7 = const i64 #0
  %8 = icmp i1 eq %6, %7
  trapif #4 %8
  %9 = load i64 %5
  %10 = icmp i1 eq %9, %0
  cbr %10, b1, b2
b1:
  trap #5
b2:
  %11 = call i64 @f2_clv_buf_reserve %5, %0, %0, %0
  call @f3_clv_buf_drop %11
  ret %7
}
"""
    for name, text in ("swap", src), ("twice", twice):
        p = d / f"{name}.natir"
        p.write_text(text)
        for level in "-O0", "-O2", "-O3":
            r = nat(p, d / f"{name}{level}", level)
            r = run(d / f"{name}{level}") if r[0] == 0 else r
            check(r[0] == 0, f"swap: {name} {level}", r)


# 0x5a & (0x33 ^ c) with c the constant in global #0 at `off`
def vector(globals_, off):
    return globals_ + f"""
fun @work(i64, i64): i64 noinline {{
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = gaddr i64 #0
  %3 = load v2i64 #{off} %2
  %4 = splat v2i64 %0
  %5 = splat v2i64 %1
  %6 = xor v2i64 %4, %3
  %7 = and v2i64 %5, %6
  %8 = extract i64 #0 %7
  ret %8
}}
fun @main(i64, i64): i64 {{
b0:
  %0 = const i64 #51
  %1 = const i64 #90
  %2 = call i64 @work %0, %1
  ret %2
}}
"""


# the instructions of @work in a macOS image, without what depends on where things are
def code(image, symbols):
    at = {n: int(a, 16) - (1 << 32) for a, n in re.findall(r"^([0-9a-f]{16}) (.*)$", symbols, re.M)}
    main = at["work"]
    end = min(a for a in at.values() if a > main)
    out = []
    for w, in struct.iter_unpack("<I", image[main:end]):
        if w & 0x9F000000 == 0x90000000:      # adrp
            w &= 0x9F00001F
        elif w & 0xFFC00000 == 0x91000000:    # add
            w &= 0xFFC003FF
        elif w & 0x7C000000 == 0x14000000:    # b, bl
            w &= 0xFC000000
        out.append(w)
    return out


def resident(d, nat):
    def literal(b):      # as cleverc writes one: a count, the length twice, a zero word, the bytes
        return ((1 << 62).to_bytes(8, "little") + len(b).to_bytes(8, "little") * 2 + bytes(8) + b).hex()
    ones = b"\xff" * 17
    cases = {"table": ('global #0 align 16 hex "' + "aa" * 16 + '"', 0),
             "table of ones": ('global #0 align 16 hex "' + "ff" * 16 + '"', 0),
             # behind the header of the first literal a worker has that of the second
             "literal": (f'global #0 align 16 hex "{literal(ones)}"\nglobal #1 align 16 hex "{literal(b"x" * 17)}"', 32),
             "header": (f'global #0 align 16 hex "{literal(ones)}"\nglobal #1 align 16 hex "{literal(b"x" * 17)}"', 16),
             "both": (f'global #0 align 16 hex "{literal(ones)}"\nglobal #1 align 16 hex "{literal(b"x" * 17)}"', 24)}
    for target in "darwin-arm64", "linux-arm64", "linux-x86_64":
        for name, (g, off) in cases.items():
            c = bytes.fromhex(re.search(r'hex "(\w+)"', g)[1])[off]
            p = d / "vec.natir"
            p.write_text(vector(g, off))
            for level in "-O1", "-O2", "-O3":
                out, images, codes, r = d / "vec", [], [], None
                for jobs in [], ["--jobs", 1], ["--jobs", 4]:
                    r = nat(p, out, level, "--target", target, "--map", "--all", *jobs)
                    if r[0]:
                        break
                    images.append(out.read_bytes())
                    if target == "darwin-arm64":
                        codes.append(code(images[-1], r[1]))
                    if target == TARGET and run(out)[0] != 0x5A & (0x33 ^ c):
                        r = 1, "", "a wrong result"
                        break
                check(len(images) == 3 and images[1] == images[2] and all(c == codes[0] for c in codes) and r[0] == 0,
                      f"resident: {target} {name} {level}: the same code whatever the threads", r[0:3:2])


# params: how many of the parameters go to lanes; loop: the large block is a loop with a phi of the first
def lanes(d, nat):
    def program(params, loop):
        out, n = ["global mut #0 align 8 zero 512", "fun @work(i64, i64, i64): i64 noinline {", "b0:"], 0

        def ins(op):
            nonlocal n
            n += 1
            out.append(f"  %{n} = {op}")
            return f"%{n}"
        ps = [ins(f"param i64 #{k}") for k in range(3)]
        out += ["  %900 = const i64 #5", "  %901 = icmp i1 eq %1, %900", "  %903 = const i64 #0", "  cbr %901, b2, b1", "b2:", "  ret %900", "b1:"]
        a = "%1"
        if loop:
            out += ["  %800 = phi i64 [b0: %1], [b1: %899]", "  %801 = phi i64 [b0: %903], [b1: %802]"]
            a = "%800"
        g = ins("gaddr i64 #0")
        ls = [ins(f"load i64 #{8 * k} {g}") for k in range(34)]
        s = ins("const i64 #11")
        for x in ls + ps[1:params]:
            y = ins(f"rotl i64 {x}, {s}")
            a = ins(f"xor i64 {y}, {a}")
            a = ins(f"rotl i64 {a}, {s}")
        if loop:
            out += [f"  %899 = xor i64 {a}, {s}", "  %804 = const i64 #1", "  %802 = add i64 %801, %804", "  %805 = const i64 #3",
                    "  %806 = icmp i1 ult %802, %805", "  cbr %806, b1, b3", "b3:", "  ret %899"]
        else:
            out.append(f"  ret {a}")
        # main: the low byte of the result
        out += ["}", "fun @main(i64, i64): i64 {", "b0:", "  %0 = gaddr i64 #0"]
        for k in range(34):
            out += [f"  %{10 + k} = const i64 #{(k * 0x9E3779B97F4A7C15 + 7) % 2**63}", f"  store #{8 * k} %{10 + k}, %0"]
        out += ["  %1 = const i64 #77", "  %2 = const i64 #1234567", "  %3 = const i64 #987654321", "  %4 = call i64 @work %1, %2, %3",
                "  %5 = const i64 #127", "  %6 = and i64 %4, %5", "  ret %6", "}"]
        return "\n".join(out) + "\n"
    for params in 1, 2, 3:
        for loop in False, True:
            p, codes = d / "lanes.natir", {}
            p.write_text(program(params, loop))
            for level in "-O0", "-O2", "-O3":
                r = nat(p, d / "lanes", level)
                codes[level] = run(d / "lanes")[0] if r[0] == 0 and "verify" not in r[1] + r[2] else r
            check(len(set(codes.values())) == 1 and isinstance(codes["-O2"], int),
                  f"lanes: {params} parameters{', a loop' if loop else ''}", codes)


def exe(src, out, *flags):
    p = subprocess.Popen([CC, "exe", str(src.relative_to(ROOT)), "-o", str(out.relative_to(ROOT)), "--toolchain", ".", "--jobs", "2", *flags], cwd=ROOT,
                         stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    err = p.stderr.read()
    _, status, use = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, use.ru_maxrss * (1 if sys.platform == "darwin" else 1024) >> 20, err


def joins(d, nat):
    p = d / "joins.clvr"
    p.write_text("partial fun main(io: Io) {\n  val n = io.args.len()\n  var b = Buf<U64>()\n"
                 + "".join(f"  b.push(n +% {k})\n" for k in range(2048))
                 + "  var s = 0u64\n  for (i in 0u64 until b.len) { s = s *% 31 +% b[i] }\n  io.out.println(\"${s}\".utf8)\n}\n")
    exe(p, d / "joins0", "-O0")
    code, mb, err = exe(p, d / "joins2", "-O2")
    check(code == 0 and mb < 450 and run(d / "joins0")[1] == run(d / "joins2")[1] != "", f"joins: 2048 pushes at -O2 in {mb} MB", err)


NO_RETURN = {
    "a loop": ("partial fun die(x: U64): U64 {\n  var t = x\n  while (true) { t = t + 1u64 }\n  t\n}\n", "die(n) > 9u64"),
    "a division": ("partial fun die(x: U64): U64 {\n  val z = x & 0u64\n  100u64 / z\n}\n", "die(n) > 9u64"),
    "two results": ("partial fun die(x: U64): (U64, U64) {\n  var t = x\n  while (true) { t = t + 1u64 }\n  (t, x)\n}\n"
                    "partial fun use(x: U64): U64 {\n  val (a, b) = die(x)\n  a ^ b\n}\n", "use(n) > 9u64"),
    "128 bits": ("partial fun die(x: U64): U128 {\n  var t = x.toU128()\n  while (true) { t = t + 1u128 }\n  t\n}\n", "die(n) > 9u128"),
    "a buffer": ("partial fun die(x: U64): Buf<U64> {\n  var b = Buf<U64>()\n  var t = x\n  while (true) { t = t + 1u64 }\n  b.push(t)\n  b\n}\n",
                 "die(n).len > 9u64"),
    "no result": ("partial fun die(x: U64, out: &mut Buf<U64>) {\n  var t = x\n  while (true) { t = t + 1u64 }\n  out.push(t)\n}\n"
                  "partial fun use(x: U64): U64 {\n  var b = Buf<U64>()\n  die(x, b)\n  b.len\n}\n", "use(n) > 9u64"),
}


def noReturn(d, nat):
    for k, (name, (fns, call)) in enumerate(NO_RETURN.items()):
        p = d / f"never{k}.clvr"
        p.write_text(fns + f"partial fun main(io: Io) {{\n  val n = io.args.len()\n  if (n == 7u64) {{ if ({call}) {{ io.out.println(\"big\".utf8) }} }}\n"
                     "  io.out.println(\"ok\".utf8)\n}\n")
        for level in "-O0", "-O1", "-O2", "-O3":
            r = exe(p, d / f"never{k}", level)
            says = run(d / f"never{k}")[1] if r[0] == 0 else r
            check(says == "ok\n", f"no return: {name} {level}", says)


(ROOT / "lib/cleverc/out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="regress", dir=ROOT / "lib/cleverc/out") as tmp:
    base = Path(tmp).relative_to(ROOT)
    driver = base / "nat"
    subprocess.run([CC, "exe", "lib/nat/src/main.clvr", "-o", driver, "--toolchain", ".", "--jobs", "4"], cwd=ROOT, check=True)

    def nat(src, out, level, *flags):
        r = run(ROOT / driver, "compile-ir", src.relative_to(ROOT), "-o", out.relative_to(ROOT), "--verify", level, "--no-rt-cache",
                *([] if "--target" in flags else ["--target", TARGET]), "--rt", "lib/nat/rt/natrt.clvr", *flags)
        if r[0] == 0:
            out.chmod(0o755)
        return r

    def part(f):
        d = ROOT / base / f.__name__
        d.mkdir()
        try:
            f(d, nat)
        except Exception as e:
            check(False, f.__name__, repr(e))
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(part, [swap, resident, lanes, joins, noReturn]))
print(f"{len(bad)} checks fail" if bad else "all checks pass")
sys.exit(bool(bad))
