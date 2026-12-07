#!/usr/bin/env python3
"""`clever wasm --direct` on every vector and scalar operation.

An instruction whose wasm result type differs from the slot of its destination
(`iNxM.bitmask` is an i32, a comparison is an i32, a lane of `i8x16` is an i32, ...) makes a
module no engine loads. This generates one module per lane type and kind (all operations that
stay `v128`; the 128-bit ones that are scalarized; wider vectors; scalars), each operation an
export whose result is a vector, a `U64`, a `U32`, a `U8` or a `Bool`, and for each module:

* requires the `simd128` opcode of every operation in the binary of the first kind;
* validates the `--direct` module (wasm-validate, else Node compiles it), with the emitter's
  vectors, passes and Flow pipelines switched (`--all`);
* runs every export on a few inputs in the interpreter, the LLVM wasm route and `--direct`,
  and requires equal results.

    python3 tests/wasm_direct/gen.py [--all | --quick]

`--quick` (the fast tier) leaves out the LLVM route, which `--direct` does not use, and most
of the modules whose vectors are scalarized.
"""
import json
import os
import random
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import clvsig  # noqa: E402

CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
OUT = os.path.join(ROOT, "out", "wasm_direct", "gen")
NODE = "new WebAssembly.Module(require('fs').readFileSync(process.argv[1]))"
SHAPES = {"U8": (8, 16), "U16": (16, 8), "U32": (32, 4), "U64": (64, 2)}
WIDEN = {"U8": "U16", "U16": "U32", "U32": "U64"}
# the emitter's switches: the default first
MODES = [{}, {"CLEVER_WASM_DIRECT_SIMD": "0"}, {"CLEVER_WASM_DIRECT_PASSES": "0"},
         {"CLEVER_WASM_DIRECT_FLOW": "c"}, {"CLEVER_WASM_DIRECT_FLOW": "wasm"}]


def opcode(n):
    """0xFD, then the opcode as LEB128."""
    return bytes([0xFD, n]) if n < 128 else bytes([0xFD, n % 128 + 128, n // 128])


class Mod:
    """One module: its exports, the opcodes its binary must hold, and whether it is all v128."""

    def __init__(self, name):
        self.name, self.funs, self.calls, self.ops = name, [], [], []

    def vec(self, fn, t, n, expr, rt=None, rn=None, ops=()):
        """An export of a vector result: `a`, `b`, `c` are vectors from the input."""
        rt, rn, v = rt or t, rn or n, f"Vec<{t}, {n}>"
        size = SHAPES[t][0] * n // 8
        rsize = SHAPES[rt][0] * rn // 8
        self.funs.append(
            f"export fun v_{fn}(out: &mut Bytes, inp: &Bytes) {{\n"
            f"  val a = {v}.loadLe(inp, 0)\n  val b = {v}.loadLe(inp, {size})\n"
            f"  val c = {v}.loadLe(inp, {2 * size})\n  ({expr}).storeLe(out, 0)\n}}")
        self.calls += [f"v_{fn} [{','.join(['0'] * rsize)}] {blob(3 * size, k)}" for k in range(6)]
        self.ops += ops

    def scal(self, fn, t, n, ret, expr, ops=()):
        """An export of a scalar result."""
        size = SHAPES[t][0] * n // 8
        self.funs.append(
            f"export fun s_{fn}(inp: &Bytes): {ret} {{\n"
            f"  val a = Vec<{t}, {n}>.loadLe(inp, 0)\n  val b = Vec<{t}, {n}>.loadLe(inp, {size})\n"
            f"  {expr}\n}}")
        self.calls += [f"s_{fn} {blob(2 * size, k)}" for k in range(6)]
        self.ops += ops

    def words(self, fn, t, ret, expr):
        """An export of two scalars `x`, `y` of type `t`."""
        self.funs.append(f"export fun w_{fn}(x: {t}, y: {t}): {ret} = {expr}")
        self.calls += [f"w_{fn} {x} {y}" for x, y in word_args(t)]


def blob(n, k):
    """Input bytes: zeros, all ones, only top bits, small lanes, random."""
    r = random.Random(1000 * n + k)
    bs = [[0] * n, [255] * n, [128] * n, [i % 7 for i in range(n)],
          [r.randrange(256) for _ in range(n)],
          [r.choice([0, 0, 0, 127, 128, 255]) for _ in range(n)]][k]
    return "[" + ",".join(map(str, bs)) + "]"


def word_args(t):
    if t == "Bool":
        return [(a, b) for a in ("true", "false") for b in ("true", "false")]
    bits = int(t[1:])
    lo, hi = (0, 2 ** bits - 1) if t[0] == "U" else (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1)
    xs = sorted({lo, hi, 0, 1, 5, hi // 2, hi // 3, lo // 3})
    return [(x, xs[(i * 3 + 1) % len(xs)]) for i, x in enumerate(xs)] + [(x, x) for x in xs[:3]]


def reductions(m, t, n, suffix, ops, native):
    """Every reduction of a vector, its result used as U64, U32, U8 and Bool."""
    bits, _ = SHAPES[t]
    for r in ("anyNonZero", "allNonZero"):
        op = ops.get(r, [])
        m.scal(f"{r}_b{suffix}", t, n, "Bool", f"{r}(a)", op)
        m.scal(f"{r}_n{suffix}", t, n, "Bool", f"!{r}(a) || {r}(b)", op)
        m.scal(f"{r}_u64{suffix}", t, n, "U64", f"{r}(a).toU64() *% 3u64 +% {r}(b).toU64()", op)
        m.scal(f"{r}_u8{suffix}", t, n, "U8", f"if ({r}(a)) 7u8 else {r}(b).toU8()", op)
    mask = ops.get("laneMask", [])
    m.scal(f"mask_u64{suffix}", t, n, "U64", "laneMask(a)", mask)
    m.scal(f"mask_ops{suffix}", t, n, "U64", "(laneMask(a) << 8) ^ laneMask(b) *% 0x1_0000_0001u64", mask)
    m.scal(f"mask_u32{suffix}", t, n, "U32", "laneMask(a).truncU32() +% laneMask(b).truncU32()", mask)
    m.scal(f"mask_bool{suffix}", t, n, "Bool", "laneMask(a) == laneMask(b)", mask)
    m.scal(f"mask_ctz{suffix}", t, n, "U64", "ctz(laneMask(a.eq(b)) | 0x1_0000u64).toU64()", mask)
    if not native:
        for r in ("orLanes", "maxLane", "minLane"):
            m.scal(f"{r}_t{suffix}", t, n, t, f"{r}(a)")
            m.scal(f"{r}_u64{suffix}", t, n, "U64", f"{r}(a).toU64() +% {r}(b).toU64()")
            m.scal(f"{r}_b{suffix}", t, n, "Bool", f"{r}(a) < {r}(b)")
        if t == "U8" and n != 48:
            m.scal(f"maskBits{suffix}", t, n, "U64", "maskBits(a) *% 5u64")
    for i in (0, n - 1):
        m.scal(f"lane{i}_t{suffix}", t, n, t, f"a.lane({i})")
        m.scal(f"lane{i}_b{suffix}", t, n, "Bool", f"a.lane({i}) < b.lane({i})")


def simd_ops(t):
    """The `simd128` opcode of each operation on `t` lanes (`WasmDirect.VOp.code`)."""
    k = ["U8", "U16", "U32", "U64"].index(t)
    table = {
        "+%": [0x6E, 0x8E, 0xAE, 0xCE], "-%": [0x71, 0x91, 0xB1, 0xD1], "*%": [None, 0x95, 0xB5, 0xD5],
        "eq": [0x23, 0x2D, 0x37, 0xD6], "lt": [0x26, 0x30, 0x3A, None], "ltS": [0x25, 0x2F, 0x39, 0xD8],
        "min": [0x77, 0x97, 0xB7, None], "max": [0x79, 0x99, 0xB9, None],
        "minS": [0x76, 0x96, 0xB6, None], "maxS": [0x78, 0x98, 0xB8, None],
        "addSat": [0x70, 0x90, None, None], "subSat": [0x73, 0x93, None, None],
        "addSatS": [0x6F, 0x8F, None, None], "subSatS": [0x72, 0x92, None, None],
        "<<": [0x6B, 0x8B, 0xAB, 0xCB], ">>": [0x6D, 0x8D, 0xAD, 0xCD], "sar": [0x6C, 0x8C, 0xAC, 0xCC],
        "mulWideLo": [0x9E, 0xBE, 0xDE, None], "mulWideHi": [0x9F, 0xBF, 0xDF, None],
        "splat": [0x0F, 0x10, 0x11, 0x12], "lane": [0x16, 0x19, 0x1B, 0x1D],
        "withLane": [0x17, 0x1A, 0x1C, 0x1E],
        "anyNonZero": [0x53] * 4, "allNonZero": [0x63, 0x83, 0xA3, 0xC3], "laneMask": [0x64, 0x84, 0xA4, 0xC4],
        "&": [0x4E] * 4, "|": [0x50] * 4, "^": [0x51] * 4, "~": [0x4D] * 4, "blend": [0x52] * 4,
        "shuffle": [0x0D] * 4,
    }
    ops = {o: [opcode(c[k])] for o, c in table.items() if c[k] is not None}
    if t in ("U16", "U32"):
        lo = 0xBC if t == "U16" else 0xDC
        ops["mulWideSLo"] = [opcode(lo)]
        ops["mulWideSHi"] = [opcode(lo + 1)]
        ops["mulHiDblRound"] = [opcode(0x82)] if t == "U16" else [opcode(lo), opcode(lo + 1), opcode(0xCC)]
    return ops


def vec_ops(m, t, n, ops, native):
    """Lanewise operations: those with an instruction (`native`), or the others."""
    bits, _ = SHAPES[t]

    def put(fn, expr, key, **kw):
        if (key in ops) == native:
            m.vec(fn, t, n, expr, ops=ops.get(key, ()) if native else (), **kw)
    for nm, o in (("add", "+%"), ("sub", "-%"), ("mul", "*%"), ("and", "&"), ("or", "|"), ("xor", "^")):
        put(nm, f"a {o} b", o)
    put("not", "~a", "~")
    for f in ("eq", "lt", "ltS"):
        put(f, f"a.{f}(b)", f)
    for f in ("min", "max", "minS", "maxS", "addSat", "subSat", "addSatS", "subSatS"):
        put(f, f"{f}(a, b)", f)
    for k in (0, 1, bits - 1):
        put(f"shl{k}", f"a << {k}", "<<")
        put(f"shr{k}", f"a >> {k}", ">>")
        put(f"sar{k}", f"sar(a, {k})", "sar")
        put(f"rotl{k}", f"rotl(a, {k})", "<<")
        put(f"rotr{k}", f"rotr(a, {k})", ">>")
    put("blend", "blend(a, b, c)", "blend")
    put("splat", f"Vec<{t}, {n}>.splat(a.lane({n - 1})) +% b", "splat")
    put("withLane", f"a.withLane({n - 1}, b.lane(0)) ^ c", "withLane")
    rev = ", ".join(str(n - 1 - i) for i in range(n))
    put("shuffle", f"a.shuffle({rev})", "shuffle")
    put("shuffle2", f"shuffle2(a, b, {', '.join(str((2 * i + 1) % (2 * n)) for i in range(n))})", "shuffle")
    if t in WIDEN:
        for f in ("mulWideLo", "mulWideHi"):
            put(f, f"{f}(a, b)", f, rt=WIDEN[t], rn=n // 2)
    if bits * n == 128 and t in ("U16", "U32"):
        for half in ("Lo", "Hi"):
            key = "mulWideS" + half
            put(key, f"{key}(a, b)", key, rt=WIDEN[t], rn=n // 2)
            f = "mlaWideS" + half
            put(f, f"{f}(Vec<{WIDEN[t]}, {n // 2}>.from(c), a, b)", key, rt=WIDEN[t], rn=n // 2)
        for f in ("mla", "mls"):
            put(f, f"{f}(c, a, b)", "*%")
            put(f + "Lane", f"{f}Lane(c, a, b, {n - 1})", "*%")
        put("mulLane", f"mulLane(a, b, {n - 1})", "*%")
        put("mulHiDblRoundLane", f"mulHiDblRoundLane(a, b, {n - 1})", "mulHiDblRound")
    for u, (ub, _) in SHAPES.items():
        put(f"cast{u}", f"Vec<{u}, {bits * n // ub}>.from(a +% b)", "+%", rt=u, rn=bits * n // ub)
    if not native:
        if t != "U64":
            m.vec("mulHi", t, n, "mulHi(a, b)")
        if t in ("U16", "U32"):
            m.vec("mulHiDbl", t, n, "mulHiDbl(a, b)")
    if t in ("U16", "U32"):
        put("mulHiDblRound", "mulHiDblRound(a, b)", "mulHiDblRound")
    if not native:
        m.vec("countBits", t, n, "countBits(a)")
        if n * bits in (128, 256) and n != 48:
            m.vec("concat", t, n, "concat(a, b)", rn=2 * n)
        if n * bits in (256, 512):
            m.vec("lowHalf", t, n, "lowHalf(a)", rn=n // 2)
            m.vec("highHalf", t, n, "highHalf(a)", rn=n // 2)


def vector_modules():
    out = []
    for t, (bits, n) in SHAPES.items():
        ops = simd_ops(t)
        m = Mod(f"native_{t}")
        vec_ops(m, t, n, ops, True)
        reductions(m, t, n, "", ops, True)
        if t == "U8":
            m.vec("lookup16", t, n, "lookup16(a, b)", ops=[opcode(0x0E)])
            m.vec("countBits", t, n, "countBits(a)", ops=[opcode(0x62)])
        if t == "U64":
            m.vec("eor3", t, n, "eor3(a, b, c)")
            m.vec("rax1", t, n, "rax1(a, b)")
            m.vec("xar", t, n, "xar(a, b, 43)")
            m.vec("xar0", t, n, "xar(a, b, 0)")
            m.vec("bcax", t, n, "bcax(a, b, c)", ops=[opcode(0x4F)])
        out.append(m)
        m = Mod(f"scalarized_{t}")
        vec_ops(m, t, n, ops, False)
        reductions(m, t, n, "", {}, False)
        out.append(m)
        for k in (2, 4):
            m = Mod(f"wide{128 * k}_{t}")
            vec_ops(m, t, k * n, {}, False)
            reductions(m, t, k * n, "", {}, False)
            out.append(m)
    m = Mod("wide384_U8")
    reductions(m, "U8", 48, "", {}, False)
    out.append(m)
    return out


def scalar_module():
    """Comparisons, conversions, counts and selections of every integer type."""
    m = Mod("scalar")
    us, ss = ["U8", "U16", "U32", "U64"], ["I8", "I16", "I32", "I64"]
    for t in us + ss:
        for nm, o in (("lt", "<"), ("le", "<="), ("eq", "=="), ("ne", "!=")):
            m.words(f"{nm}_{t}", t, "Bool", f"x {o} y")
            m.words(f"{nm}64_{t}", t, "U64", f"(x {o} y).toU64() +% 1u64")
            m.words(f"{nm}8_{t}", t, "U8", f"(x {o} y).toU8()")
        m.words(f"sel_{t}", t, t, "if (x < y) y else x")
        m.words(f"wadd_{t}", t, t, "x +% y")
        m.words(f"wmul_{t}", t, t, "x *% y")
        m.words(f"xor_{t}", t, t, "x ^ y")
        for u in us + ss:
            if int(u[1:]) < int(t[1:]):
                m.words(f"trunc_{t}_{u}", t, u, f"x.trunc{u}()")
            m.words(f"chk_{t}_{u}", t, u, f"(x ^ y).checked{u}()")
            if int(u[1:]) > int(t[1:]) and (u[0] == t[0] or t[0] == "U"):
                m.words(f"to_{t}_{u}", t, u, f"x.to{u}()")
    for t in us:
        for f in ("clz", "ctz"):
            m.words(f"{f}_{t}", t, "U64", f"{f}(x | 1{t.lower()}).toU64()")
        m.words(f"shr_{t}", t, t, f"x >> (y & 7{t.lower()})")
        m.words(f"shl_{t}", t, t, f"x << (y & 7{t.lower()})")
        m.words(f"rotl_{t}", t, t, "rotl(x, 3)")
        m.words(f"mulHi_{t}", t, t, "mulHi(x, y)")
        m.words(f"select_{t}", t, t, "select(x < y, x, y)")
        m.words(f"bswap_{t}", t, t, "byteSwap(x)" if t != "U8" else "x")
        m.words(f"bool_{t}", t, "Bool", f"(x < y) != (x & 1{t.lower()} == 1{t.lower()})")
    for nm, o in (("and", "&&"), ("or", "||"), ("eq", "=="), ("ne", "!=")):
        m.words(f"b_{nm}", "Bool", "Bool", f"x {o} y")
        m.words(f"b_{nm}64", "Bool", "U64", f"(x {o} y).toU64()")
    return m


def sh(cmd, **env):
    return subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, **env})


def validate(path):
    if shutil.which("wasm-validate"):
        return sh(["wasm-validate", path])
    return sh(["node", "-e", NODE, path])


def interp(m, src):
    """The interpreter's result of every call."""
    cf = src + ".calls"
    open(cf, "w").write("\n".join(m.calls) + "\n")
    r = sh([CLEVER, "run", src, "--calls", cf])
    lines, out, i = r.stdout.split("\n"), [], 0
    while i < len(lines) and lines[i].startswith(">>> "):
        _, _, nout, nerr, _ = lines[i].split()
        out.append("\n".join(lines[i + 1:i + 1 + int(nout)]) or lines[i + 1 + int(nout)])
        i += 1 + int(nout) + int(nerr)
    return out


def run_wasm(m, sigs, wasm):
    spec = wasm + ".json"
    calls = [c.split() for c in m.calls]
    json.dump({"wasm": wasm, "sigs": {n: s.json() for n, s in sigs.items()},
               "calls": [[c[0], sigs[c[0]].native_args(c[1:])] for c in calls]}, open(spec, "w"))
    r = sh(["node", os.path.join(ROOT, "tools", "wasm_run.mjs"), spec])
    lines = r.stdout.split("\n")
    if len(lines) < len(calls):
        return [f"node: {r.stderr.strip()[:200]}"] * len(calls)
    return [sigs[c[0]].native_got(x) for c, x in zip(calls, lines)]


def want_of(text):
    """An interpreter result as wasm_run.mjs prints it."""
    return "TRAP" if text.startswith("trap:") else "R " + text.replace("\n", " ; ")


def one(m, modes, quick):
    """The complaints about one module."""
    src = os.path.join(OUT, m.name + ".clvr")
    open(src, "w").write("\n\n".join(m.funs) + "\n")
    r = sh([CLEVER, "check", src])
    if r.returncode != 0:
        return [f"{m.name}: {(r.stdout + r.stderr).replace(OUT + '/', '').strip()[:400]}"]
    bad = []
    sigs = clvsig.signatures(open(src).read())
    ref = interp(m, src)
    if len(ref) != len(m.calls):
        return [f"{m.name}: the interpreter answered {len(ref)} of {len(m.calls)} calls"]
    want = [want_of(x) for x in ref]

    def compare(how, wasm):
        for c, w, g in zip(m.calls, want, run_wasm(m, sigs, wasm)):
            if w != g:
                bad.append(f"{m.name} {how}: {c[:120]}: want {w[:100]}, got {g[:100]}")
                return
    if not quick:
        llvm = os.path.join(OUT, m.name + ".llvm.wasm")
        r = sh([CLEVER, "wasm", src, "-o", llvm])
        if r.returncode != 0:
            bad.append(f"{m.name}: clever wasm: {r.stderr.strip()[:300]}")
        else:
            compare("clever wasm", llvm)
    for k, env in enumerate(modes):
        how = "--direct" + "".join(f" {a}={b}" for a, b in env.items())
        wasm = os.path.join(OUT, f"{m.name}.direct{k}.wasm")
        r = sh([CLEVER, "wasm", "--direct", src, "-o", wasm], CLEVER_TV="strict", **env)
        if r.returncode != 0:
            bad.append(f"{m.name} {how}: {r.stderr.strip()[:300]}")
            continue
        v = validate(wasm)
        if v.returncode != 0:
            bad.append(f"{m.name} {how}: invalid module: {v.stderr.strip()[:300]}")
            continue
        if not env:
            code = open(wasm, "rb").read()
            lost = sorted({o.hex() for o in m.ops if o not in code})
            if lost:
                bad.append(f"{m.name} {how}: no {' '.join(lost)} instruction in the module")
        compare(how, wasm)
    return bad


def main():
    if not shutil.which("node"):
        print("wasm --direct: not run (no node)")
        return 0
    os.makedirs(OUT, exist_ok=True)
    mods = vector_modules() + [scalar_module()]
    modes = MODES if "--all" in sys.argv else MODES[:1]
    quick = "--quick" in sys.argv
    if quick:
        mods = [m for m in mods if m.name[:6] in ("native", "scalar") or m.name == "wide384_U8"]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as ex:
        bad = [b for r in ex.map(lambda m: one(m, modes, quick), mods) for b in r]
    for b in bad:
        print(b)
    if not bad:
        n = sum(len(m.funs) for m in mods)
        print(f"wasm --direct: {n} operations in {len(mods)} modules agree with the interpreter"
              f"{'' if quick else ' and `clever wasm`'} ({len(modes)} mode{'s' if len(modes) > 1 else ''})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
