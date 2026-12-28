#!/usr/bin/env python3
"""
Parallel Multi-Feature Differential + SSA Verifier + Complexity + Bloat Fuzzer
for cleverc + clever-nat (ARM64 Mach-O + Linux x86-64 ELF64 + clang -O2).

8 Feature Generators:
  1. scalar_struct  : all int widths, 8B/16B/24B structs, recursion, diamonds, loops, Buf COW
  2. vec_slp        : loop auto-vectorizer (vec_loop) & 2/4/8/16-lane SLP (vec_slp)
  3. adt_option     : enums, payload variants, exhaustive when/is, Option T?/null/?:/smart casts
  4. float_fp       : F32 & F64 IEEE-754 arith, fma, sqrt, abs, neg, comparisons, fromBits/toBits
  5. u128_wide      : U128 mulWide, +%, -%, *%, <<, >>, &, |, ^, /, %, comparisons
  6. vec_intrinsics : explicit Vec<U8,16>/<U32,4>/<U64,2>, loadLe/storeLe, lookup16, laneMask, clmulLo
  7. map_closure    : std HashMap<U64, U64> + capturing closures + indirect calls (calli)
  8. nested_buf     : nested Buf<Buf<U8>>, .share(), COW mutations across branches, slice/append
"""
import argparse, collections, concurrent.futures, os, random, shlex, shutil, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BRIDGE = os.environ.get("CLEVERC_BRIDGE", os.path.join(ROOT, "..", "cleverc"))
CLEVERC = f"{BRIDGE}/bin/cleverc"
CLEVERC_CORE = os.environ.get("CLEVERC_CORE", f"{BRIDGE}/out/dev/cleverc-core")
NAT_BIN = f"{ROOT}/bin/clever-nat"
NAT_RT = f"{ROOT}/rt/natrt.clvr"

PRINT_HEX_MAIN = """
partial fun hexBytes(h: U64): Bytes {
  var out = Bytes()
  for (k in 0u64 until 16u64) {
    val d = ((h >> (60u64 - k * 4u64)) & 15u64).truncU8()
    out.push(if (d < 10u8) 48u8 + d else 87u8 + d)
  }
  out
}
"""

def make_nat_wrapper(tmp, name, extra_flags):
    p = os.path.join(tmp, f"nat_{name}.sh")
    flags = shlex.join(extra_flags)
    with open(p, "w") as f:
        f.write(f"#!/bin/sh\nexport NAT_RT={shlex.quote(NAT_RT)}\ncmd=\"$1\"; shift\nexec {shlex.quote(NAT_BIN)} \"$cmd\" \"$@\" {flags}\n")
    os.chmod(p, 0o755)
    return p

def run_cmd(cmd, cwd=None, env=None, timeout=20):
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout, r.stderr, time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        return -999, "", "TIMEOUT", time.perf_counter() - t0

def gen_scalar_struct(rng, seed):
    n_vars = rng.randint(4, 7)
    lines = [
        f"// scalar_struct seed {seed}",
        "data Pair8(val a: U32, val b: U32)",
        "data Pair16(val x: U64, val y: U64)",
        "data Triple24(val a: U64, val b: U64, val c: U64)",
        "partial fun mk8(x: U32): Pair8 = Pair8(x +% 7u32, (x ^ 0x5Au32) *% 3u32)",
        "partial fun mk16(x: U64): Pair16 = Pair16(x +% 13u64, (x >> 1u64) ^ (x *% 5u64))",
        "partial fun mk24(x: U64): Triple24 = Triple24(x +% 1u64, x *% 3u64, x ^ 0x9E3779B9u64)",
        "partial fun recMix(n: U64, acc: U64): U64 decreases (n) {",
        "  if (n == 0u64) { return acc }",
        "  val p = mk16(acc +% n)",
        "  recMix(n - 1u64, p.x ^ p.y)",
        "}",
        "partial fun compute(seed: U64): U64 {",
    ]
    for i in range(n_vars):
        lines.append(f"  var v{i} = seed *% {rng.randint(1,97)}u64 +% {rng.randint(0,255)}u64")
    lines.append(f"  var s32: I32 = {rng.randint(-1000, 1000)}i32")
    lines.append(f"  var u8v: U8 = {rng.randint(0, 255)}u8")
    lines.append(f"  var u16v: U16 = {rng.randint(0, 65535)}u16")
    ops = ["+%", "-%", "*%", "&", "|", "^"]
    for step in range(rng.randint(10, 18)):
        kind = rng.choice(["alu", "shift", "diamond", "i32", "u8u16", "struct", "loop"])
        d, a, b = rng.randrange(n_vars), rng.randrange(n_vars), rng.randrange(n_vars)
        if kind == "alu":
            lines.append(f"  v{d} = v{a} {rng.choice(ops)} v{b}")
        elif kind == "shift":
            lines.append(f"  v{d} = (v{a} {rng.choice(['<<','>>'])} {rng.randint(0,63)}u64) ^ v{b}")
        elif kind == "diamond":
            lines.append(f"  val c_{step} = (v{a} & 255u64) {rng.choice(['<','<=','>','>=','==','!='])} {rng.randint(0,200)}u64")
            lines.append(f"  v{d} = if (c_{step}) v{a} +% {rng.randint(1,99)}u64 else v{b} ^ {rng.randint(1,99)}u64")
        elif kind == "i32":
            lines.append(f"  s32 = (s32 +% {rng.randint(-50,50)}i32) ^ (v{a}.truncI32() >> {rng.randint(0,31)}i32)")
            lines.append(f"  if (s32 < 0i32) {{ v{d} = v{d} +% s32.toI64().truncU64() }}")
        elif kind == "u8u16":
            lines.append(f"  u8v = (u8v +% v{a}.truncU8()) ^ {rng.randint(1,255)}u8")
            lines.append(f"  u16v = (u16v +% u8v.toU16()) *% {rng.randint(1,31)}u16")
            lines.append(f"  v{d} = v{d} ^ u16v.toU64()")
        elif kind == "struct":
            lines.append(f"  val p8_{step} = mk8(v{a}.truncU32())")
            lines.append(f"  val p16_{step} = mk16(v{b})")
            lines.append(f"  val p24_{step} = mk24(v{d})")
            lines.append(f"  v{d} = p8_{step}.a.toU64() +% p8_{step}.b.toU64() ^ p16_{step}.x +% p16_{step}.y ^ p24_{step}.a +% p24_{step}.b ^ p24_{step}.c")
        elif kind == "loop":
            cnt = rng.randint(3, 30)
            lines.append(f"  for (k_{step} in 0u64 until {cnt}u64) {{")
            lines.append(f"    v{d} = (v{d} +% k_{step} *% {rng.randint(1,17)}u64) ^ (v{a} >> (k_{step} & 7u64))")
            if rng.random() < 0.4:
                lines.append(f"    if ((v{d} & 31u64) == 17u64) {{ break }}")
            lines.append("  }")
    blen = rng.choice([0, 1, 7, 15, 16, 17, 31, 32, 33, 65])
    lines += [
        "  var buf = Buf<U8>()",
        f"  for (i in 0u64 until {blen}u64) {{ buf.push(((i *% 19u64 +% v0) & 255u64).truncU8()) }}",
        "  var b2 = buf.share()",
        "  b2.push(0x5Au8)",
        "  var acc = recMix(6u64, v0 +% v1)",
        "  for (i in 0u64 until buf.len) { acc = acc *% 131u64 +% buf[i].toU64() }",
        "  for (i in 0u64 until b2.len) { acc = acc *% 137u64 ^ b2[i].toU64() }",
        "  acc ^ s32.toI64().truncU64() ^ u16v.toU64()",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 4u64) { h = h *% 1099511628211u64 ^ compute(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_vec_slp(rng, seed):
    ty, lanes, suffix, mask = rng.choice([
        ("U8", 16, "u8", "0xFFu64"),
        ("U16", 8, "u16", "0xFFFFu64"),
        ("U32", 4, "u32", "0xFFFFFFFFu64"),
        ("U64", 2, "u64", "0xFFFFFFFFFFFFFFFFu64"),
    ])
    trunc = f".trunc{ty}()" if ty != "U64" else ""
    to64 = ".toU64()" if ty != "U64" else ""
    n = rng.choice([0, 1, 2, 3, 7, 8, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 127, 131, 259])
    kconst = rng.randint(0, 250)
    op = rng.choice(["+%", "-%", "^", "|", "&"])
    mode = rng.choice(["const_fill", "inv_fill", "ewise", "reduce", "slp_stores"])
    sz = max(n, lanes * 2)
    lines = [
        f"// vec_slp seed {seed} ty={ty} n={n} mode={mode}",
        f"partial fun runCase(inv: {ty}): U64 {{",
        f"  var a = Buf<{ty}>.zeros({sz}u64)",
        f"  var b = Buf<{ty}>.zeros({sz}u64)",
        f"  var c = Buf<{ty}>.zeros({sz}u64)",
        f"  for (i in 0u64 until {sz}u64) {{",
        f"    a[i] = ((i *% 37u64 +% 11u64) & {mask}){trunc}",
        f"    b[i] = ((i *% 53u64 +% 29u64) & {mask}){trunc}",
        f"    c[i] = 0xAAu64{trunc}",
        "  }",
    ]
    if mode == "const_fill":
        lines.append(f"  for (i in 0u64 until {n}u64) {{ c[i] = {kconst}{suffix} }}")
    elif mode == "inv_fill":
        lines.append(f"  for (i in 0u64 until {n}u64) {{ c[i] = inv }}")
    elif mode == "ewise":
        lines.append(f"  for (i in 0u64 until {n}u64) {{ c[i] = (a[i] {op} b[i]) ^ inv }}")
    elif mode == "reduce":
        lines.append(f"  var r: {ty} = 0{suffix}")
        lines.append(f"  for (i in 0u64 until {n}u64) {{ r = r +% (a[i] ^ b[i]) }}")
        lines.append("  c[0] = r")
    else:
        for q in range(lanes):
            lines.append(f"  c[{q}u64] = (a[{q}u64] {op} b[{q}u64]) +% {q + 1}{suffix}")
        for q in range(lanes):
            lines.append(f"  c[{lanes + q}u64] = (a[{lanes + q}u64] ^ inv) +% {kconst}{suffix}")
    lines += [
        "  var h = 14695981039346656037u64",
        f"  for (i in 0u64 until c.len) {{ h = (h ^ c[i]{to64}) *% 1099511628211u64 }}",
        "  h",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        f"  val h = runCase({rng.randint(1, 200)}{suffix}) ^ runCase(0{suffix})",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_adt_option(rng, seed):
    k1, k2, k3 = rng.randint(1, 99), rng.randint(1, 99), rng.randint(1, 99)
    lines = [
        f"// adt_option seed {seed}",
        "enum Val {",
        "  Empty,",
        "  Small(val x: U32),",
        "  Pair(val a: U64, val b: U64),",
        "  Blob(val tag: U8, val data: Bytes)",
        "}",
        "partial fun makeVal(i: U64): Val {",
        "  val r = i & 3u64",
        "  if (r == 0u64) { return Val.Empty }",
        f"  if (r == 1u64) {{ return Val.Small((i *% {k1}u64).truncU32()) }}",
        f"  if (r == 2u64) {{ return Val.Pair(i +% {k2}u64, i *% {k3}u64) }}",
        "  var b = Bytes()",
        "  val ln = (i & 15u64) +% 1u64",
        "  for (j in 0u64 until ln) { b.push(((i +% j *% 7u64) & 255u64).truncU8()) }",
        "  Val.Blob((i & 255u64).truncU8(), b)",
        "}",
        "partial fun optLookup(i: U64): U64? {",
        f"  if ((i % {rng.randint(3, 7)}u64) == 0u64) {{ return null }}",
        f"  i *% {k2}u64 +% {k1}u64",
        "}",
        "partial fun evalVal(v: Val, salt: U64): U64 {",
        "  val opt = optLookup(salt)",
        "  val bonus = opt ?: (salt ^ 0x5555u64)",
        "  val base = when (v) {",
        "    Val.Empty -> 17u64 +% bonus",
        "    is Val.Small -> v.x.toU64() *% 3u64 ^ bonus",
        "    is Val.Pair -> (v.a +% v.b) ^ bonus",
        "    is Val.Blob -> {",
        "      var s = v.tag.toU64()",
        "      for (j in 0u64 until v.data.len) { s = s *% 31u64 +% v.data[j].toU64() }",
        "      s ^ bonus",
        "    }",
        "  }",
        "  if (opt != null) { return base +% opt }",
        "  base ^ 0xFFu64",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 14695981039346656037u64",
        f"  for (i in 0u64 until {rng.randint(15, 45)}u64) {{",
        "    val v = makeVal(i)",
        "    h = (h ^ evalVal(v, i +% 3u64)) *% 1099511628211u64",
        "  }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_float_fp(rng, seed):
    # Mix finite, negative zero, fractional, large/small F64 & F32 values (avoid non-canonical NaN payload diffs)
    vals = [0.0, -0.0, 1.0, -1.0, 0.5, -2.25, 3.141592653589793, 1e-6, 1e6, 42.75, -99.125]
    a0, b0, c0 = rng.choice(vals), rng.choice(vals), rng.choice(vals)
    lines = [
        f"// float_fp seed {seed}",
        "partial fun fpMix(seed: U64): U64 {",
        f"  var x: F64 = {a0!r}",
        f"  var y: F64 = {b0!r}",
        f"  var z: F64 = {c0!r}",
        "  var f32a: F32 = 1.5f32",
        "  var f32b: F32 = -0.25f32",
        "  var acc = 0u64",
        f"  for (i in 0u64 until {rng.randint(8, 25)}u64) {{",
        "    val t = F64.fromBits((0x3FF0000000000000u64 | ((seed +% i) << 44u64)) & 0x3FFFFFFFFFFFFFFFu64)",
        f"    x = x {rng.choice(['+','-','*'])} t",
        "    y = y.fma(t, z)",
        "    val sq = (x.abs() + 1.0).sqrt()",
        "    if (x < y) { z = z + sq * 0.5 } else { z = z - sq * 0.25 }",
        "    if (z == y || x >= 0.0) { acc = acc +% 1u64 }",
        "    f32a = f32a.fma(f32b, 0.125f32)",
        "    f32b = (-f32b) + 0.0625f32",
        "    acc = (acc *% 131u64) ^ x.toBits() ^ y.toBits() ^ z.toBits() ^ f32a.toBits().toU64()",
        "  }",
        "  acc",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 5u64) { h = h *% 1099511628211u64 ^ fpMix(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_u128_wide(rng, seed):
    sh1, sh2 = rng.randint(0, 127), rng.randint(1, 127)
    lines = [
        f"// u128_wide seed {seed}",
        "partial fun step128(a: U128, b: U128): U128 {",
        f"  val p = (a +% b) ^ (a << {sh1}u128)",
        f"  val q = (b *% a) +% (p >> {sh2}u128)",
        "  if (q > p) q -% p else p +% q",
        "}",
        "partial fun run128(seed: U64): U64 {",
        f"  var x = mulWide(seed +% {rng.randint(1,999)}u64, 0x9E3779B97F4A7C15u64)",
        f"  var y = (seed.toU128() << 64u128) | {rng.randint(1, 99999)}u128",
        f"  for (i in 0u64 until {rng.randint(6, 20)}u64) {{",
        "    x = step128(x, y +% i.toU128())",
        "    y = mulWide(x.truncU64(), (x >> 64u128).truncU64() | 1u64)",
        "    val d = (y & 0xFFFFu128) | 1u128",
        "    val q = x / d",
        "    val r = x % d",
        "    x = x ^ q +% r",
        "  }",
        "  x.truncU64() ^ (x >> 64u128).truncU64()",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 5u64) { h = h *% 1099511628211u64 ^ run128(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_vec_intrinsics(rng, seed):
    # Deliberately mixes explicit Vec.loadLe inside if/else branches (where clever-git bug lived!),
    # Vec<U8,16>, Vec<U32,4>, Vec<U64,2>, lookup16, laneMask, clmulLo, storeLe, Vec.from!
    tbl = ", ".join([f"{rng.randint(0, 15)}u8" for _ in range(16)])
    lines = [
        f"// vec_intrinsics seed {seed}",
        f"const TBL: Array<U8, 16> = [{tbl}]",
        "partial fun mkBuf(seed: U64, n: U64): Bytes {",
        "  var b = Bytes()",
        "  for (i in 0u64 until n) { b.push(((i *% 37u64 +% seed *% 13u64 +% 5u64) & 255u64).truncU8()) }",
        "  b",
        "}",
        "partial fun simdWork(seed: U64): U64 {",
        "  var out = Bytes.zeros(64u64)",
        "  val inp = mkBuf(seed, 64u64)",
        "  var acc = 0u64",
        "  if ((seed & 1u64) == 0u64) {",
        "    // Load from temporary Bytes inside a branch -> tests dzDropTemps dominance!",
        "    val v0 = Vec<U8, 16>.loadLe(mkBuf(seed +% 1u64, 32u64), 0u64)",
        "    val v1 = Vec<U8, 16>.loadLe(inp, 16u64)",
        "    val idx = v1 & Vec<U8, 16>.splat(15u8)",
        "    val lu = lookup16(v0, idx)",
        "    val eqm = laneMask(lu.eq(Vec<U8, 16>.splat(v0.lane(0))))",
        "    (lu +% v1).storeLe(out, 0u64)",
        "    acc = acc ^ eqm",
        "  } else {",
        "    val a = Vec<U32, 4>.loadLe(inp, 0u64)",
        "    val b = Vec<U32, 4>.loadLe(inp, 16u64)",
        "    val c = (a +% b) ^ rotl(b, 7)",
        "    val c8 = Vec<U8, 16>.from(c)",
        "    c8.storeLe(out, 0u64)",
        "    val cm = clmulLo(Vec<U64, 2>.from(c), Vec<U64, 2>.splat(0x0101010101010101u64))",
        "    acc = acc ^ cm.lane(0) ^ cm.lane(1)",
        "  }",
        "  for (i in 0u64 until 32u64) { acc = acc *% 131u64 +% out[i].toU64() }",
        "  acc",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 6u64) { h = h *% 1099511628211u64 ^ simdWork(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_map_closure(rng, seed):
    n_ins = rng.randint(10, 45)
    k1 = rng.randint(3, 97)
    lines = [
        f"// map_closure seed {seed}",
        "import std.*",
        "partial fun runMap(seed: U64): U64 {",
        "  var m = hashMapOf<U64, U64>()",
        f"  for (i in 0u64 until {n_ins}u64) {{",
        f"    val k = (i *% {k1}u64 ^ seed) & 63u64",
        "    val v = i *% 131u64 +% seed",
        "    m.set(k, v)",
        "  }",
        f"  for (i in 0u64 until {n_ins // 2}u64) {{",
        f"    val k = (i *% {k1}u64 ^ seed) & 31u64",
        "    if ((i & 1u64) == 0u64) { val _ = m.remove(k) }",
        "  }",
        "  var acc = 0u64",
        "  val salt = seed *% 17u64 +% 3u64",
        "  m.forEach { k, v -> acc = acc +% ((k *% 1000003u64) ^ (v +% salt)) }",
        "  for (i in 0u64 until 64u64) {",
        "    val got = m.get(i) ?: 0u64",
        "    acc = acc ^ (got *% (i +% 1u64))",
        "  }",
        "  acc +% (m.len() << 48u64)",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 4u64) { h = h *% 1099511628211u64 ^ runMap(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_nested_buf(rng, seed):
    n_outer = rng.randint(4, 14)
    lines = [
        f"// nested_buf seed {seed}",
        "partial fun mkInner(seed: U64, len: U64): Bytes {",
        "  var b = Bytes()",
        "  for (i in 0u64 until len) { b.push(((seed *% 29u64 +% i *% 7u64) & 255u64).truncU8()) }",
        "  b",
        "}",
        "partial fun runNested(seed: U64): U64 {",
        "  var grid = Buf<Bytes>()",
        f"  for (i in 0u64 until {n_outer}u64) {{",
        "    grid.push(mkInner(seed +% i, (i *% 5u64 +% 3u64) & 63u64))",
        "  }",
        "  var copy = grid.share()",
        "  if ((seed & 1u64) == 0u64) {",
        "    copy.push(mkInner(seed +% 99u64, 19u64))",
        "    val tmp = copy[0].share()",
        "    copy[0].append(tmp)",
        "  } else {",
        "    var extra = copy[copy.len - 1u64].share()",
        "    extra.push(0xEEu8)",
        "    copy.push(extra)",
        "  }",
        "  var h = 14695981039346656037u64",
        "  for (i in 0u64 until grid.len) {",
        "    for (j in 0u64 until grid[i].len) { h = (h ^ grid[i][j].toU64()) *% 1099511628211u64 }",
        "  }",
        "  for (i in 0u64 until copy.len) {",
        "    for (j in 0u64 until copy[i].len) { h = (h ^ (copy[i][j].toU64() +% 1u64)) *% 1099511628211u64 }",
        "  }",
        "  h",
        "}",
        PRINT_HEX_MAIN,
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 5u64) { h = h *% 1099511628211u64 ^ runNested(s +% 1u64) }",
        "  io.out.println(hexBytes(h)); 0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

GENERATORS = [
    ("scalar_struct",  gen_scalar_struct),
    ("vec_slp",        gen_vec_slp),
    ("adt_option",     gen_adt_option),
    ("float_fp",       gen_float_fp),
    ("u128_wide",      gen_u128_wide),
    ("vec_intrinsics", gen_vec_intrinsics),
    ("map_closure",    gen_map_closure),
    ("nested_buf",     gen_nested_buf),
]

def text_insn_count(bin_path):
    try:
        r = subprocess.run(["size", "-m", bin_path], capture_output=True, text=True, timeout=5)
        for line in r.stdout.splitlines():
            if "Section __text:" in line:
                return int(line.split(":")[1].strip().split()[0]) // 4
    except Exception:
        pass
    return 0

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--total", type=int, default=2000)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--clang-every", type=int, default=4)
    ap.add_argument("--x64-every", type=int, default=5)
    ap.add_argument("--randpass-every", type=int, default=8)
    ap.add_argument("--seed", type=int, default=20261129)
    ap.add_argument("--keep-fails", default="/tmp/sweep/hunt/fuzz_fails")
    args = ap.parse_args()

    tmp = tempfile.mkdtemp(prefix="clever_fuzz_")
    os.makedirs(args.keep_fails, exist_ok=True)
    wrap_ver = make_nat_wrapper(tmp, "ver", ["--verify"])
    wrap_o0 = make_nat_wrapper(tmp, "o0", ["-O0", "--verify"])

    # Spin up ONE persistent Docker container for fast x86-64 ELF64 execution
    docker_cid = None
    if args.x64_every > 0:
        rc, out, _, _ = run_cmd(["docker", "run", "-d", "--rm", "--platform", "linux/amd64", "-v", f"{tmp}:/w", "alpine:3.20", "sleep", "3600"], timeout=30)
        if rc == 0:
            docker_cid = out.strip()
        else:
            shutil.rmtree(tmp, ignore_errors=True)
            sys.exit("Could not start Docker for requested x64 checks")

    env_base = os.environ.copy()
    env_base["CLEVERC_CORE"] = CLEVERC_CORE
    env_ver = env_base.copy(); env_ver["CLEVER_NAT"] = wrap_ver
    env_o0 = env_base.copy(); env_o0["CLEVER_NAT"] = wrap_o0

    t_start = time.perf_counter()

    def run_one(idx):
        rng = random.Random(args.seed * 1000003 + idx)
        fam_name, gen_fn = GENERATORS[idx % len(GENERATORS)]
        src = gen_fn(rng, idx)
        # Isolate each program from enclosing packages and other concurrent seeds.
        pkg = os.path.join(tmp, str(idx))
        os.mkdir(pkg)
        with open(os.path.join(pkg, "clever.toml"), "w") as manifest:
            manifest.write('[package]\nname = "fuzz"\n')
        sp = os.path.join(pkg, f"t_{idx}_{fam_name}.clvr")
        with open(sp, "w") as f: f.write(src)
        b_o2 = os.path.join(tmp, f"b_{idx}_o2")
        b_o0 = os.path.join(tmp, f"b_{idx}_o0")
        b_cc = os.path.join(tmp, f"b_{idx}_cc")
        b_x64 = os.path.join(tmp, f"b_{idx}_x64")
        b_rp = os.path.join(tmp, f"b_{idx}_rp")

        do_clang = (args.clang_every > 0 and idx % args.clang_every == 0)
        do_x64 = (docker_cid is not None and args.x64_every > 0 and idx % args.x64_every == 0)
        do_rp = (args.randpass_every > 0 and idx % args.randpass_every == 0)

        res = {"idx": idx, "fam": fam_name, "ok": True, "err": "", "x64": False, "cc": False, "rp": False, "bloat": None}
        try:
            rc2, _, e2, _ = run_cmd([CLEVERC, "build", "--backend=nat", sp, "-o", b_o2], env=env_ver)
            rc0, _, e0, _ = run_cmd([CLEVERC, "build", "--backend=nat", sp, "-o", b_o0], env=env_o0)
            if rc2 != 0 or rc0 != 0:
                res["ok"] = False
                res["err"] = f"COMPILE FAIL o2={rc2} o0={rc0}: {(e2 if rc2 else e0).strip()[:280]}"
                shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                return res

            r2, out2, _, _ = run_cmd([b_o2])
            r0, out0, _, _ = run_cmd([b_o0])
            if not (r2 == r0 == 0 and out2 == out0):
                res["ok"] = False
                res["err"] = f"MISCOMPILE o2 vs o0: rc=({r2},{r0}) o2={out2.strip()!r} o0={out0.strip()!r}"
                shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                return res

            if do_clang:
                rcc, _, ec, _ = run_cmd([CLEVERC, "build", sp, "-o", b_cc], env=env_base)
                if rcc != 0:
                    res["ok"] = False
                    res["err"] = f"C-BACKEND FAIL rc={rcc}: {ec.strip()[:200]}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                rc, outc, _, _ = run_cmd([b_cc])
                if rc != 0 or outc != out2:
                    res["ok"] = False
                    res["err"] = f"MISCOMPILE nat vs clang: rc=({r2},{rc}) nat={out2.strip()!r} cc={outc.strip()!r}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                res["cc"] = True
                ni = text_insn_count(b_o2)
                ci = text_insn_count(b_cc)
                if ni > 0 and ci > 0:
                    res["bloat"] = (ni, ci)

            if do_x64:
                rcx, _, ex, _ = run_cmd([CLEVERC, "build", "--backend=nat", "--target=x64", sp, "-o", b_x64], env=env_ver)
                if rcx != 0:
                    res["ok"] = False
                    res["err"] = f"X64 COMPILE FAIL rc={rcx}: {ex.strip()[:220]}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                rx, outx, exr, _ = run_cmd(["docker", "exec", docker_cid, f"/w/b_{idx}_x64"], timeout=15)
                if rx != 0 or outx != out2:
                    res["ok"] = False
                    res["err"] = f"X64 MISCOMPILE rx={rx} x64={outx.strip()!r} a64={out2.strip()!r} {exr.strip()[:120]}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                res["x64"] = True

            if do_rp:
                mask = rng.randint(0, 4095)
                wrp = make_nat_wrapper(tmp, f"rp_{idx}", ["--verify", "--passes", str(mask)])
                env_rp = env_base.copy(); env_rp["CLEVER_NAT"] = wrp
                rcp, _, ep, _ = run_cmd([CLEVERC, "build", "--backend=nat", sp, "-o", b_rp], env=env_rp)
                try: os.remove(wrp)
                except OSError: pass
                if rcp != 0:
                    res["ok"] = False
                    res["err"] = f"RANDPASS({mask}) COMPILE FAIL rc={rcp}: {ep.strip()[:220]}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                rp_rc, outp, _, _ = run_cmd([b_rp])
                if rp_rc != 0 or outp != out2:
                    res["ok"] = False
                    res["err"] = f"RANDPASS({mask}) MISCOMPILE rc={rp_rc} rp={outp.strip()!r} o2={out2.strip()!r}"
                    shutil.copy(sp, os.path.join(args.keep_fails, os.path.basename(sp)))
                    return res
                res["rp"] = True
        finally:
            for p in (sp, b_o2, b_o0, b_cc, b_x64, b_rp):
                try: os.remove(p)
                except OSError: pass
        return res

    fam_ok = collections.Counter()
    fam_fail = collections.Counter()
    fam_bloat = collections.defaultdict(list)
    x64_n = 0; cc_n = 0; rp_n = 0; fails = []

    print(f"=== Supercharged Parallel Fuzzer: {args.total} seeds x 8 families, {args.workers} workers, --verify ON ===", flush=True)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(run_one, i) for i in range(args.total)]
            done = 0
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                done += 1
                if r["ok"]:
                    fam_ok[r["fam"]] += 1
                    if r["x64"]: x64_n += 1
                    if r["cc"]: cc_n += 1
                    if r["rp"]: rp_n += 1
                    if r["bloat"]: fam_bloat[r["fam"]].append(r["bloat"])
                else:
                    fam_fail[r["fam"]] += 1
                    fails.append(r)
                    if len(fails) <= 25:
                        print(f"  FAIL #{r['idx']} [{r['fam']}]: {r['err']}", flush=True)
                if done % 250 == 0 or done == args.total:
                    dt = time.perf_counter() - t_start
                    print(f"  progress: {done}/{args.total} ({done/dt:.1f} progs/s, {len(fails)} fails, {cc_n} clang-diff, {x64_n} x64-docker, {rp_n} randpass)", flush=True)
    finally:
        if docker_cid:
            subprocess.run(["docker", "rm", "-f", docker_cid], capture_output=True)
        shutil.rmtree(tmp, ignore_errors=True)

    dt = time.perf_counter() - t_start
    print(f"\n=== FINAL SUMMARY ({dt:.1f}s, {args.total/dt:.1f} progs/s) ===")
    print(f"TOTAL: {args.total - len(fails)}/{args.total} PASS | {len(fails)} FAILS | clang-O2 diffs: {cc_n} | x86-64 ELF64 diffs: {x64_n} | random --passes: {rp_n}")
    print("\nPer-family results & static __text insns (nat vs clang-O2):")
    for fam, _ in GENERATORS:
        ok, fl = fam_ok[fam], fam_fail[fam]
        bl = fam_bloat[fam]
        if bl:
            avg_n = sum(x[0] for x in bl) / len(bl)
            avg_c = sum(x[1] for x in bl) / len(bl)
            bstr = f"avg __text: nat {avg_n:.0f} vs clang {avg_c:.0f} ({avg_n/avg_c:.2f}x)"
        else:
            bstr = ""
        print(f"  {fam:16s}: {ok:4d} pass, {fl:3d} fail   {bstr}")
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
