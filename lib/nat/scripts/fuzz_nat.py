#!/usr/bin/env python3
"""
Differential + Complexity + Corpus Fuzzer for cleverc + clever-nat.
Hunts for:
  1. SSA IR verification failures (--verify after every pass)
  2. Miscompiles: nat -O2 vs nat -O0 vs clang -O2 (and Linux x86-64 ELF64 in Docker)
  3. Vectorizer & SLP edge cases (U8/U16/U32/U64/I32/I64, non-multiple lengths, 2/4/8/16-lane SLP)
  4. Compile-time O(N^2)/O(2^N) cliffs across scaling sizes N=20,40,80
"""
import argparse, os, random, subprocess, sys, tempfile, time

BRIDGE = "/Users/betterclever/projects/cleverc-nat-bridge"
CLEVERC = f"{BRIDGE}/bin/cleverc"
CLEVERC_CORE = f"{BRIDGE}/out/dev/cleverc-core"
NAT_BIN = "/Users/betterclever/projects/clever-nat/bin/clever-nat"
NAT_CORE = "/Users/betterclever/projects/clever-nat/out/nat-core"
NAT_RT = "/Users/betterclever/projects/clever-nat/rt/natrt.clvr"

def make_nat_wrapper(tmp, extra_flags):
    p = os.path.join(tmp, f"nat_wrap_{'_'.join(extra_flags).replace('-', '')}.sh")
    flags = " ".join(extra_flags)
    with open(p, "w") as f:
        f.write(f"#!/bin/sh\nexport NAT_RT={NAT_RT}\ncmd=\"$1\"; shift\nexec {NAT_BIN} \"$cmd\" {flags} \"$@\"\n")
    os.chmod(p, 0o755)
    return p

def run_cmd(cmd, cwd=None, env=None, timeout=15):
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout, r.stderr, time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        return -999, "", "TIMEOUT", time.perf_counter() - t0

def gen_scalar_prog(rng, seed):
    """Random CleverLang program exercising widths, structs (8B/16B/24B), loops, diamonds, Buf COW, recursion."""
    n_vars = rng.randint(4, 8)
    s8_a = rng.randint(1, 50)
    s16_a = rng.randint(1, 500)
    lines = [
        f"// seed {seed}",
        "data Pair8(val a: U32, val b: U32)",
        "data Pair16(val x: U64, val y: U64)",
        "data Triple24(val a: U64, val b: U64, val c: U64)",
        "",
        "partial fun mk8(x: U32): Pair8 = Pair8(x +% 7u32, (x ^ 0x5Au32) *% 3u32)",
        "partial fun mk16(x: U64): Pair16 = Pair16(x +% 13u64, (x >> 1u64) ^ (x *% 5u64))",
        "partial fun mk24(x: U64): Triple24 = Triple24(x +% 1u64, x *% 3u64, x ^ 0x9E3779B9u64)",
        "",
        "partial fun recMix(n: U64, acc: U64): U64 decreases (n) {",
        "  if (n == 0u64) { return acc }",
        "  val p = mk16(acc +% n)",
        "  recMix(n - 1u64, p.x ^ p.y)",
        "}",
        "",
        "partial fun compute(seed: U64): U64 {",
    ]
    for i in range(n_vars):
        lines.append(f"  var v{i} = seed *% {rng.randint(1,97)}u64 +% {rng.randint(0,255)}u64")
    lines.append(f"  var s32: I32 = {rng.randint(-1000, 1000)}i32")
    lines.append(f"  var u8v: U8 = {rng.randint(0, 255)}u8")
    lines.append(f"  var u16v: U16 = {rng.randint(0, 65535)}u16")
    # Random arithmetic, bitops, shifts, diamonds, nested loops
    ops = ["+%", "-%", "*%", "&", "|", "^"]
    for step in range(rng.randint(10, 22)):
        kind = rng.choice(["alu", "shift", "diamond", "i32", "u8u16", "struct", "loop"])
        d = rng.randrange(n_vars)
        a = rng.randrange(n_vars)
        b = rng.randrange(n_vars)
        if kind == "alu":
            op = rng.choice(ops)
            lines.append(f"  v{d} = v{a} {op} v{b}")
        elif kind == "shift":
            sh = rng.randint(0, 63)
            sop = rng.choice(["<<", ">>"])
            lines.append(f"  v{d} = (v{a} {sop} {sh}u64) ^ v{b}")
        elif kind == "diamond":
            cmpop = rng.choice(["<", "<=", ">", ">=", "==", "!="])
            cval = rng.randint(0, 200)
            lines.append(f"  val c_{step} = (v{a} & 255u64) {cmpop} {cval}u64")
            lines.append(f"  v{d} = if (c_{step}) v{a} +% {rng.randint(1,99)}u64 else v{b} ^ {rng.randint(1,99)}u64")
        elif kind == "i32":
            sh = rng.randint(0, 31)
            lines.append(f"  s32 = (s32 +% {rng.randint(-50,50)}i32) ^ (v{a}.truncI32() >> {sh}i32)")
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
            cnt = rng.randint(3, 35)
            lines.append(f"  for (k_{step} in 0u64 until {cnt}u64) {{")
            lines.append(f"    v{d} = (v{d} +% k_{step} *% {rng.randint(1,17)}u64) ^ (v{a} >> (k_{step} & 7u64))")
            if rng.random() < 0.4:
                lines.append(f"    if ((v{d} & 31u64) == 17u64) {{ break }}")
            lines.append("  }")
    # Buf COW + sub + mutation
    blen = rng.choice([0, 1, 7, 15, 16, 17, 31, 32, 33, 65])
    lines += [
        "  var buf = Buf<U8>()",
        f"  for (i in 0u64 until {blen}u64) {{ buf.push(((i *% 19u64 +% v0) & 255u64).truncU8()) }}",
        "  var b2 = buf.share()",
        "  b2.push(0x5Au8)",
        "  var acc = recMix(7u64, v0 +% v1)",
        "  for (i in 0u64 until buf.len) { acc = acc *% 131u64 +% buf[i].toU64() }",
        "  for (i in 0u64 until b2.len) { acc = acc *% 137u64 ^ b2[i].toU64() }",
    ]
    for i in range(n_vars):
        lines.append(f"  acc = acc ^ (v{i} *% {i*2+3}u64)")
    lines += [
        "  acc ^ s32.toI64().truncU64() ^ u16v.toU64()",
        "}",
        "",
        "partial fun main(io: Io): U8 {",
        "  var h = 0u64",
        "  for (s in 0u64 until 5u64) { h = h *% 1099511628211u64 ^ compute(s +% 1u64) }",
        "  var out = Bytes()",
        "  var x = h",
        "  for (k in 0u64 until 16u64) {",
        "    val d = ((x >> (60u64 - k * 4u64)) & 15u64).truncU8()",
        "    out.push(if (d < 10u8) 48u8 + d else 87u8 + d)",
        "  }",
        "  io.out.println(out)",
        "  0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def gen_vec_slp_prog(rng, seed):
    """Random CleverLang program targeting loop auto-vectorizer (vec_loop) & 2/4/8/16-lane SLP (vec_slp)."""
    ty, lanes, suffix, mask = rng.choice([
        ("U8", 16, "u8", "0xFFu64"),
        ("U16", 8, "u16", "0xFFFFu64"),
        ("U32", 4, "u32", "0xFFFFFFFFu64"),
        ("U64", 2, "u64", "0xFFFFFFFFFFFFFFFFu64"),
    ])
    trunc = f".trunc{ty}()" if ty != "U64" else ""
    to64 = ".toU64()" if ty != "U64" else ""
    n = rng.choice([0, 1, 2, 3, 7, 8, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 127, 128, 131, 259])
    kconst = rng.randint(0, 250)
    op = rng.choice(["+%", "-%", "^", "|", "&"])
    mode = rng.choice(["const_fill", "inv_fill", "ewise", "reduce", "slp_stores"])
    lines = [
        f"// vec/slp seed {seed} ty={ty} n={n} mode={mode}",
        f"partial fun runCase(inv: {ty}): U64 {{",
        f"  var a = Buf<{ty}>.zeros({max(n, lanes * 2)}u64)",
        f"  var b = Buf<{ty}>.zeros({max(n, lanes * 2)}u64)",
        f"  var c = Buf<{ty}>.zeros({max(n, lanes * 2)}u64)",
        f"  for (i in 0u64 until {max(n, lanes * 2)}u64) {{",
        f"    a[i] = ((i *% 37u64 +% 11u64) & {mask}){trunc}",
        f"    b[i] = ((i *% 53u64 +% 29u64) & {mask}){trunc}",
        f"    c[i] = 0xAAu64{trunc if ty != 'U64' else ''}",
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
    elif mode == "slp_stores":
        # Emit straight-line `lanes` (2, 4, 8, or 16) consecutive stores to trigger vec_slp!
        for q in range(lanes):
            lines.append(f"  c[{q}u64] = (a[{q}u64] {op} b[{q}u64]) +% {q + 1}{suffix}")
        for q in range(lanes):
            lines.append(f"  c[{lanes + q}u64] = (a[{lanes + q}u64] ^ inv) +% {kconst}{suffix}")
    lines += [
        "  var h = 14695981039346656037u64",
        f"  for (i in 0u64 until c.len) {{ h = (h ^ c[i]{to64}) *% 1099511628211u64 }}",
        "  h",
        "}",
        "partial fun main(io: Io): U8 {",
        f"  val h = runCase({rng.randint(1, 200)}{suffix}) ^ runCase(0{suffix})",
        "  var out = Bytes()",
        "  for (k in 0u64 until 16u64) {",
        "    val d = ((h >> (60u64 - k * 4u64)) & 15u64).truncU8()",
        "    out.push(if (d < 10u8) 48u8 + d else 87u8 + d)",
        "  }",
        "  io.out.println(out)",
        "  0u8",
        "}",
    ]
    return "\n".join(lines) + "\n"

def run_complexity_fuzzer(tmp, env_verify):
    print("=== Complexity / Scaling Fuzzer (O(N^2) / O(2^N) detector) ===")
    cliffs = 0
    kinds = ["bin_chain", "logic_chain", "if_chain", "many_locals"]
    for kind in kinds:
        times = []
        for N in (20, 40, 80):
            src_p = os.path.join(tmp, f"scale_{kind}_{N}.clvr")
            out_p = os.path.join(tmp, f"scale_{kind}_{N}")
            if kind == "bin_chain":
                expr = " +% ".join([f"(x +% {i}u64)" for i in range(N)])
                code = f"partial fun f(x: U64): U64 = {expr}\npartial fun main(io: Io): U8 {{ if (f(1u64) == 0u64) {{ return 1u8 }}; 0u8 }}\n"
            elif kind == "logic_chain":
                expr = " || ".join([f"(x == {i}u64)" for i in range(N)])
                code = f"partial fun f(x: U64): Bool = {expr}\npartial fun main(io: Io): U8 {{ if (f(999u64)) {{ return 1u8 }}; 0u8 }}\n"
            elif kind == "if_chain":
                body = "\n".join([f"  if (x == {i}u64) {{ return {i*3+1}u64 }}" for i in range(N)])
                code = f"partial fun f(x: U64): U64 {{\n{body}\n  0u64\n}}\npartial fun main(io: Io): U8 {{ if (f(5u64) == 0u64) {{ return 1u8 }}; 0u8 }}\n"
            else:
                decls = "\n".join([f"  var v{i} = x +% {i}u64" for i in range(N)])
                uses = "\n".join([f"  acc = acc ^ (v{i} *% 3u64)" for i in range(N)])
                code = f"partial fun f(x: U64): U64 {{\n{decls}\n  var acc = 0u64\n{uses}\n  acc\n}}\npartial fun main(io: Io): U8 {{ if (f(1u64) == 0u64) {{ return 1u8 }}; 0u8 }}\n"
            with open(src_p, "w") as f: f.write(code)
            rc, _, err, dt = run_cmd([CLEVERC, "build", "--backend=nat", src_p, "-o", out_p], env=env_verify, timeout=15)
            if rc != 0:
                print(f"  FAIL  {kind:12s} N={N:3d}: rc={rc} dt={dt:.2f}s err={err.strip()[:120]}")
                cliffs += 1
                times.append(99.0)
            else:
                times.append(dt)
        ratio = times[2] / max(times[0], 0.01)
        status = "CLIFF!" if (ratio > 10.0 and times[2] > 1.0) or times[2] > 5.0 else "OK"
        if status == "CLIFF!": cliffs += 1
        print(f"  {status:6s} {kind:12s}: N=20 {times[0]:.2f}s | N=40 {times[1]:.2f}s | N=80 {times[2]:.2f}s  (80/20={ratio:.2f}x)")
    return cliffs

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scalar", type=int, default=40)
    ap.add_argument("--vec", type=int, default=60)
    ap.add_argument("--x64-every", type=int, default=10)
    ap.add_argument("--seed", type=int, default=20261129)
    args = ap.parse_args()

    tmp = tempfile.mkdtemp(prefix="clever_fuzz_")
    wrap_ver = make_nat_wrapper(tmp, ["--verify"])
    wrap_o0 = make_nat_wrapper(tmp, ["-O0", "--verify"])

    env_base = os.environ.copy()
    env_base["CLEVERC_CORE"] = CLEVERC_CORE
    env_ver = env_base.copy(); env_ver["CLEVER_NAT"] = wrap_ver
    env_o0 = env_base.copy(); env_o0["CLEVER_NAT"] = wrap_o0

    rng = random.Random(args.seed)
    fails = 0
    total = 0
    x64_checked = 0

    print(f"=== Differential Fuzzer ({args.scalar} scalar + {args.vec} vec/SLP, --verify on every pass) ===")
    cases = [("scalar", i) for i in range(args.scalar)] + [("vec", i) for i in range(args.vec)]
    for idx, (fam, k) in enumerate(cases):
        total += 1
        src = gen_scalar_prog(rng, idx) if fam == "scalar" else gen_vec_slp_prog(rng, idx)
        sp = os.path.join(tmp, f"t_{fam}_{k}.clvr")
        with open(sp, "w") as f: f.write(src)
        b_o2 = os.path.join(tmp, f"t_{fam}_{k}_o2")
        b_o0 = os.path.join(tmp, f"t_{fam}_{k}_o0")
        b_cc = os.path.join(tmp, f"t_{fam}_{k}_cc")

        rc2, _, e2, _ = run_cmd([CLEVERC, "build", "--backend=nat", sp, "-o", b_o2], env=env_ver)
        rc0, _, e0, _ = run_cmd([CLEVERC, "build", "--backend=nat", sp, "-o", b_o0], env=env_o0)
        rcc, _, ec, _ = run_cmd([CLEVERC, "build", sp, "-o", b_cc], env=env_base)
        if rc2 != 0 or rc0 != 0 or rcc != 0:
            fails += 1
            print(f"  COMPILE FAIL [{fam} #{k}] ({sp}): o2={rc2} o0={rc0} cc={rcc}")
            if rc2 != 0: print("    o2 err:", e2.strip()[:300])
            if rc0 != 0: print("    o0 err:", e0.strip()[:300])
            if rcc != 0: print("    cc err:", ec.strip()[:300])
            continue

        r2, out2, _, _ = run_cmd([b_o2])
        r0, out0, _, _ = run_cmd([b_o0])
        rc, outc, _, _ = run_cmd([b_cc])
        if not (r2 == r0 == rc == 0 and out2 == out0 == outc):
            fails += 1
            print(f"  MISCOMPILE [{fam} #{k}] ({sp}): rc=({r2},{r0},{rc}) o2={out2.strip()!r} o0={out0.strip()!r} cc={outc.strip()!r}")
            continue

        if args.x64_every > 0 and (idx % args.x64_every == 0):
            b_x64 = os.path.join(tmp, f"t_{fam}_{k}_x64")
            rcx, _, ex, _ = run_cmd([CLEVERC, "build", "--backend=nat", "--target=x64", sp, "-o", b_x64], env=env_ver)
            if rcx != 0:
                fails += 1
                print(f"  X64 COMPILE FAIL [{fam} #{k}] ({sp}): rc={rcx} {ex.strip()[:200]}")
            else:
                rx, outx, exr, _ = run_cmd(["docker", "run", "--rm", "--platform", "linux/amd64", "-v", f"{tmp}:/w", "alpine", f"/w/t_{fam}_{k}_x64"], timeout=20)
                if rx != 0 or outx != out2:
                    fails += 1
                    print(f"  X64 MISCOMPILE [{fam} #{k}] ({sp}): rx={rx} x64={outx.strip()!r} a64={out2.strip()!r} err={exr.strip()[:120]}")
                else:
                    x64_checked += 1

    print(f"Differential Fuzz Summary: {total - fails}/{total} PASS ({fails} fails, {x64_checked} x86-64 ELF64 verified in Docker)")
    cliffs = run_complexity_fuzzer(tmp, env_ver)
    sys.exit(1 if (fails > 0 or cliffs > 0) else 0)

if __name__ == "__main__":
    main()
