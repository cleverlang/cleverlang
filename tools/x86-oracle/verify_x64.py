#!/usr/bin/env python3
"""Offline x86-64 encoding oracle for lib/isa (x64.clvr + x64_oracle_laws.clvr).

Every register combination of 15 instruction families (ADD, SUB, ADC, IMUL, ADCX, ADOX, MULX,
LEA with SIB + disp32, CRC32, PCLMULQDQ, AESENC, VPSHUFB, VFMADD231PS/PD, LOCK CMPXCHG,
LOCK XADD) is encoded by the CleverLang encoders (one `clever run --calls` batch) and checked
three ways, any one of which fails the run:

  1. llvm-mc assembles the same instruction (Intel syntax) to exactly the same bytes and length;
  2. llvm-mc disassembles our bytes back to exactly one instruction per case, which llvm-mc
     re-assembles to the same bytes (the decode is total and unambiguous);
  3. an independent symbolic decoder below (prefixes, REX, VEX2/VEX3, opcode map, ModRM, SIB,
     disp8/disp32, imm8; SDM vol. 2 ch. 2) recovers the intended operands and fields.

`--mutants` then plants single-bit flips in the encoder sources (prefix, REX, ModRM, SIB, VEX,
opcode, displacement and immediate fields) in a scratch copy of lib/isa and requires every
mutant to be caught. Needs $CLEVER_BIN (or .lake/build/bin/clever) and llvm-mc ($LLVM_MC, PATH
or Homebrew's llvm). No network, no C.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ISA = ROOT / "lib" / "isa"
ENTRY = Path("src") / "x64_oracle_laws.clvr"

R64 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
       "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
XMM = [f"xmm{i}" for i in range(16)]
YMM = [f"ymm{i}" for i in range(16)]


def tool(env, *cands):
    for c in [os.environ.get(env)] + list(cands):
        if c and (shutil.which(c) or Path(c).is_file()):
            return shutil.which(c) or c
    sys.exit(f"verify_x64: {env} not found")


# ---- the cases: (clever call, Intel-syntax asm, expected decode) ----------------------------

def mix(*xs):
    h = 0x9E3779B9
    for x in xs:
        h = ((h ^ x) * 0x01000193) & 0xFFFFFFFF
    return h


def leg(pfx, w, mp, op, reg, rm=None, mem=None, imm=None, lock=False):
    return dict(enc="legacy", lock=lock, pfx=pfx, w=w, map=mp, op=op, reg=reg, rm=rm, mem=mem,
                imm=imm, vvvv=None, l=None)


def vex(pp, w, l, op, reg, vvvv, rm):
    return dict(enc="vex", lock=False, pfx=pp, w=w, map="0F38", op=op, reg=reg, rm=rm, mem=None,
                imm=None, vvvv=vvvv, l=l)


def cases():
    out = []
    rr = range(16)
    for name, n, op in (("add", 0, 0x01), ("adc", 2, 0x11), ("sub", 5, 0x29)):
        fn = "xo" + name.capitalize()
        for d in rr:
            for s in rr:
                out.append((name, f"{fn} {d} {s}", f"{name} {R64[d]}, {R64[s]}", leg(None, 1, "", op, s, d)))
    for d in rr:
        for s in rr:
            out.append(("imul", f"xoImul {d} {s}", f"imul {R64[d]}, {R64[s]}", leg(None, 1, "0F", 0xAF, d, s)))
            out.append(("adcx", f"xoAdcx {d} {s}", f"adcx {R64[d]}, {R64[s]}", leg(0x66, 1, "0F38", 0xF6, d, s)))
            out.append(("adox", f"xoAdox {d} {s}", f"adox {R64[d]}, {R64[s]}", leg(0xF3, 1, "0F38", 0xF6, d, s)))
            out.append(("crc32", f"xoCrc32q {d} {s}", f"crc32 {R64[d]}, {R64[s]}", leg(0xF2, 1, "0F38", 0xF1, d, s)))
            out.append(("aesenc", f"xoAesenc {d} {s}", f"aesenc {XMM[d]}, {XMM[s]}", leg(0x66, 0, "0F38", 0xDC, d, s)))
            # the four qword selectors for every pair; every imm8 for pairs with and without REX
            imms = range(256) if (d, s) in ((1, 2), (9, 3), (4, 12), (15, 8)) else (0x00, 0x01, 0x10, 0x11)
            for imm in imms:
                out.append(("pclmulqdq", f"xoPclmul {d} {s} {imm}", f"pclmulqdq {XMM[d]}, {XMM[s]}, {imm}",
                            leg(0x66, 0, "0F3A", 0x44, d, s, imm=imm)))
            for kind, op in (("cmpxchg", 0xB1), ("xadd", 0xC1)):
                fn = "xoLockCmpxchg" if kind == "cmpxchg" else "xoLockXadd"
                out.append(("lock " + kind, f"{fn} {d} {s}", f"lock {kind} qword ptr [{R64[d]}], {R64[s]}",
                            leg(None, 1, "0F", op, s, mem=(d, None, 1, 0), lock=True)))
            for v in rr:
                out.append(("mulx", f"xoMulx {d} {v} {s}", f"mulx {R64[d]}, {R64[v]}, {R64[s]}",
                            vex(0xF2, 1, 0, 0xF6, d, v, s)))
                for l, regs in ((0, XMM), (1, YMM)):
                    out.append(("vpshufb", f"xoVpshufb {l} {d} {v} {s}", f"vpshufb {regs[d]}, {regs[v]}, {regs[s]}",
                                vex(0x66, 0, l, 0x00, d, v, s)))
                    for w, sfx in ((0, "ps"), (1, "pd")):
                        out.append(("vfmadd231", f"xoVfmadd231 {w} {l} {d} {v} {s}",
                                    f"vfmadd231{sfx} {regs[d]}, {regs[v]}, {regs[s]}", vex(0x66, w, l, 0xB8, d, v, s)))
    # LEA: every dst, base, index (rsp cannot be an index) and scale; a disp32 that does not
    # fit disp8 (so llvm-mc must pick mod 10), positive or negative by a hash of the operands
    for d in rr:
        for b in rr:
            for i in rr:
                if i == 4:
                    continue
                for sc in range(4):
                    h = mix(d, b, i, sc)
                    disp = (0x100 + (h & 0x3FFFFFFF)) * (-1 if h >> 31 else 1)
                    sgn = "-" if disp < 0 else "+"
                    out.append(("lea", f"xoLeaSib {d} {b} {i} {sc} {disp & 0xFFFFFFFF}",
                                f"lea {R64[d]}, [{R64[b]} + {1 << sc}*{R64[i]} {sgn} {abs(disp)}]",
                                leg(None, 1, "", 0x8D, d, mem=(b, i, 1 << sc, disp))))
    return out


# ---- running the encoders and llvm-mc -----------------------------------------------------------

def run_clever(clever, isa_dir, calls, scratch):
    path = Path(scratch) / f"calls_{os.getpid()}_{abs(hash(str(isa_dir)))}.txt"
    path.write_text("\n".join(calls) + "\n")
    r = subprocess.run([clever, "run", str(Path(isa_dir) / ENTRY), "--calls", str(path)],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr.strip() or r.stdout.strip()
    vals = [ln for ln in r.stdout.splitlines() if not ln.startswith(">>>")]
    if len(vals) != len(calls) or not all(v.isdigit() for v in vals):
        return None, f"clever run gave {len(vals)} results for {len(calls)} calls"
    res = []
    for v in vals:
        p = int(v)
        n = (p >> 64) & 15
        res.append((p & ((1 << 64) - 1)).to_bytes(8, "little")[:n] if p >> 68 == 0 and (p & ((1 << 64) - 1)) >> (8 * n) == 0
                   else None)  # bytes beyond the stated length make the case fail
    return res, None


ENC = re.compile(r"encoding: \[([^\]]*)\]")


def llvm_encodings(mc, asm_lines, extra=()):
    r = subprocess.run([mc, "-triple=x86_64", "-x86-asm-syntax=intel", "-output-asm-variant=1", "-show-encoding", *extra],
                       input="\n".join(asm_lines) + "\n", capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("llvm-mc failed:\n" + r.stderr[:2000])
    encs, texts = [], []
    for ln in r.stdout.splitlines():
        m = ENC.search(ln)
        if m:
            encs.append(bytes(int(x, 16) for x in m.group(1).split(",")))
            texts.append(ln.split("#")[0].strip())
    return encs, texts


def llvm_disassemble(mc, blobs):
    r = subprocess.run([mc, "-triple=x86_64", "--disassemble", "-output-asm-variant=1", "-show-encoding"],
                       input=" ".join(f"0x{b:02x}" for blob in blobs for b in blob) + "\n",
                       capture_output=True, text=True)
    if r.returncode != 0 or "invalid instruction" in r.stderr:
        return None, None
    encs, texts, pend = [], [], b""
    for ln in r.stdout.splitlines():
        m = ENC.search(ln)
        if m:
            b, t = bytes(int(x, 16) for x in m.group(1).split(",")), ln.split("#")[0].strip()
            if t == "lock":  # llvm-mc prints a LOCK prefix as its own line: join it to the next
                pend += b
                continue
            encs.append(pend + b)
            texts.append(t)
            pend = b""
    return encs, texts


# ---- the independent decoder (SDM vol. 2, 2.1-2.3) ---------------------------------------------

IMM8_OPS = {("0F3A", op) for op in range(256)}  # every 0F3A opcode takes an imm8


def s8(x):
    return x - 256 if x >= 128 else x


def decode(bs):
    """The fields of one x86-64 instruction; raises on anything outside the supported subset."""
    i, lock, pfx = 0, False, None
    while bs[i] in (0xF0, 0x66, 0xF2, 0xF3):
        if bs[i] == 0xF0:
            lock = True
        else:
            pfx = bs[i]
        i += 1
    rex = dict(w=0, r=0, x=0, b=0)
    vvvv = l = None
    if bs[i] in (0xC4, 0xC5):
        if lock or pfx is not None:
            raise ValueError("legacy prefix before VEX")
        enc = "vex"
        if bs[i] == 0xC4:
            b1, b2 = bs[i + 1], bs[i + 2]
            rex = dict(r=1 - (b1 >> 7), x=1 - ((b1 >> 6) & 1), b=1 - ((b1 >> 5) & 1), w=b2 >> 7)
            mp = {1: "0F", 2: "0F38", 3: "0F3A"}[b1 & 31]
            i += 3
        else:
            b2 = bs[i + 1]
            rex = dict(r=1 - (b2 >> 7), x=0, b=0, w=0)
            mp = "0F"
            i += 2
        vvvv, l = ((b2 >> 3) & 15) ^ 15, (b2 >> 2) & 1
        pfx = (None, 0x66, 0xF3, 0xF2)[b2 & 3]
        op = bs[i]
        i += 1
    else:
        enc = "legacy"
        if 0x40 <= bs[i] <= 0x4F:
            x = bs[i]
            rex = dict(w=(x >> 3) & 1, r=(x >> 2) & 1, x=(x >> 1) & 1, b=x & 1)
            i += 1
        mp = ""
        if bs[i] == 0x0F:
            i += 1
            mp = "0F"
            if bs[i] in (0x38, 0x3A):
                mp = "0F38" if bs[i] == 0x38 else "0F3A"
                i += 1
        op = bs[i]
        i += 1
    m = bs[i]
    i += 1
    mod, reg, rm = m >> 6, ((m >> 3) & 7) | rex["r"] << 3, m & 7
    out = dict(enc=enc, lock=lock, pfx=pfx, w=rex["w"], map=mp, op=op, reg=reg, rm=None, mem=None,
               imm=None, vvvv=vvvv, l=l)
    if mod == 3:
        out["rm"] = rm | rex["b"] << 3
        if rex["x"]:
            raise ValueError("REX.X without a SIB byte")
    else:
        index, scale, base = None, 1, rm | rex["b"] << 3
        if rm == 4:
            sib = bs[i]
            i += 1
            scale, ix, bb = 1 << (sib >> 6), ((sib >> 3) & 7) | rex["x"] << 3, sib & 7
            index = None if ix == 4 else ix
            base = bb | rex["b"] << 3
            if bb == 5 and mod == 0:
                raise ValueError("no-base SIB form")
        elif rm == 5 and mod == 0:
            raise ValueError("RIP-relative form")
        disp = 0
        if mod == 1:
            disp = s8(bs[i])
            i += 1
        elif mod == 2:
            disp = int.from_bytes(bs[i:i + 4], "little", signed=True)
            i += 4
        out["mem"] = (base, index, scale, disp)
    if (mp, op) in IMM8_OPS:
        out["imm"] = bs[i]
        i += 1
    if i != len(bs):
        raise ValueError(f"decoded {i} of {len(bs)} bytes")
    return out


# ---- the check ----------------------------------------------------------------------------------

def check(clever, mc, isa_dir, cs, want, scratch, full=True):
    """Failures of the encoders in isa_dir against llvm-mc's bytes `want`: (case, why) pairs."""
    got, err = run_clever(clever, isa_dir, [c[1] for c in cs], scratch)
    if got is None:
        return [("build", err)]
    bad = []
    for c, g, w in zip(cs, got, want):
        if g != w:
            bad.append((c, f"bytes {g.hex(' ') if g else g} != llvm-mc {w.hex(' ')}"))
        elif full:
            try:
                d = decode(g)
            except (ValueError, IndexError, KeyError) as e:
                bad.append((c, f"decoder: {e}"))
                continue
            if d != c[3]:
                bad.append((c, f"decoded {d} != expected {c[3]}"))
    if full and not bad:
        encs, _ = llvm_disassemble(mc, got)
        if encs != got:
            bad.append(("disassembly", "llvm-mc did not decode the stream back into the same instructions"))
    return bad


# single-bit flips planted in the encoders: (file, exact text, replacement, what it breaks)
MUTANTS = [
    ("x64.clvr", "0x40u32 | ((w & 1u32) << 3u32)", "0x41u32 | ((w & 1u32) << 3u32)", "REX fixed bits"),
    ("x64.clvr", "((w & 1u32) << 3u32) | ((r & 1u32) << 2u32)", "((w & 1u32) << 2u32) | ((r & 1u32) << 2u32)", "REX.W position"),
    ("x64.clvr", "((r & 1u32) << 2u32) | ((x & 1u32) << 1u32)", "((r & 1u32) << 3u32) | ((x & 1u32) << 1u32)", "REX.R position"),
    ("x64.clvr", "((x & 1u32) << 1u32) | (b & 1u32)\n", "((x & 1u32) << 0u32) | (b & 1u32)\n", "REX.X position"),
    ("x64.clvr", "((md & 3u32) << 6u32) | ((reg & 7u32) << 3u32) | (rm & 7u32)", "((md & 3u32) << 6u32) | ((reg & 7u32) << 3u32) | (rm & 6u32)", "ModRM.rm bit 0"),
    ("x64.clvr", "((md & 3u32) << 6u32) | ((reg & 7u32) << 3u32)", "((md & 1u32) << 6u32) | ((reg & 7u32) << 3u32)", "ModRM.mod bit 1"),
    ("x64.clvr", "((sc & 3u32) << 6u32) | ((idx & 7u32) << 3u32)", "((sc & 3u32) << 6u32) | ((idx & 3u32) << 3u32)", "SIB.index bit 2"),
    ("x64.clvr", "((sc & 3u32) << 6u32)", "((sc & 2u32) << 6u32)", "SIB.scale bit 0"),
    ("x64.clvr", "(((r & 1u32) ^ 1u32) << 7u32)", "(((r & 1u32) ^ 0u32) << 7u32)", "VEX.R inversion"),
    ("x64.clvr", "(((b & 1u32) ^ 1u32) << 5u32) | (mm & 31u32)", "(((b & 1u32) ^ 1u32) << 5u32) | (mm & 29u32)", "VEX.mmmmm bit 1 (0F38 -> 0F)"),
    ("x64.clvr", "(((b & 1u32) ^ 1u32) << 5u32)", "(((b & 1u32) ^ 1u32) << 4u32)", "VEX.B position"),
    ("x64.clvr", "(((vvvv & 15u32) ^ 15u32) << 3u32)", "(((vvvv & 15u32) ^ 7u32) << 3u32)", "VEX.vvvv bit 3 inversion"),
    ("x64.clvr", "((l & 1u32) << 2u32) | (pp & 3u32)", "((l & 1u32) << 3u32) | (pp & 3u32)", "VEX.L position"),
    ("x64.clvr", "((w & 1u32) << 7u32) | (((vvvv", "((w & 1u32) << 6u32) | (((vvvv", "VEX.W position"),
    ("x64.clvr", "0xC4u64 | (xVex3b1(reg >> 3u32", "0xC5u64 | (xVex3b1(reg >> 3u32", "VEX escape C4 -> C5"),
    ("x64.clvr", "(xVex3b2(1u32, rdLo, 0u32, 3u32)", "(xVex3b2(1u32, rdLo, 0u32, 2u32)", "MULX pp (F2 -> F3)"),
    ("x64.clvr", "(0xF6u64 << 24u64)", "(0xF7u64 << 24u64)", "MULX opcode"),
    ("x64.clvr", "0x66u64 |\n  (xRex(1u32, rd", "0x67u64 |\n  (xRex(1u32, rd", "ADCX prefix 66"),
    ("x64.clvr", "0xF3u64 |\n  (xRex(1u32, rd", "0xF2u64 |\n  (xRex(1u32, rd", "ADOX prefix F3"),
    ("x64.clvr", "(0x38u64 << 24u64) | (0xF6u64 << 32u64) |\n  (xModrm(3u32, rd, rm).toU64() << 40u64)\nlaw xAdcx",
     "(0x38u64 << 24u64) | (0xF2u64 << 32u64) |\n  (xModrm(3u32, rd, rm).toU64() << 40u64)\nlaw xAdcx", "ADCX opcode F6"),
    ("x64.clvr", "(0x0Fu32 << 8u32) | ((op & 255u32) << 16u32)", "(0x0Eu32 << 8u32) | ((op & 255u32) << 16u32)", "0F escape (IMUL)"),
    ("x64.clvr", "((mp & 255u32).toU64() << 24u64)", "((mp & 253u32).toU64() << 24u64)", "0F3A -> 0F38 map byte"),
    ("x64_oracle_laws.clvr", "((n & 7u32) << 3u32) | 1u32", "((n & 7u32) << 3u32) | 3u32", "ALU direction bit"),
    ("x64_oracle_laws.clvr", "xoPack(x0fRR(1u32, 0xAFu32, dst, src)", "xoPack(x0fRR(1u32, 0xAFu32, src, dst)", "IMUL operand order"),
    ("x64_oracle_laws.clvr", "(0x8Du64 << 8u64)", "(0x8Cu64 << 8u64)", "LEA opcode"),
    ("x64_oracle_laws.clvr", "(xModrm(2u32, dst, 4u32)", "(xModrm(3u32, dst, 4u32)", "LEA mod 10 -> 11"),
    ("x64_oracle_laws.clvr", "(disp.toU64() << 32u64)", "(disp.toU64() << 33u64)", "LEA disp32 position"),
    ("x64_oracle_laws.clvr", "fun xoNeedRex(reg: U32, rm: U32): U32 = ((reg >> 3u32) | (rm >> 3u32)) & 1u32",
     "fun xoNeedRex(reg: U32, rm: U32): U32 = (reg >> 3u32) & 1u32", "optional REX for rm >= 8"),
    ("x64_oracle_laws.clvr", "xoPack(xSse3RR(pfx, 0u32, mp, op, reg, rm), 6u32)", "xoPack(xSse3RR(pfx, 1u32, mp, op, reg, rm), 6u32)", "SSE REX.W"),
    ("x64_oracle_laws.clvr", "xoImm8(xoSseOpt(0x66u32, 0x3Au32, 0x44u32", "xoImm8(xoSseOpt(0x66u32, 0x3Au32, 0x45u32", "PCLMULQDQ opcode"),
    ("x64_oracle_laws.clvr", "((imm & 255u32).toU64() << ((xoLen(p) & 7u32)", "((imm & 127u32).toU64() << ((xoLen(p) & 7u32)", "imm8 bit 7"),
    ("x64_oracle_laws.clvr", "xoSseOpt(0x66u32, 0x38u32, 0xDCu32", "xoSseOpt(0x66u32, 0x38u32, 0xDDu32", "AESENC -> AESENCLAST"),
    ("x64_oracle_laws.clvr", "xSse3RR(0xF2u32, 1u32, 0x38u32, 0xF1u32", "xSse3RR(0xF2u32, 1u32, 0x38u32, 0xF0u32", "CRC32 r/m64 -> r/m8"),
    ("x64_oracle_laws.clvr", "xSse3RR(0xF2u32, 1u32, 0x38u32", "xSse3RR(0xF3u32, 1u32, 0x38u32", "CRC32 prefix F2 -> F3"),
    ("x64_oracle_laws.clvr", "xVexRRR(2u32, 0u32, 1u32, l, 0x00u32", "xVexRRR(2u32, 0u32, 1u32, l, 0x01u32", "VPSHUFB opcode"),
    ("x64_oracle_laws.clvr", "xVexRRR(2u32, w, 1u32, l, 0xB8u32", "xVexRRR(3u32, w, 1u32, l, 0xB8u32", "VFMADD map 0F38 -> 0F3A"),
    ("x64_oracle_laws.clvr", "xModrm(0u32, reg, 4u32) | (xSib(0u32, 4u32, 4u32) << 8u32)", "xModrm(0u32, reg, 4u32) | (xSib(0u32, 4u32, 5u32) << 8u32)", "SIB base for [rsp]"),
    ("x64_oracle_laws.clvr", "else if (b == 5u32) { xModrm(1u32, reg, 5u32) }", "else if (b == 5u32) { xModrm(0u32, reg, 5u32) }", "[rbp] needs mod 01"),
    ("x64_oracle_laws.clvr", "fun xoMemLen(base: U32): U32 = if ((base & 7u32) == 4u32 || (base & 7u32) == 5u32) { 2u32 }",
     "fun xoMemLen(base: U32): U32 = if ((base & 7u32) == 4u32 || (base & 7u32) == 5u32) { 3u32 }", "length of [rsp]/[rbp]"),
    ("x64_oracle_laws.clvr", "0xF0u64 | (xRex(1u32, reg >> 3u32", "0xF1u64 | (xRex(1u32, reg >> 3u32", "LOCK prefix"),
    ("x64_oracle_laws.clvr", "fun xoLockXadd(base: U32, reg: U32): U128 = xoLockRM(0xC1u32", "fun xoLockXadd(base: U32, reg: U32): U128 = xoLockRM(0xC0u32", "XADD r/m64 -> r/m8"),
]

def run_mutants(clever, mc, cs, want, scratch, jobs):
    def one(m):
        fname, old, new, what = m
        with tempfile.TemporaryDirectory(dir=scratch) as d:
            dst = Path(d) / "isa"
            shutil.copytree(ISA, dst)
            f = dst / "src" / fname
            text = f.read_text()
            if text.count(old) != 1:
                return what, f"planted text occurs {text.count(old)} times"
            f.write_text(text.replace(old, new))
            bad = check(clever, mc, dst, cs, want, d, full=False)
            if bad and bad[0][0] == "build":
                return what, "mutant does not compile: " + bad[0][1][:200]
            return what, (None if bad else "survived: no case differs"), len(bad)
    with ThreadPoolExecutor(jobs) as ex:
        return list(ex.map(one, MUTANTS))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mutants", action="store_true", help="also plant and require killing the bit-flip mutants")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    o = ap.parse_args()
    clever = tool("CLEVER_BIN", str(ROOT / ".lake/build/bin/clever"))
    mc = tool("LLVM_MC", "llvm-mc", "/opt/homebrew/opt/llvm/bin/llvm-mc", "/usr/local/opt/llvm/bin/llvm-mc")
    cs = cases()
    want, _ = llvm_encodings(mc, [c[2] for c in cs])
    if len(want) != len(cs):
        sys.exit(f"llvm-mc encoded {len(want)} of {len(cs)} instructions")
    with tempfile.TemporaryDirectory() as scratch:
        bad = check(clever, mc, ISA, cs, want, scratch)
        fams = {}
        for c in cs:
            fams[c[0]] = fams.get(c[0], 0) + 1
        print("x86-64 oracle: " + ", ".join(f"{k} {v}" for k, v in fams.items()))
        for c, why in bad[:20]:
            print(f"  FAIL {c if isinstance(c, str) else c[2]}: {why}")
        if bad:
            sys.exit(f"FAIL: {len(bad)} of {len(cs)} cases")
        print(f"ok: {len(cs)} encodings = llvm-mc bytes, llvm-mc round-trip decode, symbolic decode")
        if o.mutants:
            res = run_mutants(clever, mc, cs, want, scratch, o.jobs)
            survived = [(w, r) for w, r, *_ in res if r is not None]
            for (w, r, *n) in res:
                print(f"  {'killed  ' if r is None else 'NOT KILLED'} {w}" + (f" ({n[0]} cases differ)" if r is None else f": {r}"))
            if survived:
                sys.exit(f"FAIL: {len(survived)} of {len(res)} mutants not killed")
            print(f"ok: {len(res)} of {len(res)} planted bit-flip mutants killed")


if __name__ == "__main__":
    main()
