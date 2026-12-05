#!/usr/bin/env python3
"""`tbl16` with secret operands, on every lowering (SPEC-v1 §7.1). Run by tests/sec/run.sh.

tests/cases/sec_tbl16.clvr is compiled by `clever c`, `clever wasm`, `clever wasm --direct`
(with and without SIMD) and `clever js`. Its C is built for every arm of `clv_tbl16`: AArch64
TBL, x86-64 with SSSE3 (PSHUFB), x86-64 without it, wasm32 without SIMD, and the portable arm
forced with -DCLEVER_NO_HW. Then

  values     every C arm this machine can run (x86-64 under Rosetta 2 on an arm64 Mac) is
             compared with the rule on random tables: each byte value as the index of each
             lane, 64 tables. The wasm and JS targets run the same program in
             tools/difftest.py; `wasm --direct` here, with and without SIMD.
  code       in each function below, at -O1, -O2, -O3 and -Os: no conditional branch, no
             conditional move or select, no call, and no memory access whose address comes
             from loaded data. An address may be a pointer parameter, the stack or a constant,
             plus a constant: the functions are straight-line code over fixed-size arrays, so
             anything else is an index. The wasm is run on a stack of tags, the assembly is
             scanned in order (a register written by anything but a pointer move or reload, a
             pointer plus a constant or an address of a constant is data).
  control    the same scans must find the table read, branch or select of `lookup16` in the
             portable C, in `wasm --direct` without SIMD and in the JS.

This describes the code the compilers made here; it is not a proof about them.
"""
import os
import platform
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "out", "sec")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
CC = os.environ.get("CC", "clang")
LEVELS = ["-O1", "-O2", "-O3", "-Os"]
SRC = os.path.join(ROOT, "tests", "cases", "sec_tbl16.clvr")
# function: number of pointer parameters (they come first)
FUNCS = {"tblBoth": 3, "sbox4": 2, "secretTable": 3, "oneLane": 1, "declassified": 1}
DARWIN = platform.system() == "Darwin"
ARM = platform.machine() in ("arm64", "aarch64")


def sh(cmd, env=None, check=True):
    p = subprocess.run(cmd, capture_output=True, text=True,
                       env={**os.environ, **env} if env else None)
    if check and p.returncode != 0:
        sys.exit(f"FAILED: {' '.join(cmd)}\n{p.stdout}{p.stderr}")
    return p


# ---- assembly ----------------------------------------------------------------------------

def body_of(asm, name):
    """The code of `name`: `clv_s_NAME` when `name` is the wrapper of a secret entry, which
    calls the body and then erases the stack (SPEC-v1 §9.7, tests/sec/check_ct.py)."""
    body = body_of1(asm, "clv_s_" + name)
    return body if body else body_of1(asm, name)


def body_of1(asm, name):
    lines, on = [], False
    for line in asm.splitlines():
        if re.match(rf"_?{re.escape(name)}:", line):
            on = True
            continue
        if not on:
            continue
        s = line.split("//")[0].split("##")[0].split(" ;")[0].strip()
        if s.startswith(".cfi_endproc") or s.startswith(".size"):
            break
        if s and not s.startswith((".", ";", "#")) and not s.endswith(":"):
            lines.append(s)
    return lines


def arm_scan(lines, nptr):
    """Reasons the arm64 code is not straight-line with public addresses."""
    ptr = {f"x{k}" for k in range(nptr)} | {"sp", "x29"}
    slots = set()  # stack slots that hold a spilled pointer
    bad = []
    for l in lines:
        mn, _, rest = l.partition("\t")
        ops = [o.strip() for o in re.split(r",(?![^\[]*\])(?![^{]*\})", rest)]
        if mn.startswith(("b.", "cb", "tbz", "tbnz", "csel", "csin", "cneg", "cset", "cinc", "cinv", "fcsel")) or \
                mn in ("bl", "blr", "br", "b"):
            bad.append(l)
        m = re.search(r"\[([^\]]*)\]", rest)
        mem = m is not None and mn.startswith(("ld", "st", "prf"))
        if mem:
            parts = [p.strip() for p in m.group(1).split(",")]
            index = [p for p in parts[1:] if not (p.startswith("#") or "@" in p or p.startswith(":"))]
            if parts[0] not in ptr or index:
                bad.append(l)
        dsts = [] if mn.startswith("st") else ops[: 2 if mn == "ldp" else 1]
        if mem and mn in ("str", "stur") and parts[0] in ("sp", "x29"):
            (slots.add if ops[0] in ptr else slots.discard)(m.group(1))
        if mem:
            is_ptr = mn in ("ldr", "ldur") and parts[0] in ("sp", "x29") and m.group(1) in slots
        elif mn in ("adrp", "adr"):
            is_ptr = True
        elif mn == "mov":
            is_ptr = ops[1] in ptr
        elif mn in ("add", "sub"):
            is_ptr = ops[1] in ptr and (ops[2].startswith("#") or "@" in ops[2] or ops[2].startswith(":"))
        else:
            is_ptr = False
        for d in dsts:
            x = "x" + d[1:] if re.fullmatch(r"w\d+", d) else d
            if re.fullmatch(r"x\d+", x) or x == "sp":
                if is_ptr:
                    ptr.add(x)
                elif x != "sp":
                    ptr.discard(x)
    return bad


R8 = {"al": "rax", "bl": "rbx", "cl": "rcx", "dl": "rdx", "sil": "rsi", "dil": "rdi"}


def x86_reg(r):
    r = r.lstrip("%")
    if r in R8:
        return R8[r]
    if re.fullmatch(r"e?[abcd][xh]", r):
        return "r" + r[-2] + "x"
    if re.fullmatch(r"[abcd]l", r):
        return "r" + r[0] + "x"
    if re.fullmatch(r"e?(si|di|bp|sp)", r):
        return "r" + r[-2:]
    m = re.fullmatch(r"(r\d+)[dwb]?", r)
    return m.group(1) if m else r


def x86_scan(lines, nptr):
    """The same for x86-64 in AT&T syntax."""
    ptr = set(["rdi", "rsi", "rdx", "rcx", "r8", "r9"][:nptr]) | {"rsp", "rip"}
    slots = set()  # stack slots that hold a spilled pointer
    bad = []
    for l in lines:
        mn, _, rest = l.partition("\t")
        ops = [o.strip() for o in re.split(r",(?![^(]*\))", rest)] if rest else []
        if re.match(r"(j|call|cmov|set|loop)", mn):
            bad.append(l)
        for o in ops:
            m = re.search(r"\(([^)]*)\)", o)
            if m and not mn.startswith(("lea", "nop")):
                parts = [x86_reg(p.strip()) for p in m.group(1).split(",")]
                if len(parts) > 1 or parts[0] not in ptr:
                    bad.append(l)
        if len(ops) == 2 and re.search(r"\(%r[sb]p\)", ops[1]) and mn.startswith("mov"):
            (slots.add if mn == "movq" and x86_reg(ops[0]) in ptr else slots.discard)(ops[1])
        if not ops or not ops[-1].startswith("%") or mn.startswith(("cmp", "test", "push")):
            continue
        d = x86_reg(ops[-1])
        if d == "rsp":
            continue
        src = ops[0]
        m = re.search(r"\(([^)]*)\)", src)
        if mn == "movq" and re.search(r"\(%r[sb]p\)", src):
            is_ptr = src in slots
        elif mn == "movq" and src.startswith("%"):
            is_ptr = x86_reg(src) in ptr
        elif mn.startswith("lea") and m:
            parts = [x86_reg(p.strip()) for p in m.group(1).split(",")]
            is_ptr = len(parts) == 1 and parts[0] in ptr
        else:
            is_ptr = False
        (ptr.add if is_ptr else ptr.discard)(d)
    return bad


# ---- wasm --------------------------------------------------------------------------------

UNARY = re.compile(r"(\.eqz|\.clz|\.ctz|\.popcnt|\.wrap_i64|\.extend\w*|\.splat|\.extract_lane\w*|\.not|\.neg|"
                   r"\.abs|_true|\.bitmask|\.extend_\w+|\.extadd\w+)$")


def wasm_functions(wasm):
    """name -> instruction lines of the code section (`wasm-objdump -d`)."""
    fns, cur = {}, None
    for line in sh(["wasm-objdump", "-d", wasm]).stdout.splitlines():
        m = re.match(r"^[0-9a-f]+ func\[(\d+)\](?: <(.*)>)?:", line)
        if m:
            cur = fns.setdefault(m.group(2) or f"func[{m.group(1)}]", [])
        elif cur is not None and "|" in line and line.split("|", 1)[1].strip():
            cur.append(line.split("|", 1)[1].strip())
    return fns


def wasm_scan(lines, nptr):
    """Reasons a wasm function is not straight-line with public addresses: the stack holds
    `p` (a pointer parameter or the stack pointer, plus constants), `c` (a constant), `d`."""
    loc, st, bad = {}, [], []

    def get(k):
        return loc.get(k, "p" if k < nptr else "d")

    def pop(n, l):
        if len(st) < n:
            bad.append(f"stack: {l}")
            return ["d"] * n
        r = st[len(st) - n:]
        del st[len(st) - n:]
        return r

    for prev, l in zip([""] + lines, lines):
        mn = l.split()[0]
        if mn == "unreachable" and prev == "return":
            continue
        if re.match(r"local\[", mn) or mn in ("end", "nop", "return", "i32.const", "i64.const", "v128.const"):
            if mn.endswith(".const"):
                st.append("c")
        elif mn == "local.get":
            st.append(get(int(l.split()[1].split("<")[0])))
        elif mn in ("local.set", "local.tee"):
            k = int(l.split()[1].split("<")[0])
            loc[k] = pop(1, l)[0]
            if mn == "local.tee":
                st.append(loc[k])
        elif mn == "global.get":
            st.append("p")
        elif mn in ("global.set", "drop"):
            pop(1, l)
        elif mn in ("if", "br_if", "br_table", "br", "block", "loop", "select", "call", "call_indirect", "else"):
            bad.append(l)
            pop({"if": 1, "br_if": 1, "br_table": 1, "select": 3}.get(mn, 0), l)
        elif ".load" in mn:
            a = pop(2 if mn.endswith("_lane") else 1, l)[0]
            if a not in "pc":
                bad.append(l)
            st.append("d")
        elif ".store" in mn:
            if pop(2, l)[0] not in "pc":
                bad.append(l)
        elif mn == "v128.bitselect":
            pop(3, l)
            st.append("d")
        elif UNARY.search(mn):
            pop(1, l)
            st.append("d")
        else:
            a, b = pop(2, l)
            if mn in ("i32.add", "i32.sub") and {a, b} <= {"p", "c"}:
                st.append("p" if "p" in (a, b) else "c")
            else:
                st.append("d")
    return bad


def js_scan(text, name):
    """Lines of a JS function that are not straight-line integer arithmetic, a byte read or
    write at a pointer parameter plus a constant, or the return of a local."""
    m = re.search(rf"function f\d+_{re.escape(name)}\(([^)]*)\) \{{\n(.*?)\n  \}}\n", text, re.S)
    if not m:
        return [f"{name}: not found"]
    nptr = FUNCS.get(name, 3)
    ptr = [p.strip() for p in m.group(1).split(",")][:nptr]
    addr = r"\((?:%s) >>> 0\)(?: \+ \d+)?" % "|".join(map(re.escape, ptr))
    expr = r"[\w()~ |&^+-]+(?:(?:<<|>>>|>>) \d+[\w()~ |&^+-]*)*"
    fine = re.compile(rf"(let [\w =,]+;|\w+ = dv\.getUint8\({addr}\);|dv\.setUint8\({addr}, \w+\);|"
                      rf"\w+ = {expr};|return;|return {expr};)")
    return [l.strip() for l in m.group(2).splitlines() if not fine.fullmatch(l.strip())]


# ---- checks ------------------------------------------------------------------------------

HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
extern void tblBoth(const uint8_t *, const uint8_t *, uint8_t *);
extern void sbox4(const uint8_t *, uint8_t *);
extern uint8_t oneLane(const uint8_t *, uint8_t);
int main(void) {
  static const uint8_t S[16] = {12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2};
  uint64_t s = 0x5eed;
  for (int n = 0; n < 64; n++) {
    uint8_t t[16], i[16], o[16];
    for (int k = 0; k < 16; k++) { s = s * 6364136223846793005ull + 1442695040888963407ull; t[k] = (uint8_t)(s >> 56); }
    for (int v = 0; v < 256; v++) {
      for (int k = 0; k < 16; k++) i[k] = (uint8_t)(v + (n & 1 ? 37 * k : 0));
      tblBoth(t, i, o);
      for (int k = 0; k < 16; k++) {
        uint8_t w = i[k] < 16 ? t[i[k]] : 0;
        if (o[k] != w) { printf("table %d lane %d index %d: %d, want %d\n", n, k, i[k], o[k], w); return 1; }
      }
      if (oneLane(t, (uint8_t)v) != (v < 16 ? t[v] : 0)) { printf("oneLane %d\n", v); return 1; }
      sbox4(i, o);
      for (int k = 0; k < 16; k++)
        if (o[k] != (S[i[k] & 15] | S[i[k] >> 4] << 4)) { printf("sbox4 %d\n", i[k]); return 1; }
    }
  }
  return 0;
}
"""

CONTROL = """
export fun tblBoth(t: &Array<U8, 16>, i: &Array<U8, 16>, out: &mut Array<U8, 16>) {
  lookup16(Vec<U8, 16>.loadLe(t, 0), Vec<U8, 16>.loadLe(i, 0)).storeLe(out, 0)
}
"""

bad = 0


def report(ok, what, notes=()):
    global bad
    print(f"{'ok  ' if ok else 'FAIL'} {what}")
    for n in list(notes)[:8]:
        print("     " + n)
    bad += not ok


def arms():
    """(name, clang flags, scanner, runs here) of every native arm of `clv_tbl16`."""
    a = []
    if DARWIN or ARM:
        arch = ["-arch", "arm64"] if DARWIN else []
        a += [("arm64 TBL", arch, arm_scan, ARM), ("arm64 portable", arch + ["-DCLEVER_NO_HW"], arm_scan, ARM)]
    if DARWIN or not ARM:
        arch = ["-arch", "x86_64"] if DARWIN else []
        run = not ARM or sh(["arch", "-x86_64", "/usr/bin/true"], check=False).returncode == 0
        a += [("x86-64 PSHUFB", arch + ["-march=x86-64", "-mssse3"], x86_scan, run),
              ("x86-64 no SSSE3", arch + ["-march=x86-64"], x86_scan, run),
              ("x86-64 AVX2 portable", arch + ["-march=haswell", "-DCLEVER_NO_HW"], x86_scan, False)]
    return a


def native(cfile):
    harness = os.path.join(OUT, "tbl16_harness.c")
    open(harness, "w").write(HARNESS)
    for name, flags, scan, runs in arms():
        notes = []
        for lv in LEVELS:
            asm = sh([CC, "-std=c11", lv, *flags, "-S", cfile, "-o", "-"]).stdout
            for fn, nptr in FUNCS.items():
                body = body_of(asm, fn)
                if not body:
                    notes.append(f"{lv} {fn}: not found")
                notes += [f"{lv} {fn}: {l}" for l in scan(body, nptr)]
                if "PSHUFB" in name and not any("pshufb" in l for l in body):
                    notes.append(f"{lv} {fn}: no pshufb")
                if "TBL" in name and not any(l.startswith("tbl") for l in body):
                    notes.append(f"{lv} {fn}: no tbl")
        report(not notes, f"code   {name}: {len(FUNCS)} functions at {' '.join(LEVELS)}", notes)
        if not runs:
            print(f"     values of {name} not run on this machine")
            continue
        notes = []
        for lv in ["-O0"] + LEVELS:
            exe = os.path.join(OUT, "tbl16_harness")
            sh([CC, "-std=c11", lv, *flags, harness, cfile, "-o", exe])
            p = sh([exe], check=False)
            if p.returncode != 0:
                notes.append(f"{lv}: {p.stdout.strip() or p.returncode}")
        report(not notes, f"values {name}: 64 tables x 256 indices x 16 lanes, -O0 and {' '.join(LEVELS)}", notes)


def wasm_module(wasm, what, need=None, names=FUNCS):
    fns = wasm_functions(wasm)
    notes = []
    for fn, nptr in names.items():
        # the function itself and the body an export may only call; with a secret entry's
        # body (`clv_s_..`, SPEC-v1 §9.7) the body alone (the wrapper calls it and the erasure)
        bodies = [(n, b) for n, b in fns.items() if n == fn or re.fullmatch(r"clv_f\d+_" + fn, n)]
        secret = [(n, b) for n, b in fns.items() if re.fullmatch(r"clv_s_(clv_f\d+_)?" + fn, n)]
        if secret:
            bodies = secret
        if not bodies:
            notes.append(f"{fn}: not found among {sorted(fns)[:12]}")
        for n, b in bodies:
            if len(bodies) > 1 and n == fn and any(l.startswith("call") for l in b):
                continue
            notes += [f"{n}: {l}" for l in wasm_scan(b, nptr)]
            has = any("i8x16.swizzle" in l for l in b)
            if need is not None and has != need:
                notes.append(f"{n}: {'no' if need else 'an'} i8x16.swizzle")
    report(not notes, f"code   {what}", notes)


def wasm_c_scalar(stem):
    """The wasm C of the LLVM route compiled without -msimd128: the portable arm. An object
    file is enough (its functions keep their names), so no wasm linker is needed."""
    what = "wasm (LLVM) without SIMD"
    sh([CLEVER, "wasm-c", SRC, "-o", stem + ".wasm.c"])
    for lv in LEVELS:
        p = sh([CC, "-std=c11", lv, "--target=wasm32", "-ffreestanding", "-c", stem + ".wasm.c",
                "-o", stem + ".o"], check=False)
        if p.returncode != 0:
            print(f"     {what} not checked: {CC} has no wasm32 target")
            return
        wasm_module(stem + ".o", f"{what} {lv}", need=False)


def main():
    os.makedirs(OUT, exist_ok=True)
    stem = os.path.join(OUT, "sec_tbl16")
    # the lowering of tbl16 alone: without the run-time erasure, whose marks (a thread-local
    # load, an indirect call on Darwin x86-64, a select) are public code these scans would flag;
    # tests/sec/check_ct.py and `clever secrets --verify-bin` check the default build
    sh([CLEVER, "c", SRC, "--no-zeroize-secrets", "-o", stem + ".c"])
    native(stem + ".c")

    sh([CLEVER, "wasm", SRC, "-o", stem + ".wasm"])
    wasm_module(stem + ".wasm", "wasm (LLVM, SIMD)", need=True)
    wasm_c_scalar(stem)
    sh([CLEVER, "wasm", "--direct", SRC, "-o", stem + ".direct.wasm"])
    wasm_module(stem + ".direct.wasm", "wasm --direct (SIMD)", need=True)
    sh([CLEVER, "wasm", "--direct", SRC, "-o", stem + ".scalar.wasm"], {"CLEVER_WASM_DIRECT_SIMD": "0"})
    wasm_module(stem + ".scalar.wasm", "wasm --direct without SIMD", need=False)
    for env in ({}, {"CLEVER_WASM_DIRECT_SIMD": "0"}):
        p = sh([sys.executable, os.path.join(ROOT, "tools", "difftest.py"), "--targets", "wasm-direct",
                "--no-cache", "--jobs", "4", "vec_tbl16", "sec_tbl16"], env, check=False)
        report(p.returncode == 0, "values wasm --direct" + (" without SIMD" if env else ""),
               [] if p.returncode == 0 else (p.stdout + p.stderr).splitlines()[-8:])

    sh([CLEVER, "js", SRC, "-o", stem + ".mjs"])
    js = open(stem + ".mjs").read()
    notes = [f"{fn}: {l}" for fn in FUNCS for l in js_scan(js, fn)]
    report(not notes, "code   JS", notes)

    # the scans see what they are for
    ctl = os.path.join(OUT, "tbl16_control")
    open(ctl + ".clvr", "w").write(CONTROL)
    sh([CLEVER, "c", ctl + ".clvr", "--no-zeroize-secrets", "-o", ctl + ".c"])
    for name, flags, scan, _ in arms():
        if "-DCLEVER_NO_HW" in flags:
            # -O1: at -O2 clang 21 makes the loop over the lanes a TBL on arm64
            asm = sh([CC, "-std=c11", "-O1", *flags, "-S", ctl + ".c", "-o", "-"]).stdout
            hits = scan(body_of(asm, "tblBoth"), 3)
            report(bool(hits), f"control {name}: lookup16 is found to read its table or branch ({len(hits)} places)")
    sh([CLEVER, "wasm", "--direct", ctl + ".clvr", "-o", ctl + ".wasm"], {"CLEVER_WASM_DIRECT_SIMD": "0"})
    hits = [l for n, b in wasm_functions(ctl + ".wasm").items() if n == "tblBoth" for l in wasm_scan(b, 3)]
    report(bool(hits), f"control wasm --direct without SIMD ({len(hits)} places)")
    sh([CLEVER, "js", ctl + ".clvr", "-o", ctl + ".mjs"])
    hits = js_scan(open(ctl + ".mjs").read(), "tblBoth")
    report(any("?" in l for l in hits), f"control JS ({len(hits)} places)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
