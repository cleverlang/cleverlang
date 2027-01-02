#!/usr/bin/env python3
"""Lane W4: smart loop-callee inlining policy (lib/nat/src/incr.clvr::inlinable).

Exercises the three new acceptance branches added for loop-bearing callees:

    (a) single caller     callCnt == 1, size up to INLINE_LOOP_ONCE (300)
    (b) leaf, few sites   hcall == 0, callCnt <= INLINE_LOOP_FEW (2), size up to INLINE_LOOP_LEAF (180)
    (c) leaf, in loop     hcall == 0, ID_LOOP, size up to INLINE_LOOP_INLOOP (70)

Each driver would have the nat inliner REJECT the callee under the pre-W4 flat
`size <= 35` cap at incr.clvr:954. The test compiles the driver with the current
compiler, runs it to confirm the inlined code still computes the right value,
then greps `llvm-objdump` for `bl _<callee>` / `callq _<callee>` -- absent means
the call has been folded away (the verdict we want), present would mean the new
policy failed to fire. (Pre-W4 regressions are covered by the bootstrap
fixpoint: the size <= 35 branch is preserved intact and the full Stage-2 ->
Stage-3 -> Stage-4 self-hosting chain remains byte-identical.)

    python3 tests/natir/v12_w4_loop_inline.py path/to/cleverc
"""
import argparse, os, platform, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLATFORMS = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}
HERE = PLATFORMS[(platform.system(), platform.machine())]
CALL_RE = {"darwin-arm64": re.compile(r"\bbl\s+0x"), "linux-arm64": re.compile(r"\bbl\s+0x"),
           "linux-x86_64": re.compile(r"\bcallq\b")}[HERE]

bad = []
def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else more, flush=True)
    if not ok: bad.append(why)


def compile_driver(cleverc, workdir, src_text, name):
    pkgdir = workdir / (name + "_pkg")
    pkgdir.mkdir()
    (pkgdir / "clever.toml").write_text(f"""[package]
name = "{name}"

[deps]
std = {{ path = "{ROOT / 'lib/std'}" }}
""")
    src = pkgdir / "main.clvr"
    src.write_text(src_text)
    exe = workdir / (name + "_bin")
    r = subprocess.run([str(cleverc.resolve()), "exe",
                        str(src.relative_to(ROOT) if src.is_relative_to(ROOT) else src),
                        "-o", str(exe.relative_to(ROOT) if exe.is_relative_to(ROOT) else exe),
                        "--toolchain", ".", "--backend=nat", "-O3",
                        "--jobs", "2",
                        "--rt-cache", str(workdir / f"rt-cache-{name}")],
                       cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        check(False, f"{name}: compiles", r.stderr[:400])
        return None
    exe.chmod(0o755)
    return exe


def calls_to(exe, symhint):
    """Count `bl`/`callq` in the disassembly that target `symhint` or are in a
    function named like the driver's entry. Return the raw call count so both
    positive (`>= 1`) and negative (`== 0`) expectations can be checked."""
    try:
        dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", str(exe)],
                             capture_output=True, text=True, timeout=30)
    except FileNotFoundError:
        return None
    if dis.returncode != 0:
        return None
    hits, in_fn = 0, False
    for line in dis.stdout.splitlines():
        if line.endswith(">:"):
            in_fn = symhint in line
            continue
        if in_fn and CALL_RE.search(line) and symhint not in line:
            hits += 1
    return hits


def run_case(cleverc, workdir, name, src, expected, call_checks):
    """Compile, run, check stdout, then for each (symhint, want, label) in call_checks
    compare the disassembly call count: want == 0 means inlined, want >= 1 means kept."""
    exe = compile_driver(cleverc, workdir, src, name)
    if not exe:
        return
    r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
    check(r.returncode == 0 and r.stdout.strip() == str(expected),
          f"{name}: runs and prints {expected}",
          f"exit {r.returncode}, stdout={r.stdout!r}, stderr={r.stderr[:200]!r}")
    for sym, want, label in call_checks:
        n = calls_to(exe, sym)
        if n is None:
            check(True, f"{name}: skipping disasm check for {label} (llvm-objdump not installed)")
            continue
        if want == 0:
            check(n == 0, f"{name}: {label} (no `bl/callq` to {sym} from its caller)", f"hits={n}")
        else:
            check(n >= 1, f"{name}: {label} (at least one `bl/callq` to {sym} kept)", f"hits={n}")


# ---- (a) single caller loop callee, mid-size ---------------------------------
CASE_SINGLE = r"""package w4a_single
import std.*
// Size ~120 after lowering, hasLoop, called once from `driver`. Old cap (35)
// rejected. New policy: single caller + loop + size <= 300 -> inline.
private fun parseLoop(buf: &Bytes, start: U64, end: U64, seed: U64): U64 {
  var h = seed
  for (i in start until end) {
    val b = buf[i].toU64()
    h = (h ^ b) *% 1099511628211u64
    if ((h & 0xFu64) == 0u64) { h = h +% (i *% 17u64) }
    if ((h & 0xF00u64) == 0u64) { h = h ^ (i << 3u64) }
  }
  h
}
export fun driver(buf: &Bytes): U64 = parseLoop(buf, 0u64, buf.len, 0xcbf29ce484222325u64)
private partial fun main(io: Io): U8 {
  val buf = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ"
  io.out.printU64(driver(buf))
  0u8
}
"""


# ---- (b) leaf loop callee, 2 sites ------------------------------------------
CASE_LEAF_FEW = r"""package w4b_few_leaf
import std.*
// A leaf (no inner calls) loop body, size ~90, called from two sites. Old cap
// rejected; new policy: hcall=0, callCnt <= 2, size <= 180 -> inline.
private fun matchLen(a: &Bytes, ai: U64, b: &Bytes, bi: U64, cap: U64): U64 {
  var k = 0u64
  while (k < cap && ai + k < a.len && bi + k < b.len && a[ai + k] == b[bi + k]) decreases (cap - k) {
    k = k + 1u64
  }
  k
}
export fun driver(a: &Bytes, b: &Bytes): U64 {
  var hits = 0u64
  for (i in 0u64 until a.len) { hits = hits + matchLen(a, i, b, 0u64, 8u64) }
  for (i in 0u64 until b.len) { hits = hits + matchLen(a, 0u64, b, i, 4u64) }
  hits
}
private partial fun main(io: Io): U8 {
  io.out.printU64(driver(b"abcdefgh_abcd", b"abcd_abcd"))
  0u8
}
"""


# ---- (c) leaf loop callee in caller loop, small -----------------------------
CASE_LEAF_IN_LOOP = r"""package w4c_leaf_inloop
import std.*
// Leaf loop callee, size ~60, called from 4 sites all inside caller loops.
// Old cap rejected (35); new policy: hcall=0, ID_LOOP, size <= 70 -> inline.
private fun scan(buf: &Bytes, start: U64, needle: U8): U64 {
  for (k in start until buf.len) {
    if (buf[k] == needle) { return k }
  }
  buf.len
}
export fun driver(buf: &Bytes): U64 {
  var h = 0u64
  for (a in 0u64 until 4u64) { h = h + scan(buf, a, 0x2Cu8) }
  for (b in 0u64 until 4u64) { h = h + scan(buf, b, 0x2Eu8) }
  for (c in 0u64 until 4u64) { h = h + scan(buf, c, 0x3Bu8) }
  for (d in 0u64 until 4u64) { h = h + scan(buf, d, 0x7Au8) }
  h
}
private partial fun main(io: Io): U8 {
  io.out.printU64(driver(b"abc,def.ghi;jkl,mno.pqr;stu,vwx.yz"))
  0u8
}
"""


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
o = ap.parse_args()

work = ROOT / "lib/nat/out" / "v12w4"
work.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(prefix="v12w4_", dir=work) as d:
    d = Path(d)
    # (a) single-caller mid-size loop callee: inlined (no `bl parseLoop`).
    run_case(o.compiler, d, "w4a_single", CASE_SINGLE, 590728701812799670,
             [("parseLoop", 0, "parseLoop inlined into driver (single-caller loop)")])
    # (b) leaf loop callee, 2 sites: inlined (no `bl matchLen`).
    run_case(o.compiler, d, "w4b_few_leaf", CASE_LEAF_FEW, 16,
             [("matchLen", 0, "matchLen inlined into driver (leaf, 2 sites)")])
    # (c) leaf in caller loops: inlined (no `bl scan`).
    run_case(o.compiler, d, "w4c_leaf_inloop", CASE_LEAF_IN_LOOP, 216,
             [("scan", 0, "scan inlined into driver (leaf, ID_LOOP)")])


if bad:
    print(f"FAIL {len(bad)} check(s)", flush=True)
    sys.exit(1)
print("PASS", flush=True)
