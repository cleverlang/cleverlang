#!/usr/bin/env python3
"""Where buildFew (lib/nat/src/incr.clvr) finds the globals: python3 tests/natir/v12_r3_incr_globals.py path/to/cleverc

A small edit patches the last image in place: the new code of a few functions, with the addresses of the globals they use
from a table (number of the symbol, address) of the build before. buildFew turns the table into a map by symbol number.
The edits here are in the functions that read the constants and the limit of the stack. Cases:

  none       a program without data of its own
  twice      constants with the same bytes, which are one symbol
  mutable    the limit of the stack, which recursive functions read: in the data segment and not with the constants
  new        the edit brings a constant that the table does not have: a build that sees all
  sparse     constants that change again and again: the numbers of the live symbols are the last of a long list

Every image has to run and print what the edited source says (computed here as well). Where buildFew can do it, it must
have: it compiles the edited functions and no other, where the build that sees all makes the entry points again too (both
patch the image in place, `selective=true` says nothing). For `new` it must not. The map is bounded by the symbols of the
pack: the quick build of `sparse` may not take more memory than a full one."""
import argparse, concurrent.futures as cf, os, platform, re, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--work", default=f"lib/nat/out/v12-r3-globals-{os.getpid()}")
ap.add_argument("--keep", action="store_true")
o = ap.parse_args()
C = str(o.compiler.resolve())
M64 = (1 << 64) - 1
TRAP = 3
# (the packages of a build without CLEVER_STD)
ENV = {k: v for k, v in os.environ.items() if k != "CLEVER_STD"}


def source(consts, ver, deep=False, extra=None):
    """Programs that sum up bytes of their constants, chosen at run time so that the constants stay data."""
    picks = "".join(f"  h = h *% 31 +% K{i}[(h +% {i}) % K{i}.len].toU64()\n" for i in range(len(consts))) + f"  h = h ^ {ver}\n"
    rec = f"partial fun down(n: U64, h: U64): U64 = if (n == 0) h else down(n - 1, h *% 7 +% n) ^ {ver}\n" if deep else ""
    more = f"  val e = b\"{extra}\"\n  h = h *% 31 +% e[h % {len(extra)}].toU64()\n" if extra else ""
    return ("package demo\nimport std.io.*\n" + "".join(f'const K{i}: Bytes = b"{t}"\n' for i, t in enumerate(consts)) + rec +
            f"fun hot(x: U64, n: U64): U64 {{\n  var h = x\n  for (i in 0u64 until n) {{ h = (h *% 0x9E3779B1) ^ (h >> 29) }}\n  h\n}}\n"
            f"fun pick(x: U64): U64 {{\n  var h = x\n{picks}{more}  h\n}}\n"
            "partial fun main(io: Io) {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n"
            f"  val deep = args.envString(\"V12_R3_DEEP\") != null\n  val x = if (args.envString(\"V12_R3_UNSET\") == null) 1u64 else 2u64\n"
            f"  val h = hot(pick(x), 97){' ^ down(if (deep) 1000000000u64 else 20u64, x)' if deep else ''}\n  out.println(\"${{h}}\".utf8)\n}}\n")


def model(consts, ver, deep=False, extra=None):
    h = start = 1                                     # (the program asks the environment for it)
    for i, t in enumerate(consts): h = (h * 31 + ord(t[((h + i) & M64) % len(t)])) & M64
    h ^= ver
    if extra: h = (h * 31 + ord(extra[h % len(extra)])) & M64
    for _ in range(97): h = ((h * 0x9E3779B1) & M64) ^ (h >> 29)
    def down(n, v): return v if n == 0 else down(n - 1, (v * 7 + n) & M64) ^ ver
    return h ^ (down(20, start) if deep else 0)


def name(k, r=0): return f"constant {k:04d} of round {r:03d} ~ data"


DISTINCT = [name(k) for k in range(60)]
CASES = {
    # steps: (arguments of source, by buildFew? None: either)
    "none": [(([], 1), None), (([], 2), True), (([], 3), True)],
    "twice": [(([name(k // 3) for k in range(60)], v), v > 1 or None) for v in (1, 2, 3)],
    "mutable": [((DISTINCT, v, True), v > 1 or None) for v in (1, 2, 3)],
    "mutable and no data": [(([], v, True), v > 1 or None) for v in (1, 2, 3)],
    "new": [((DISTINCT, 1), None), ((DISTINCT, 2, False, "a constant of the edit"), False), ((DISTINCT, 3, False, "a constant of the edit"), True)],
    "sparse": [(([name(k, r) for k in range(240)], r), None) for r in range(1, 9)] + [(([name(k, 8) for k in range(240)], v), True) for v in (20, 21)],
}


def lane(case):
    d = ROOT / o.work / case.replace(" ", "")
    (d / "src").mkdir(parents=True)
    (d / "src/clever.toml").write_text(f'[package]\nname = "demo"\n\n[deps]\nstd = {{ path = "{ROOT / "lib/std/src"}" }}\n')
    rel = lambda p: str(p.relative_to("/"))
    (d / "c").mkdir(); (d / "rt").mkdir()
    bad, peak, patched = [], [], 0
    for args, patch in CASES[case]:
        (d / "src/main.clvr").write_text(source(*args))
        r = subprocess.run(["/usr/bin/time", "-l", C, "exe", rel(d / "src/main.clvr"), "--toolchain", rel(ROOT), "--backend=nat", "--dev", "--page-patch", "--time",
                            "--cache", rel(d / "c"), "--rt-cache", rel(d / "rt"), "--jobs", "4", "-o", rel(d / "exe")], cwd="/", env=ENV, capture_output=True, text=True, timeout=120)
        log = r.stdout + r.stderr
        if r.returncode: return case, [f"build {args[1]}: {log[:400]}"], ""
        edited, made = re.search(r"\[slice\] used: funcs=\d+ changed=(\d+)", log), re.search(r"\[incr\] .*compiled=(\d+)", log)
        was = edited is not None and made is not None and edited[1] == made[1]
        patched += was
        if patch is not None and was != patch: bad.append(f"version {args[1]}: {'by buildFew' if was else 'not by buildFew'}")
        rss = re.search(r"(\d+)\s+maximum resident set size", log)
        peak.append((was, int(rss[1]) >> 20 if rss else 0))
        (d / "exe").chmod(0o755)
        got = subprocess.run([str(d / "exe")], capture_output=True, text=True, timeout=20)
        if got.returncode or got.stdout.strip() != str(model(*args)): bad.append(f"version {args[1]}: exit {got.returncode}, printed {(got.stdout + got.stderr).strip()[:40]}, not {model(*args)}")
        # Too deep: only with the right address of the limit does it stop cleanly. Other places may hold something that
        # passes for a limit now and then, hence several runs.
        for _ in range(6 if len(args) > 2 and args[2] else 0):
            got = subprocess.run([str(d / "exe")], env=ENV | {"V12_R3_DEEP": "1"}, capture_output=True, text=True, timeout=20)
            if got.returncode != TRAP or "stack overflow" not in got.stdout + got.stderr:
                bad.append(f"version {args[1]}, too deep: exit {got.returncode}, printed {(got.stdout + got.stderr).strip()[:40]}")
                break
    full, few = max((m for w, m in peak if not w), default=0), max((m for w, m in peak if w), default=0)
    if case == "sparse" and few > full: bad.append(f"buildFew took {few} MB, a full build {full} MB")
    return case, bad, f"{len(CASES[case])} builds, {patched} by buildFew; at most {few} MB there, {full} MB for the others"


def main():
    if not (sys.platform == "darwin" and platform.machine() == "arm64"):
        print("skip: images are patched in place on macOS arm64 only")
        return 0
    shutil.rmtree(ROOT / o.work, ignore_errors=True)
    with cf.ThreadPoolExecutor(len(CASES)) as pool: done = list(pool.map(lane, CASES))
    for case, bad, note in done:
        print("BAD" if bad else "ok ", case, f"({note})" if note else "", flush=True)
        for b in bad[:4]: print("     ", b)
    failed = sum(bool(b) for _, b, _ in done)
    if not o.keep: shutil.rmtree(ROOT / o.work, ignore_errors=True)
    print(f"FAIL {failed}" if failed else "PASS")
    return int(failed > 0)


sys.exit(main())
