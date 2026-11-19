#!/usr/bin/env python3
"""Pasta field and Vesta MSM: Clever against zakura-pasta-curves 4.0.0 in one alternating run.

Every Clever build compiles lib/crypto/vesta.clv and the exported field kernels in
lib/crypto/pasta.clv with `clever c` and the native C target, then links Zakura's static
library (bench/crypto/pasta/rust,
features as Zakura deploys them on aarch64, assembly field multiply) into one.c. Rows:

  Clever             this checkout
  LABEL              --checkout LABEL=DIR: the same from another checkout (its compiler
                     DIR/.lake/build/bin/clever and its sources), e.g. the code before a change
  LABEL              --src LABEL=FILE: another vesta.clv (pasta.clv beside it), this compiler
  -PHASE             --ablate PHASE: this checkout with `clever c --opt-off PHASE`
  Zakura             the GLV multiexp halo2's best_multiexp takes first (generic bases)
  Zakura prepared    MSM only: Zakura's fixed-base path (try_prepare_zero_check once, outside
                     the timing, then multiexp_with_terms_vartime). A different and better
                     algorithm for bases known in advance: it is reported, not compared as
                     like for like. Zakura offers no preparation at 16,384 terms; the row
                     is left out there.

  Clever fixed       --fixed: vesta_prepare (outside the timing) + vesta_msm_fixed, window
                     FIXED_C (Clever's own fixed-base table; compare with Zakura prepared)

Workloads: Fp and Fq multiply latency, square latency and multiply throughput (four
independent chains), ns per operation; the MSM at n = 256, 2048, 16384 terms with Clever's
window c = 8, 10, 13 (Zakura picks its own; --window LABEL=7,9,12 gives a row other windows,
one per size in --sizes order), ns per MSM.
Every MSM row must print the same result checksum.

Threads: `--threads T` (default 1) runs every row with T threads: RAYON_NUM_THREADS=T for
Zakura (its multiexp splits the windows between rayon tasks), CLEVER_THREADS=T for Clever,
whose rows then call vesta_msm_par (window MSM_PAR_C, tp = ceil(T / W) term parts x
wp = min(T, W) window ranges, W the number of windows) and vesta_msm_fixed_par (tp = T base parts, window
FIXED_C_PAR), linked with the pthread pool of runtime/clever_rt.c (-DCLEVER_RT_FORCE_PTHREAD
on macOS, so that T is the thread count there too).

Protocol: fresh processes, the order alternates and reverses every other round, one
discarded warm-up round; medians, fastest sample, median of the paired ratios against the
first row and rounds won. A ratio within 5% of 1 is a tie. The load average is printed at
the start and the end. Works on Linux and macOS.

`--icount N` instead counts the user-space instructions of one N-term MSM per row (Clever
rows, Zakura, Zakura prepared; inputs converted and bases prepared outside the count) with
bench/crypto/pasta/icount.c, which single-steps under ptrace (Linux only; deterministic,
about a minute per 50M instructions). Zakura's MSM runs in a one-thread rayon pool on the
traced thread.

  python3 bench/crypto/pasta/bench.py [--samples 21] [--only field|msm] [--sizes 2048]
      [--checkout pre-v2=../base] [--src lanes=/tmp/vesta.clv] [--ablate sched] [--json F]
      [--window pre-v2=7,9,12] [--icount 2048]
"""
import argparse
import json
import os
import platform
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
OUT = os.path.join(ROOT, "out", "bench-pasta")
# n: (c, reps); c is the best window of the current lib/crypto/vesta.clv (bench/crypto/pasta/
# msm.c tries them all); rows of code with another best window take --window
MSM = {256: (8, 20), 1024: (9, 10), 2048: (10, 8), 4096: (11, 4), 16384: (13, 2)}
# fixed-base windows (docs/perf/VESTA-GAP.md): one thread, and T > 1 (every base part has all
# the 2^(c-1) buckets, so more parts want a smaller window)
FIXED_C = {256: 10, 1024: 12, 2048: 13, 4096: 14, 16384: 16}
# vesta_msm_par's window for T > 1 (host sweep, docs/perf/VESTA-GAP.md: one less than one
# thread's at 16,384 terms, where the windows are the jobs)
MSM_PAR_C = {256: 8, 1024: 9, 2048: 10, 4096: 11, 16384: 12}
FIXED_C_PAR = {256: 8, 1024: 9, 2048: 10, 4096: 11, 16384: 13}
FIELD_OPS = 2_000_000


def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def machine():
    s = f"{platform.system()} {platform.machine()}"
    if platform.system() == "Linux" and "orbstack" in platform.release():
        s = f"OrbStack Linux VM ({platform.machine()})"
    return s


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=15)
    ap.add_argument("--only", choices=["field", "msm"])
    ap.add_argument("--sizes", default="256,2048,16384")
    ap.add_argument("--checkout", action="append", default=[], metavar="LABEL=DIR")
    ap.add_argument("--src", action="append", default=[], metavar="LABEL=FILE")
    ap.add_argument("--ablate", action="append", default=[], metavar="PHASE")
    ap.add_argument("--no-prepared", action="store_true")
    ap.add_argument("--window", action="append", default=[], metavar="LABEL=C,C,..")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--json", default=None)
    ap.add_argument("--icount", type=int, default=0, metavar="N")
    ap.add_argument("--threads", type=int, default=1, metavar="T")
    ap.add_argument("--fixed", action="store_true")
    o = ap.parse_args(argv)
    if o.samples < 5:
        ap.error("at least 5 samples")
    sizes = [int(x) for x in o.sizes.split(",")]
    windows = {}  # (label, n) -> c
    for spec in o.window:
        label, _, cs = spec.partition("=")
        for n, c in zip(sizes, cs.split(",")):
            windows[(label, n)] = int(c)
    os.makedirs(OUT, exist_ok=True)

    tdir = os.path.join(OUT, "rust")
    sh(["cargo", "build", "--release", "--quiet", "--locked"], cwd=os.path.join(HERE, "rust"),
       env=dict(os.environ, CARGO_TARGET_DIR=tdir))
    rlib = os.path.join(tdir, "release", "libpasta_baseline.a")
    libs = ["-lpthread", "-ldl", "-lm", "-lgcc_s"] if platform.system() == "Linux" else []
    native_target = "-march=native" if platform.machine() in ("x86_64", "AMD64") else "-mcpu=native"
    rt = ["-DCLEVER_RT_FORCE_PTHREAD", os.path.join(ROOT, "runtime", "clever_rt.c")]

    # (label, compiler, source, extra clever flags)
    builds = [("Clever", o.clever, os.path.join(ROOT, "lib", "crypto", "vesta.clv"), [])]
    for spec in o.checkout:
        label, _, tree = spec.partition("=")
        tree = os.path.abspath(tree)
        builds.append((label, os.path.join(tree, ".lake", "build", "bin", "clever"),
                       os.path.join(tree, "lib", "crypto", "vesta.clv"), []))
    for spec in o.src:
        label, _, src = spec.partition("=")
        builds.append((label, o.clever, os.path.abspath(src), []))
    for ph in o.ablate:
        builds.append((f"-{ph}", o.clever, builds[0][2], ["--opt-off", ph]))
    exes = {}
    for label, clever, src, flags in builds:
        slug = label.lower().replace(" ", "-")
        cfile = os.path.join(OUT, f"vesta-{slug}.c")
        sh([clever, "c", src, *flags, "-o", cfile])
        obj = cfile[:-2] + ".o"
        sh([o.cc, "-std=c11", "-O3", native_target, "-w", "-c", cfile, "-o", obj])
        objects = [obj]
        # Older checkouts exported these field kernels from the Vesta entry.
        with open(cfile, encoding="utf-8") as generated:
            exports_field = "void fp_mul_chain(" in generated.read()
        if not exports_field:
            pasta = os.path.join(os.path.dirname(src), "pasta.clv")
            pasta_c = os.path.join(OUT, f"pasta-{slug}.c")
            pasta_obj = pasta_c[:-2] + ".o"
            sh([clever, "c", pasta, *flags, "-o", pasta_c])
            sh([o.cc, "-std=c11", "-O3", native_target, "-w", "-c", pasta_c, "-o", pasta_obj])
            objects.append(pasta_obj)
        exe = os.path.join(OUT, f"one-{slug}")
        sh([o.cc, "-O2", os.path.join(HERE, "one.c"), *objects, *rt, rlib, *libs, "-o", exe])
        exes[label] = exe
    first = exes["Clever"]
    T = o.threads
    env = dict(os.environ, RAYON_NUM_THREADS=str(T), CLEVER_THREADS=str(T))

    if o.icount:
        return icount(o, builds, exes, env)

    work = []  # (title, [(row, argv)])
    if o.only != "msm":
        for f in ("fp", "fq"):
            for op, title in (("mul", "multiply latency"), ("sq", "square latency"),
                              ("tput", "multiply throughput (4 chains)")):
                rows = [(b[0], [exes[b[0]], "field", "clever", f, op, str(FIELD_OPS)]) for b in builds]
                rows.append(("Zakura", [first, "field", "zakura", f, op, str(FIELD_OPS)]))
                work.append((f"{f.upper()} {title}, ns per operation", rows))
    if o.only != "field":
        for n in sizes:
            c, reps = MSM[n]
            data = os.path.join(OUT, f"msm-{n}.bin")
            if not os.path.exists(data):
                sh([first, "gen", data, str(n)])
            cc = lambda b: windows.get((b[0], n), c if T == 1 else MSM_PAR_C[n])
            if T == 1:
                rows = [(b[0], [exes[b[0]], "msm", "clever", data, str(n), str(cc(b)), str(reps)])
                        for b in builds]
            else:
                def grid(b):
                    w = 127 // cc(b) + 1
                    return [str(-(-T // w)), str(min(T, w))]
                rows = [(b[0], [exes[b[0]], "msm", "par", data, str(n), str(cc(b)), str(reps), *grid(b)])
                        for b in builds]
            if o.fixed:
                fc = FIXED_C[n] if T == 1 else FIXED_C_PAR[n]
                rows.append(("Clever fixed", [first, "msm", "fixed" if T == 1 else "fixedpar", data, str(n),
                                              str(fc), str(reps), str(T)]))
            rows.append(("Zakura", [first, "msm", "zakura", data, str(n), str(c), str(reps)]))
            if not o.no_prepared and n < 16384:
                rows.append(("Zakura prepared", [first, "msm", "prepared", data, str(n), str(c), str(reps)]))
            work.append((f"Vesta MSM, {n} terms (Clever c = {c if T == 1 else MSM_PAR_C[n]}), {T} thread{'s' if T > 1 else ''}, "
                         f"us per MSM", rows))

    load0 = os.getloadavg()
    print(f"machine: {machine()}; {sh([o.cc, '--version']).splitlines()[0]}; "
          f"{sh(['rustc', '--version']).strip()}")
    print(f"load average at start: {load0[0]:.1f} {load0[1]:.1f} {load0[2]:.1f}; threads {T} "
          f"(RAYON_NUM_THREADS, CLEVER_THREADS)")
    report = {"machine": machine(), "load_start": load0, "samples": o.samples, "threads": T, "work": []}
    for title, rows in work:
        names = [r for r, _ in rows]
        times = {r: [] for r in names}
        sums = {}
        for rnd in range(o.samples + 1):
            order = rows if rnd % 2 == 0 else list(reversed(rows))
            for r, cmd in order:
                out = sh(cmd, env=env).split()
                sums.setdefault(r, out[0])
                if out[0] != sums[r]:
                    sys.exit(f"{title}: {r} is not deterministic")
                if rnd > 0:
                    times[r].append(float(out[1]))
        msm = title.startswith("Vesta")
        if msm and len(set(sums.values())) != 1:
            sys.exit(f"{title}: results differ: {sums}")
        scale = 1e-3 if msm else 1.0
        print(f"\n{title}, {o.samples} samples")
        print(f"  {'row':<16} {'median':>10} {'fastest':>10} {'/ Clever':>9} {'fastest/':>9} {'Clever won':>11}")
        base = times["Clever"]
        entry = {"title": title, "rows": []}
        for r in names:
            ratios = [b / t for b, t in zip(base, times[r])]
            pm = statistics.median(ratios)
            won = sum(1 for x in ratios if x < 1)
            fr = min(base) / min(times[r])
            med = statistics.median(times[r]) * scale
            fast = min(times[r]) * scale
            extra = "" if r == "Clever" else f" {pm:>8.3f}x {fr:>8.3f}x {won:>7}/{len(ratios):<3}"
            print(f"  {r:<16} {med:>10.2f} {fast:>10.2f}{extra}")
            entry["rows"].append({"row": r, "median": med, "fastest": fast, "clever_over_row": pm,
                                  "fastest_ratio": fr, "clever_won": won, "samples": times[r]})
        report["work"].append(entry)
    load1 = os.getloadavg()
    print(f"\nload average at end: {load1[0]:.1f} {load1[1]:.1f} {load1[2]:.1f}")
    print("'/ Clever' is the median over rounds of Clever's time divided by the row's (below 1:"
          " Clever faster); within 0.95 .. 1.05 is a tie.")
    report["load_end"] = load1
    if o.json:
        json.dump(report, open(o.json, "w"), indent=1)
    return 0


def icount(o, builds, exes, env):
    import re
    if platform.system() != "Linux":
        sys.exit("--icount needs Linux ptrace (bench/crypto/pasta/icount.c)")
    n = o.icount
    c, _ = MSM[n]
    windows = {}
    for spec in o.window:
        label, _, cs = spec.partition("=")
        windows[label] = int(cs.split(",")[0])
    data = os.path.join(OUT, f"msm-{n}.bin")
    first = exes["Clever"]
    if not os.path.exists(data):
        sh([first, "gen", data, str(n)])
    ic = os.path.join(OUT, "icount")
    sh([o.cc, "-O2", os.path.join(HERE, "icount.c"), "-o", ic])
    rows = [(b[0], exes[b[0]], "clever") for b in builds]
    rows += [("Zakura", first, "zakura")]
    if not o.no_prepared and n < 16384:
        rows += [("Zakura prepared", first, "prepared")]
    print(f"machine: {machine()}; user-space instructions of one {n}-term MSM "
          f"(ptrace single-step, bench/crypto/pasta/icount.c); Clever c = {c}")
    res, sums = {}, {}
    for label, exe, impl in rows:
        p = subprocess.run([ic, exe, "icount", impl, data, str(n), str(windows.get(label, c))], capture_output=True,
                           text=True, env=env)
        m = re.search(r"instructions (\d+)", p.stderr)
        if p.returncode != 0 or not m:
            sys.exit(f"icount failed for {label}: {p.stderr}")
        res[label] = int(m.group(1))
        sums[label] = p.stdout.split()[0]
        print(f"  {label:<16} {res[label]:>14,}  ({res[label] / res['Clever']:.3f} of Clever)", flush=True)
    if len(set(sums.values())) != 1:
        sys.exit(f"results differ: {sums}")
    if o.json:
        json.dump({"machine": machine(), "n": n, "c": c, "instructions": res}, open(o.json, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
