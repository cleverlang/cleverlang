"""Exercise the native source CLI against an independently built Lean oracle."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from filecmp import cmp
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "flow"))
from compare import fixtures, oracle

TARGETS = ("darwin-arm64", "linux-arm64", "linux-x86_64")


def inputs(ref, libs):
    tests = ref / "tests"
    cases = sorted((tests / "cases").rglob("*.clvr"))
    apps = sorted((tests / "io").rglob("*.clvr"))
    apis = sorted(libs.glob("*/*/src/api.clvr"))
    if (len(cases), len(apps), len(apis)) != (1046, 23, 23):
        raise SystemExit("expected the 0.4.0 case, IO and API trees")
    for p in cases + apps:
        yield p, str(p.relative_to(tests)), "lib"
    for p in apis + [libs / "codecs/zstd/src/zstd.clvr"]:
        yield p, str(p.relative_to(libs)), "lib"
    for p in ("src/main.clvr", "src/mirror/main.clvr"):
        yield Path(p), p, "lib"
    for p in apps:
        yield p, str(p.relative_to(tests)), "exe"


def invoke(compiler, ref, cwd, target, optimize, src, stem, mode):
    def rel(p):
        return str(p.resolve().relative_to(cwd))

    env = os.environ.copy()
    vendor = src.parent.parent / "vendor"
    if (vendor / "store").is_dir():
        env["CLEVER_CACHE"] = rel(vendor)
    cmd = [compiler.resolve(), "bundle" if mode == "exe" else "both", rel(src),
           "--toolchain", rel(ref), "--platform", target, "-o", rel(stem),
           "--standalone-opt" if optimize else "--no-opt"]
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, env=env, timeout=600)
    except subprocess.TimeoutExpired:
        return "timeout"
    if p.returncode == 0:
        return "accepted"
    log = p.stderr + p.stdout
    stem.with_suffix(".log").write_bytes(log)
    if p.returncode != 1 or not log.strip() or log.startswith(b"trap"):
        return "crash"
    if b"unsupported:" in log:
        return "unsupported"
    if mode == "exe" and b"unavailable foreign import clever_net_trap_signals" not in log:
        return "other error"
    return "rejected"


def run(args, root, target, optimize, exe):
    label = "standalone-opt" if optimize else "no-opt"
    d = root / label / target
    d.mkdir(parents=True)
    sources = list(inputs(args.ref, args.libs))
    rows = [(p, d / f"ref{i}", mode) for i, (p, _, mode) in enumerate(sources)]
    fixtures(exe, d, target, rows, args.jobs, optimize=optimize)
    cwd = Path(os.path.commonpath([p.resolve() for p in (Path.cwd(), args.ref, args.libs)]))

    def compare_one(i):
        src, ref, mode = rows[i]
        _, name, _ = sources[i]
        out = d / f"new{i}"
        status = invoke(args.compiler, args.ref, cwd, target, optimize, src, out, mode)
        negative = src.name.startswith("err_") or (mode == "exe" and src.name == "runtime_gaps.clvr")
        diffs = []
        if negative:
            if status != "rejected" or any(out.with_suffix(ext).exists() for ext in (".flow", ".ll")):
                diffs.append("rejection")
        elif status != "accepted":
            diffs.append("compilation")
        else:
            for ext in (".flow", ".ll"):
                actual = out.with_suffix(ext)
                if not actual.exists() or not cmp(actual, ref.with_suffix(ext), shallow=False):
                    diffs.append(ext)
        return mode, name, status, ",".join(diffs) or "ok"

    counts = Counter()
    failed = 0
    with (d / "results.tsv").open("w") as report, ThreadPoolExecutor(args.jobs) as pool:
        for row in pool.map(compare_one, range(len(rows))):
            print(*row, sep="\t", file=report, flush=True)
            mode, _, status, diff = row
            counts[mode, status, diff] += 1
            failed += diff != "ok"
    print(target, label, dict(counts), flush=True)
    return failed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ref", type=Path, default=Path("../clvr-04-release"))
    parser.add_argument("--libs", type=Path, default=Path("../../clever-libs"))
    parser.add_argument("--compiler", type=Path, default=Path("out/cleverc-mirror"))
    parser.add_argument("--target", action="append", choices=TARGETS)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--standalone-opt", action="store_true")
    args = parser.parse_args()
    os.environ["CLEVER_TOOLCHAIN"] = str(args.ref.resolve())
    Path("out").mkdir(exist_ok=True)
    root = Path(os.path.relpath(tempfile.mkdtemp(dir="out", prefix="mirror-")))
    print("Results in", root, flush=True)
    exe = oracle(args.ref, root)
    failed = sum(run(args, root, t, args.standalone_opt, exe) for t in args.target or TARGETS)
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())
