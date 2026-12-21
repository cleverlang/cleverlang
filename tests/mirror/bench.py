"""Process wall times for source to library LLVM on Darwin."""
import argparse
from filecmp import cmp
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ref", type=Path, default=Path("../clvr-04-release"))
    parser.add_argument("--libs", type=Path, default=Path("../../clever-libs"))
    parser.add_argument("--compiler", type=Path, default=Path("out/cleverc-mirror"))
    parser.add_argument("--standalone-opt", action="store_true")
    parser.add_argument("--mirror-self", action="store_true")
    args = parser.parse_args()
    root = Path(os.path.commonpath([p.resolve() for p in (Path.cwd(), args.ref, args.libs)]))

    def rel(p):
        return str(p.resolve().relative_to(root))

    sources = [args.ref / "tests/cases/arith_checked.clvr", args.ref / "tests/io/hello.clvr",
               args.libs / "crypto/tls/src/api.clvr", Path("src/main.clvr")]
    if args.mirror_self:
        sources.append(Path("src/mirror/main.clvr"))
    print("source\tlean_ms\tmirror_ms\tidentical\tlean_runs_ms\tmirror_runs_ms", flush=True)
    with tempfile.TemporaryDirectory(dir="out") as folder:
        a, b = (Path(folder) / name for name in ("ref.ll", "mirror.ll"))
        for p in sources:
            env = dict(os.environ, CLEVER_TOOLCHAIN=rel(args.ref))
            vendor = p.parent.parent / "vendor"
            if (vendor / "store").is_dir():
                env["CLEVER_CACHE"] = rel(vendor)
            flags = ["--platform", "darwin-arm64"]
            if not args.standalone_opt:
                flags.append("--no-opt")
            lean = [rel(args.ref / ".lake/build/bin/clever"), "c", rel(p), "--llvm", *flags, "-o", rel(a)]
            mirror = [rel(args.compiler), "llvm", rel(p), "--toolchain", rel(args.ref), *flags, "-o", rel(b)]
            if args.standalone_opt:
                mirror.append("--standalone-opt")
            times = [[], []]
            identical = True
            for iteration in range(3):
                for index in ([0, 1] if iteration != 1 else [1, 0]):
                    dest = [a, b][index]
                    dest.unlink(missing_ok=True)
                    command = [lean, mirror][index]
                    start = perf_counter_ns()
                    subprocess.run(command, cwd=root, env=env, check=True)
                    elapsed = perf_counter_ns() - start
                    times[index].append(round(elapsed / 1e6, 3))
                identical &= cmp(a, b, shallow=False)
            print(p, median(times[0]), median(times[1]), identical, *times, sep="\t", flush=True)


if __name__ == "__main__":
    main()
