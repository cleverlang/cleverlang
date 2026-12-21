"""Produce paired 0.4.0 fixtures, then compare both public core commands."""
import argparse
import collections
import concurrent.futures
import os
from pathlib import Path
import subprocess
import tempfile


def oracle(ref, root):
    env = dict(os.environ, LEAN_PATH=str(ref / ".lake/build/lib/lean"))
    ir = ref / ".lake/build/ir/Clever"
    objects = sorted(ir.rglob("*.c.o.export"))
    if not objects:
        raise SystemExit("Build the reference executable and Lean modules first")
    c = root / "Golden.c"
    exe = root / "oracle"
    subprocess.run(["lean", "-c", c, "tests/flow/Golden.lean"], env=env, check=True)
    subprocess.run(["leanc", "-o", exe, c, *objects], env=env, check=True)
    return exe


def compare(core, path):
    for command, suffix in [("flow-roundtrip", ".flow"), ("flow-llvm", ".ll")]:
        dest = path.with_suffix(".actual" + suffix)
        subprocess.run([core, command, path, "-o", dest], check=True)
        subprocess.run(["cmp", path.with_suffix(suffix), dest], check=True)
        dest.unlink()


def fixtures(exe, directory, target, rows, jobs, *, optimize=True):
    flags = [] if optimize else ["--no-opt"]

    def generate(index):
        batch = rows[index::jobs]
        manifest = directory / f"batch{index}"
        env = os.environ.copy()
        manifest.write_text("".join(f"{file}\t{stem}\t{mode}\n" for file, stem, mode in batch))
        log = subprocess.check_output([exe, target, manifest, *flags], env=env, text=True)
        manifest.with_suffix(".log").write_text(log)
        outputs = []
        for file, stem, mode in batch:
            flow = stem.with_suffix(".flow")
            negative = file.name.startswith("err_")
            unsupported = mode == "exe" and file.name == "runtime_gaps.clvr"
            if not flow.exists() and not negative and not unsupported:
                vendor = file.parent.parent / "vendor"
                if (vendor / "store").is_dir():
                    retry = directory / f"retry{index}"
                    retry.write_text(f"{file}\t{stem}\t{mode}\n")
                    env["CLEVER_CACHE"] = str(vendor)
                    subprocess.run([exe, target, retry, *flags], env=env, check=True)
            if flow.exists() and stem.with_suffix(".ll").exists():
                outputs.append((mode, flow))
            elif negative and not flow.exists() and f"{file}\tfrontend or Flow rejected" in log:
                continue
            elif unsupported and "unavailable foreign import clever_net_trap_signals" in log:
                continue
            else:
                raise SystemExit(f"missing reference output for {file}, see {manifest}.log")
        return outputs

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        return [pair for batch in pool.map(generate, range(jobs)) for pair in batch]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ref", type=Path, default=Path("../clvr-04-release"))
    parser.add_argument("--libs", type=Path, default=Path("../../clever-libs"))
    parser.add_argument("--core", type=Path, default=Path("out/stage1/cleverc-core"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--target", action="append", choices=["darwin-arm64", "linux-arm64", "linux-x86_64"])
    args = parser.parse_args()
    tests = args.ref / "tests"
    cases = sorted((tests / "cases").rglob("*.clvr"))
    io = sorted((tests / "io").rglob("*.clvr"))
    libs = sorted(args.libs.glob("*/*/src/api.clvr"))
    if not cases or not io or not libs:
        parser.error("expected tests/cases, tests/io and library API files")
    programs = io + [tests / f for f in ("llvm/features.clvr", "llvm/perf/crypto.clvr", "jit/guard.clvr")]
    root = Path(os.path.relpath(tempfile.mkdtemp(dir="out", prefix="flow-")))
    print("Fixture directory", root, flush=True)
    exe = oracle(args.ref, root)
    for target in args.target or ["darwin-arm64", "linux-arm64", "linux-x86_64"]:
        folder = root / target
        folder.mkdir()
        rows = [(p, folder / f"lib{j}", "lib") for j, p in enumerate(cases + io + libs)]
        rows.extend((p, folder / f"exe{j}", "exe") for j, p in enumerate(programs))
        pairs = fixtures(exe, folder, target, rows, args.jobs)
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(lambda pair: compare(args.core, pair[1]), pairs))
        counts = collections.Counter(mode for mode, _ in pairs)
        print(target, "identical Flow and LLVM", dict(counts), "no reference pair", len(rows)-len(pairs))
        # Truncated or trailing data must fail before opening the destination.
        data = pairs[0][1].read_bytes()
        malformed = folder / "bad.flow"
        dest = folder / "bad.out"
        for payload in (data[:-1], data+b"x", b"CF04"+b"\xff"*20, b"CF04\x01\xff"):
            malformed.write_bytes(payload)
            result = subprocess.run([args.core, "flow-roundtrip", malformed, "-o", dest])
            if result.returncode != 1 or dest.exists():
                raise SystemExit("malformed input did not fail cleanly")


if __name__ == "__main__":
    main()
