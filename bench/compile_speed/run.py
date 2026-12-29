#!/usr/bin/env python3
"""bench/compile_speed: wall time from a source file to an executable or a wasm module.

Three compilers of this repository: `clever` through LLVM, `clever` through lib/nat (`--natir`,
`--nat`), and the self-hosted `cleverc exe`. For each program the routes run in turn, once per
round, so that a change of the machine's load falls on all of them; the table has medians.

  cold        an empty build cache for every sample. The parts that belong to the compiler and not
              to the program are ready: nat-core, natwasm and lib/nat's compiled runtime.
  cold, rt    the same with lib/nat's runtime not compiled yet
  unchanged   the command again with nothing changed

Every executable is run once after its last build and its output compared.

  run.py [--rounds 7] [--programs hello,sha256,nat] [--cleverc FILE] [--json FILE]

Run from anywhere; needs a built `clever`, LLVM on PATH and Node for the wasm modules.
"""
import argparse, json, os, platform, shutil, statistics, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLEVER = ROOT / ".lake/build/bin/clever"
WORK = ROOT / "out/compile_speed"
PROGRAMS = {"hello": "tests/io/hello.clvr", "sha256": "examples/verified-silicon/sha256.clvr",
            "nat": "lib/nat/src/main.clvr"}
# lib/nat opens files, which `clever c --natir` and wasm modules of these routes cannot
FILES = {"clever c --exe", "clever c --exe --dev", "cleverc exe -O2", "cleverc exe --dev"}


def sh(cmd, env=None):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, env=env, capture_output=True)
    if p.returncode:
        sys.exit(f"{' '.join(map(str, cmd))}: exit {p.returncode}\n{p.stderr.decode()}{p.stdout.decode()}")
    return p


def fresh(d):
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    return d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rounds", type=int, default=7)
    ap.add_argument("--programs", default="hello,sha256", help="of hello, sha256, nat (lib/nat, about 30,000 lines)")
    ap.add_argument("--cleverc", type=Path, help="a built cleverc (default: build it)")
    ap.add_argument("--json", type=Path)
    o = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    tools = WORK / "tools"
    tools.mkdir(exist_ok=True)
    base = {k: v for k, v in os.environ.items() if not k.startswith(("CLEVER", "NAT_"))}
    benv = dict(base, CLEVER_BUILD_CACHE=str(WORK / "tool-cache"))
    for name, src in [("nat-core", "lib/nat/src/main.clvr"), ("natwasm", "lib/nat/src/wasm/main.clvr")]:
        sh([CLEVER, "c", src, "--exe", "-o", tools / name], benv)
    cc = o.cleverc.resolve() if o.cleverc else tools / "cleverc"
    if not o.cleverc:
        sh([CLEVER, "c", "lib/cleverc/src/main.clvr", "--exe", "-o", cc], benv)

    # `cleverc` reads and writes below the working directory only: relative paths
    rel = lambda p: str(Path(p).relative_to(ROOT))
    nat_rt, cc_rt = WORK / "nat-rt", WORK / "cc-rt"
    fresh(nat_rt), fresh(cc_rt)
    host = "darwin-arm64" if platform.system() == "Darwin" else "linux-" + platform.machine().replace("aarch64", "arm64")

    def lean(args, ext=""):
        """A route of `clever`: the command, and what empties its caches."""
        def make(src, name, tag):
            out, cache = WORK / f"{name}.{tag}{ext}", WORK / "cache" / f"{name}.{tag}"
            env = dict(base, CLEVER_BUILD_CACHE=str(cache), NAT_CORE=str(tools / "nat-core"),
                       CLEVER_NAT_WASM=str(tools / "natwasm"), NAT_RT_CACHE=str(nat_rt))
            return [CLEVER, *args[:1], src, *args[1:], "-o", out], env, out, lambda: fresh(cache)
        return make

    def self_hosted(args, ext="", rt=True):
        def make(src, name, tag):
            out, cache = WORK / f"{name}.{tag}{ext}", WORK / "cache" / f"{name}.{tag}"
            rtc = cc_rt if rt else WORK / "cache" / f"{name}.{tag}.rt"
            cmd = [cc, "exe", src, "-o", rel(out), "--toolchain", ".", "--cache", rel(cache), "--rt-cache", rel(rtc), *args]
            return cmd, base, out, lambda: (fresh(cache), None if rt else fresh(rtc))
        return make

    # label, route, does "unchanged" say something of its own
    routes = [
        ("clever c --exe", lean(["c", "--exe"]), True),
        ("clever c --exe --dev", lean(["c", "--exe", "--dev"]), True),
        ("clever c --exe --natir", lean(["c", "--exe", "--natir"]), True),
        ("clever c --exe --natir --dev", lean(["c", "--exe", "--natir", "--dev"]), True),
        ("cleverc exe -O2", self_hosted(["-O2"]), True),
        ("cleverc exe --dev", self_hosted(["--dev"]), True),
        ("cleverc exe --dev, rt", self_hosted(["--dev"], rt=False), False),
        ("clever wasm", lean(["wasm"], ".wasm"), True),
        ("clever wasm --nat", lean(["wasm", "--nat"], ".wasm"), True),
        ("cleverc exe --backend=wasm", self_hosted(["--backend=wasm"], ".wasm"), True),
    ]
    result = {"host": host, "rounds": o.rounds, "load_before": os.getloadavg(), "programs": {}}
    for name in o.programs.split(","):
        jobs = [(label, *make(PROGRAMS[name], name, f"r{i}"), again) for i, (label, make, again) in enumerate(routes)
                if name != "nat" or label in FILES]
        rows = {label: {"cold": [], "unchanged": []} for label, *_ in jobs}
        for round_ in range(-1, o.rounds):  # round -1 is not counted: it fills the shared runtime caches
            for label, cmd, env, out, clean, again in (jobs if round_ % 2 else jobs[::-1]):
                clean()
                out.unlink(missing_ok=True)
                for state in ["cold", "unchanged"] if again else ["cold"]:
                    t = time.perf_counter_ns()
                    sh(cmd, env)
                    if round_ >= 0:
                        rows[label][state].append((time.perf_counter_ns() - t) / 1e6)
        for label, _, _, out, _, _ in jobs:
            if out.suffix == ".wasm":
                sh(["node", "-e", f"if (!WebAssembly.validate(require('fs').readFileSync({str(out)!r}))) process.exit(1)"])
            elif name == "hello":
                got = subprocess.run([out], capture_output=True).stdout
                if got != b"hello, world\n42\n":
                    sys.exit(f"{label}: hello prints {got!r}")
            elif name == "nat":
                sh([out, "compile-ir", "lib/nat/tests/bridge/recurrence.natir", "--no-rt-cache", "--rt",
                    "lib/nat/rt/natrt.clvr", "-o", "out/compile_speed/recurrence"])
                sh([tools / "nat-core", "compile-ir", "lib/nat/tests/bridge/recurrence.natir", "--no-rt-cache",
                    "--rt", "lib/nat/rt/natrt.clvr", "-o", "out/compile_speed/recurrence.want"])
                if (WORK / "recurrence").read_bytes() != (WORK / "recurrence.want").read_bytes():
                    sys.exit(f"{label}: lib/nat writes another image")
            else:
                sh([sys.executable, "examples/verified-silicon/kat.py", out])
            rows[label]["bytes"] = out.stat().st_size
        result["programs"][name] = rows
        print(f"\n### {name}\n\n| command | cold ms (min) | unchanged ms (min) | output bytes |\n|---|---:|---:|---:|")
        cell = lambda xs: f"{statistics.median(xs):.1f} ({min(xs):.1f})" if xs else ""
        for label, r in rows.items():
            print(f"| `{label}` | {cell(r['cold'])} | {cell(r['unchanged'])} | {r['bytes']:,} |")
    result["load_after"] = os.getloadavg()
    print(f"\n{host}, {o.rounds} rounds, load {result['load_before'][0]:.1f} before, {result['load_after'][0]:.1f} after")
    if o.json:
        o.json.write_text(json.dumps(result, indent=1) + "\n")


if __name__ == "__main__":
    main()
