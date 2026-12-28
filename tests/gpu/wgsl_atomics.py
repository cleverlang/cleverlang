#!/usr/bin/env python3
"""`atomicAdd` in `clever wgsl`: the arrays it writes are `atomic<u32>` and nothing else is, on the
same source that Metal and SPIR-V compile. Naga or Tint checks the WGSL when available (NAGA), and
with Deno and a WebGPU device the shaders also run."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from fix6_shaders import RUNS

ROOT = Path(__file__).resolve().parents[2]
CLEVER = Path(os.environ.get("CLEVER", ROOT / ".lake/build/bin/clever"))
NAGA = os.environ.get("NAGA") or shutil.which("naga")
TINT = shutil.which("tint")
SPIRV_VAL = os.environ.get("SPIRV_VAL") or shutil.which("spirv-val")
DENO = shutil.which("deno")
METAL = shutil.which("xcrun") and subprocess.run(
    ["xcrun", "-sdk", "macosx", "-f", "metal"], capture_output=True).returncode == 0
FIXTURE = ROOT / "tests/gpu/wgsl_atomics.clvr"


def run(*args):
    r = subprocess.run([str(a) for a in args], cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, f"{args}\n{r.stdout}{r.stderr}"
    return r.stdout


def wgsl(src, out):
    path, abi = out / f"{src.stem}.wgsl", out / f"{src.stem}.json"
    run(CLEVER, "wgsl", src, "-o", path, "--emit-reflection", abi)
    if NAGA:
        run(NAGA, path)
    elif TINT:
        run(TINT, "--format", "wgsl", path)
    return path, json.loads(abi.read_text())


def refused(out, source, expected):
    src = out / "refused.clvr"
    src.write_text(source)
    r = subprocess.run([CLEVER, "wgsl", src, "-o", out / "refused.wgsl"], capture_output=True, text=True)
    assert r.returncode == 1 and expected in r.stderr, (source, r.stderr)


def text(path, abi):
    code = path.read_text()
    tally, reset = code.split("fn cs_entry_tally(")
    reset = reset[reset.index("@group(0)"):]
    v = "cs_entry_tally_v_"
    for needle in (
        f"@binding(1) var<storage, read_write> {v}counts: array<atomic<u32>>;",
        f"@binding(2) var<storage, read_write> {v}order: array<u32, 64>;",
        f"@binding(3) var<storage, read_write> {v}total: array<atomic<u32>, 4>;",
        f"var<workgroup> {v}bins: array<atomic<u32>, 8>;",
        f"var<workgroup> {v}weights: array<u32, 64>;",
    ):
        assert needle in tally, needle
    for needle in (
        f"atomicStore(&{v}total[1u], 40u);",
        f"atomicLoad(&{v}bins[1u])",
        f"atomicAdd(&{v}counts[min((v_lane + 1000u), (arrayLength(&{v}counts) - 1u))], 1u)",
        f"{v}order[min((atomicAdd(&{v}total[0u], 1u) & 63u), 63u)] = 1u;",
    ):
        assert needle in code, needle
    assert "cs_entry_reset_v_counts: array<u32>;" in reset and "atomic" not in reset, reset
    # WebGPU reads the element count of an unsized buffer from the binding: no hidden buffer
    entries = {e["sourceName"]: e["bindings"] for e in abi["entryPoints"]}
    assert [b["binding"] for b in entries["tally"]] == [0, 1, 2, 3], entries["tally"]
    assert all("lengthIndex" not in b for b in entries["tally"])


def other_targets(out):
    msl, spv = out / "atomics.metal", out / "atomics.spv"
    run(CLEVER, "metal", "--msl", FIXTURE, "-o", msl)
    run(CLEVER, "spirv", FIXTURE, "-o", spv)
    assert "cs_atomic_add(" in msl.read_text() and "atomicLoad" not in msl.read_text()
    if METAL:
        run("xcrun", "-sdk", "macosx", "metal", "-Werror", f"-fmodules-cache-path={out / 'modules'}",
            "-c", msl, "-o", out / "atomics.air")
    if SPIRV_VAL:
        run(SPIRV_VAL, "--target-env", "vulkan1.3", spv)


def device(out, path, abi):
    """The fixture, and the evaluation-order cases that fix6_shaders.py runs on Metal."""
    if not DENO:
        return False
    weights = [(7 * i + 3) % 23 for i in range(64)]
    samples = [w for x in weights for w in (0, 0, 0, 0, x, 0, 0, 0)]
    bins = [sum(w for w in weights if w & 7 == k) for k in range(8)]
    names = {e["sourceName"]: e["name"] for e in abi["entryPoints"]}
    jobs = [{"shader": str(path), "entry": names["tally"],
             "buffers": [samples, [0] * 8 + [9, 5], [0] * 64, [0] * 4]}]
    want = [[samples, [b + 101 for b in bins] + [9, 5 + 64], [1] * 64, [64, 42, bins[1], 0]]]
    for name, source, cases in RUNS:
        if name in ("compound", "order"):
            src = out / f"{name}.clvr"
            src.write_text(source)
            shader, info = wgsl(src, out)
            for before, after in cases:
                jobs.append({"shader": str(shader), "entry": info["entryPoints"][0]["name"], "buffers": before})
                want.append(after)
    (out / "jobs.json").write_text(json.dumps(jobs))
    r = subprocess.run([DENO, "run", "--unstable-webgpu", "--allow-read", ROOT / "tests/gpu/wgsl_run.ts",
                        out / "jobs.json"], capture_output=True, text=True)
    if r.returncode == 2:
        return False
    assert r.returncode == 0, r.stdout + r.stderr
    for job, got, expected in zip(jobs, json.loads(r.stdout), want, strict=True):
        assert got == expected, f"{job['entry']}: want {expected}, got {got}"
    return True


def main():
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        path, abi = wgsl(FIXTURE, out)
        text(path, abi)
        other_targets(out)
        refused(out, "data V(@builtin(position) val p: Float4)\n"
                     "@vertex fun vs(@binding(0) n: &mut Array<U32, 1>): V {\n"
                     "  val i = atomicAdd(n[0u32], 1u32)\n  V(Float4(F32(i)))\n}\n",
                "does not support atomicAdd in a vertex shader")
        refused(out, "@compute fun f(@binding(0) t: Array<Texture2D>, @binding(1) n: &mut Array<U32, 1>) {\n"
                     "  val i = atomicAdd(n[0u32], 1u32)\n}\n", "does not support bindless texture tables")
        ran = device(out, path, abi)
    print(f"WGSL atomics passed. validator={NAGA or TINT or 'unavailable'}, Metal={bool(METAL)}, "
          f"spirv-val={bool(SPIRV_VAL)}, WebGPU run={ran}")


if __name__ == "__main__":
    main()
