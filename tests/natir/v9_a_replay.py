#!/usr/bin/env python3
"""Build a test-only cleverc that fails exe on any final-byte replay error.

Usage: python3 tests/natir/v9_a_replay.py BOOTSTRAP OUTPUT
Use the resulting compiler with exe --backend=nat and a fresh --rt-cache.
The hook exists only in the temporary source tree, including its imports.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def build(bootstrap, output):
    base = Path(os.path.commonpath([ROOT, output.parent, Path(tempfile.gettempdir()).resolve()]))
    with tempfile.TemporaryDirectory() as d:
        cc = Path(d).resolve() / "cleverc"
        shutil.copytree(ROOT / "lib/cleverc/src", cc / "src")
        manifest = (ROOT / "lib/cleverc/clever.toml").read_text()
        nat = os.path.relpath(ROOT / "lib/nat/src", cc)
        (cc / "clever.toml").write_text(manifest.replace("../nat/src", nat))
        hook = cc / "src/flow/nat_inproc.clvr"
        source = hook.read_text()
        for marker, replacement in [
            ("import nat.{DevMap", "import nat.{R_VERIFY,natWeaveImage,DevMap"),
            ("  if (!buildModuleJobs", "  m.regs[R_VERIFY] = 1u64\n  if (!buildModuleJobs"),
            ("  if (blob.len != 0 && !ncMerge", "  val app = o.share()\n  if (blob.len != 0 && !ncMerge"),
            ("  t.link = c.now()-t3", """  var lib = rt.module.share()
  if (!natWeaveImage(m,app,o,image,lib,rt.source,blob,errs)) {
    return Err("final-byte replay failed\\n${String(errs)}")
  }
  t.link = c.now()-t3"""),
        ]:
            if source.count(marker) != 1:
                raise RuntimeError(f"missing or ambiguous hook {marker}")
            source = source.replace(marker, replacement)
        hook.write_text(source)
        subprocess.run([bootstrap, "exe", (cc / "src/main.clvr").relative_to(base),
                        "--toolchain", ROOT.relative_to(base), "--backend=nat", "-O2",
                        "--jobs", "8", "-o", output.relative_to(base)], cwd=base, check=True)


if __name__ == "__main__":
    build(*[Path(arg).resolve() for arg in sys.argv[1:]])
