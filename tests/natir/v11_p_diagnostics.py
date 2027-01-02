"""Compare all case diagnostics. Pass old and new syntax_smoke executables
as the last two arguments to compare token and AST representations as well.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


def diagnostic(cc, src):
    # check uses the native frontend with no cache. Its --cache flag selects Lean.
    p = subprocess.run([cc, "check", src, "--toolchain", ".", "--jobs", "1"],
                       capture_output=True, timeout=90)
    assert p.returncode in (0, 1), (src, p.returncode, p.stderr[:300])
    return p.returncode, p.stdout, p.stderr


def compare(src):
    before, after = [diagnostic(cc, src) for cc in sys.argv[1:3]]
    assert before == after, (src, before, after)
    return before[0]


if __name__ == "__main__":
    assert len(sys.argv) in (3, 5)
    cases = sorted(p.with_suffix(".clvr") for p in Path("tests/cases").glob("*.err")
                   if p.with_suffix(".clvr").is_file())
    with ThreadPoolExecutor(4) as pool:
        rejected = sum(pool.map(compare, cases))
    print(f"{len(cases)} identical check results ({rejected} rejected by both)")
    if len(sys.argv) == 5:
        sources = sorted(p for d in ["tests", "lib/cleverc/tests"] for p in Path(d).rglob("*.clv*")
                         if p.suffix in (".clvr", ".clvs") and p.is_file() and "out" not in p.parts)
        for i in range(0, len(sources), 30):
            group = sources[i:i+30]
            old, new = [subprocess.check_output([exe, "--repr", *group]) for exe in sys.argv[3:]]
            assert old == new, group
        print(f"{len(sources)} identical syntax representations and parse diagnostics")
