"""Paired cold builds on Darwin. Usage: python3 tests/natir/v11_p_bench.py BASE CANDIDATE PY_MAIN"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def measure(exe, source, level, jobs, work, label, warm):
    root = Path.cwd()
    rt = work / label
    if not warm:
        assert not rt.exists()
    tag = f"{label}-{'warm' if warm else 'cold'}"
    output = work / "image"
    cmd = ["/usr/bin/time", "-l", exe, "exe", source.relative_to("/"), "-o",
           output.relative_to("/"), "--backend=nat", level, "--toolchain", root.relative_to("/"),
           "--time", "--jobs", str(jobs), "--cache", "", "--rt-cache", rt.relative_to("/")]
    proc = subprocess.run(cmd, cwd="/", capture_output=True, text=True)
    log = proc.stderr
    (work / f"{tag}.log").write_text(log)
    assert proc.returncode == 0 and 'hits=0 ' in log, log
    assert ('nat_runtime (cached)' if warm else 'nat_runtime (built)') in log, log
    phases = dict(re.findall(r'\[time\] (\S+) ([\d.]+) ms', log))
    stats = [re.search(r'([\d.]+) +' + key, log)[1]
             for key in ['real', 'instructions retired', 'maximum resident set size']]
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    print(tag, *stats, *(phases[k] for k in ['parse+resolve', 'elab', 'lower', 'nat_build',
                                           'flow_opt', 'flow_linear']), digest, flush=True)
    output.unlink()
    return digest


if __name__ == "__main__":
    base, candidate, py = [Path(a).resolve() for a in sys.argv[1:]]
    self_source = Path("lib/cleverc/src/main.clvr").resolve()
    Path("out/v11_p").mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir="out/v11_p", prefix="bench-")).resolve()
    print(work, flush=True)
    print("run wall_s instructions peak_rss_B parse_ms elab_ms lower_ms nat_build_ms flow_opt_ms linear_ms sha256")
    seen = {}
    for i, (source, level, jobs) in enumerate([
            (self_source, "-O2", 1), (self_source, "--dev", 1),
            (self_source, "-O2", 18), (self_source, "--dev", 18), (py, "-O3", 4)]):
        pair = [("base", base), ("p", candidate)]
        if i % 2:
            pair.reverse()
        for warm in [False, True]:
            for name, compiler in pair:
                digest = measure(compiler, source, level, jobs, work, f"{name}{level}-j{jobs}", warm)
                assert digest == seen.setdefault(level, digest), (level, jobs, name, warm)
            pair.reverse()
