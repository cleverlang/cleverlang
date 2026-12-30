#!/usr/bin/env python3
"""The time of the native `clever prove` against Lean's, on the same files.

    tests/prove_native/bench.py [BIN] [--runs N] [--jobs N] [--slow]

Wall and processor time (with that of the solver) of whole commands, the least of N runs, native
and Lean in turn so that both see the same machine. cold: with an empty cache; warm: again with
the cache of that run. Processor time is the one to compare on a machine that does other work.
"""
import math, os, shutil, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
os.chdir(ROOT)
opt = lambda n, d: int(sys.argv[sys.argv.index(n) + 1]) if n in sys.argv else d
BIN = os.path.abspath(next((a for i, a in enumerate(sys.argv) if i and not a.startswith('-') and not sys.argv[i - 1] in ('--runs', '--jobs')), 'lib/cleverc/out/cleverc-nat'))
LEAN = os.path.abspath(os.environ.get('CLEVER_LEAN_BIN') or '.lake/build/bin/clever')
RUNS, JOBS = opt('--runs', 3), opt('--jobs', 6)
TMP = Path('out') / f'prove_bench.{os.getpid()}'


def timed(cmd, env):
    null = os.open(os.devnull, os.O_WRONLY)
    e = {k: v for k, v in os.environ.items() if not k.startswith('CLEVER_')} | env
    t = time.time()
    pid = os.posix_spawn(cmd[0], cmd, e, file_actions=[(os.POSIX_SPAWN_DUP2, null, 1), (os.POSIX_SPAWN_DUP2, null, 2)])
    _, status, use = os.wait4(pid, 0)
    t = time.time() - t
    os.close(null)
    code = os.waitstatus_to_exitcode(status)
    if code not in (0, 4):
        sys.exit(f'exit {code}: {" ".join(cmd)}')
    return t, use.ru_utime + use.ru_stime


def main():
    TMP.mkdir(parents=True)
    shutil.copytree('lib/isa', TMP / 'isa')
    (TMP / 'average.clvr').write_text('''fun average(a: U32, b: U32): U32 = a + (b - a) / 2
law average_between(a: U32, b: U32):
  a > b || (a <= average(a, b) && average(a, b) <= b)
  proof by bv
''')
    files = [('average.clvr (README)', TMP / 'average.clvr'), ('isa/bits.clvr', 'lib/isa/src/bits.clvr'),
             ('isa/arm64.clvr', 'lib/isa/src/arm64.clvr'), ('isa/x64.clvr', 'lib/isa/src/x64.clvr'),
             ('isa/x64_oracle_laws.clvr', 'lib/isa/src/x64_oracle_laws.clvr'), ('weave/cpc2_laws.clvr', 'lib/weave/src/cpc2_laws.clvr'),
             ('package lib/isa', TMP / 'isa')]
    if '--slow' in sys.argv:
        files.append(('kernel/aggregates.clvr', 'tests/kernel/aggregates.clvr'))
    rows = []
    for name, f in files:
        best = {}
        for run in range(1 if 'aggregates' in name else RUNS):
            for who in ('native', 'lean'):
                cache = ROOT / TMP / f'cache_{who}'
                shutil.rmtree(cache, ignore_errors=True)
                out = [] if Path(f).is_dir() else ['-o', str(TMP / f'{who}.json')]
                if who == 'native':
                    cmd, env = [BIN, 'prove', str(f), '--jobs', str(JOBS), *out], {'CLEVER_ENGINE': 'nat', 'CLEVER_CACHE': str(cache)}
                else:
                    cmd, env = [LEAN, 'prove', str(f), *out], {'CLEVER_PROVE_JOBS': str(JOBS), 'CLEVER_CACHE': str(cache)}
                for state in ('cold', 'warm'):
                    t = timed(cmd, env)
                    old = best.get((who, state), t)
                    best[who, state] = tuple(map(min, t, old))
        if not Path(f).is_dir() and (TMP / 'native.json').read_bytes() != (TMP / 'lean.json').read_bytes():
            sys.exit(f'{name}: the manifests differ')
        rows.append((name, best))
        line = f'{name:26}'
        for state in ('cold', 'warm'):
            n, l = best['native', state], best['lean', state]
            line += f' | {state} wall {n[0]:6.3f} {l[0]:7.3f} s {l[0] / n[0]:5.1f}x  cpu {n[1]:6.3f} {l[1]:7.3f} s {l[1] / n[1]:5.1f}x'
        print(line, flush=True)
    for state in ('cold', 'warm'):
        for i, what in enumerate(('wall', 'cpu')):
            m = math.exp(sum(math.log(b['lean', state][i] / b['native', state][i]) for _, b in rows) / len(rows))
            print(f'geometric mean, {state} {what}: {m:.2f}x')
    print(f'load average {os.getloadavg()[0]:.0f} on {os.cpu_count()} cores, {RUNS} runs, {JOBS} jobs; each pair native, Lean')


try:
    main()
finally:
    shutil.rmtree(TMP, ignore_errors=True)
