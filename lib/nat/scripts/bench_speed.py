#!/usr/bin/env python3
"""From lib/nat: python3 scripts/bench_speed.py out/before --baseline
or python3 scripts/bench_speed.py out/nat-core. Times include CLI startup and I/O."""
import argparse
import itertools
import json
import os
from pathlib import Path
import resource
import subprocess
import time

def workload(path, count, steps):
    lines = []
    x = 37
    for f in range(count):
        lines += [f'fun @mix{f}(i64): i64 noinline {{', 'b0:', '%0 = param i64 #0']
        v = 0
        for j in range(steps):
            c = (j * 19 + (f % 4) * 23 + 3) | 1
            lines += [f'%{v+1} = const i64 #{c}', f'%{v+2} = mul i64 %{v}, %{v+1}',
                      f'%{v+3} = xor i64 %{v+2}, %{v+1}']
            x = (x * c ^ c) % (1 << 64)
            v += 3
        lines += [f'ret %{v}', '}']
    lines += ['fun @main(): i64 {', 'b0:', '%0 = const i64 #37']
    for f in range(count):
        lines.append(f'%{f+1} = call i64 @mix{f} %{f}')
    lines += [f'%{count+1} = const i64 #1', f'call @__rt_print_u64 %{count+1}, %{count}',
              f'%{count+2} = const i64 #0', f'ret %{count+2}', '}']
    path.write_text('\n'.join(lines) + '\n')
    return f'{x}\n'.encode()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('binary')
    p.add_argument('--baseline', action='store_true')
    p.add_argument('--runs', type=int, default=3)
    args = p.parse_args()
    root = Path('out/speed')
    root.mkdir(parents=True, exist_ok=True)
    exe = root / 'app'
    env = dict(os.environ, NAT_CORE=os.path.abspath(args.binary), NAT_RT_CACHE='' if args.baseline else str(root))
    def cpu_ms():
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return 1000 * (usage.ru_utime + usage.ru_stime)

    def run(*cmd):
        cpu = cpu_ms()
        start = time.perf_counter_ns()
        log = subprocess.check_output(['bin/clever-nat', *map(str, cmd), '--time'], env=env)
        return (time.perf_counter_ns() - start) / 1e6, log.decode(), round(cpu_ms() - cpu, 3)
    if args.runs < 1:
        p.error("--runs must be positive")
    for path in sorted([*Path('bench/kernels').glob('*.clvr'), *Path('tests/e2e').glob('*.clvr')]):
        for opt in range(3):
            samples = [run('build', path, '-o', exe, f'-O{opt}') for _ in range(args.runs)]
            print(json.dumps([path.stem, opt, 'source', [s[0] for s in samples], samples[-1][1], [s[2] for s in samples]]), flush=True)
    empty = root / 'empty.natir'
    empty.write_text('')
    blob = root / 'rt.natobj'
    for opt in range(3):
        flag = f'-O{opt}'
        if args.baseline:
            run('precompile-rt', empty, flag, '-o', blob)
        for name, count, steps in [('small', 2, 3), ('medium', 64, 24), ('large', 16, 330)]:
            path = root / (name + '.natir')
            want = workload(path, count, steps)
            modes = itertools.product(['auto', 'linear', 'graph'], [False] if args.baseline else [False, True])
            for ra, icf in modes:
                for cached in [False, True]:
                    cmd = ['compile-ir', path, flag, '-o', exe]
                    if args.baseline:
                        if cached:
                            if ra != 'auto':
                                continue  # old link-cached ignores allocator switches
                            cmd[0] = 'link-cached'
                            cmd += ['--cached', blob]
                        elif ra == 'linear': cmd += ['--linear-scan']
                        elif ra == 'graph': cmd += ['--ls-vregs','4294967295']
                    else:
                        cmd += ['--regalloc='+ra, '--icf' if icf else '--no-icf']
                        cmd += ['--rt-cache', root] if cached else ['--no-rt-cache']
                    # Give each distinct Mach-O a fresh inode. Darwin can retain
                    # the prior executable's code signature on in-place overwrite.
                    exe.unlink(missing_ok=True)
                    first = run(*cmd)
                    samples = [run(*cmd) for _ in range(args.runs)]
                    assert subprocess.check_output([exe]) == want, cmd
                    print(json.dumps([name, opt, ra, icf, cached, [s[0] for s in samples], samples[-1][1], first[0], [s[2] for s in samples]]), flush=True)

if __name__ == '__main__':
    main()
