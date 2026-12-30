#!/usr/bin/env python3
"""clever-nat vs clang -O0 / -O2 / -O3 on the same algorithms (bench/kernels/NAME.clvr and its C
twin NAME.c). Fair-play rules:
  * the C twins are compiled with -ffp-contract=off (Clever's float semantics forbid fusing
    a*b+c; clang's default would fuse and change results), nothing else (no -ffast-math, no
    -march flags);
  * every binary's stdout must be byte-identical to every other's before anything is timed;
  * ROUNDS interleaved rounds: in each round every (kernel, compiler) pair runs once, in an
    order rotated per round; we report the median and the minimum wall time;
  * the compile-time race times each toolchain from source to a runnable native executable.
Writes bench/results/shootout.md (and .json)."""
import os, subprocess, sys, time, json, statistics, shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KD = os.path.join(ROOT, 'bench', 'kernels')
OUT = os.path.join(ROOT, 'out', 'shootout')
RES = os.path.join(ROOT, 'bench', 'results')
ROUNDS = int(os.environ.get('ROUNDS', '5'))
KERNELS = os.environ.get('KERNELS', 'vec bytes field chacha sha256 control matmul').split()
NAT = os.path.join(ROOT, 'bin', 'clever-nat')
CLEVER = os.environ.get('CLEVER', os.path.join(ROOT, '../../.lake/build/bin/clever'))
CLEVERC = os.environ.get('CLEVERC', os.path.join(ROOT, '../cleverc/bin/cleverc'))
os.makedirs(OUT, exist_ok=True)
os.makedirs(RES, exist_ok=True)
env = dict(os.environ)
env['PATH'] = env.get('PATH', '') + ':' + os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.0/bin')

COMPILERS = ['clang -O0', 'clang -O2', 'clang -O3', 'clever-nat']

def build(kernel, comp):
    exe = os.path.join(OUT, '%s_%s' % (kernel, comp.replace(' ', '').replace('-', '')))
    if comp.startswith('clang'):
        lvl = comp.split()[1]
        cmd = ['clang', lvl, '-ffp-contract=off', '-o', exe, os.path.join(KD, kernel + '.c')]
    else:
        cmd = [NAT, 'build', os.path.join(KD, kernel + '.clvr'), '-o', exe]
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.exit('build failed: %s %s\n%s' % (kernel, comp, r.stderr))
    return exe, dt

def run(exe):
    t0 = time.perf_counter()
    r = subprocess.run([exe], capture_output=True)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.exit('run failed: %s' % exe)
    return r.stdout, dt

exes = {}
outputs = {}
for k in KERNELS:
    for c in COMPILERS:
        exes[(k, c)], _ = build(k, c)
        outputs[(k, c)] = run(exes[(k, c)])[0]
    ref = outputs[(k, 'clang -O3')]
    for c in COMPILERS:
        if outputs[(k, c)] != ref:
            sys.exit('OUTPUT MISMATCH %s %s:\n%r\nvs clang -O3:\n%r' % (k, c, outputs[(k, c)], ref))
    print('identical output on all 4 builds: %-8s %s' % (k, ref.decode().strip().replace('\n', ' ')[:90]), flush=True)

times = {key: [] for key in exes}
pairs = [(k, c) for k in KERNELS for c in COMPILERS]
for r in range(ROUNDS):
    order = pairs[r * 3 % len(pairs):] + pairs[:r * 3 % len(pairs)]
    for key in order:
        out, dt = run(exes[key])
        if out != outputs[key]:
            sys.exit('nondeterministic output %r' % (key,))
        times[key].append(dt)
    print('round %d done' % (r + 1), flush=True)

# compile-time race: source -> runnable native executable
ctimes = {}
CT = ['clever-nat', 'clever c --exe (Lean) + clang -O2', 'cleverc + clang -O2']
def compile_once(k, t):
    exe = os.path.join(OUT, 'ct_%s' % k)
    src = os.path.join(KD, k + '.clvr')
    if t == 'clever-nat':
        cmd = [NAT, 'build', src, '-o', exe]
    elif t.startswith('clever c'):
        cmd = [CLEVER, 'c', src, '--exe', '-o', exe]
    else:
        cmd = [CLEVERC, 'exe', src, '-o', exe]
    e2 = dict(env)
    e2['CFLAGS'] = '-O2'
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True, env=e2, stdin=subprocess.DEVNULL)
    dt = time.perf_counter() - t0
    ok = r.returncode == 0
    if ok:
        o = subprocess.run([exe], capture_output=True).stdout
        ok = o == outputs[(k, 'clang -O3')]
    return dt, ok, (r.stderr or '').strip().split('\n')[0][:120]
cok = {}
for r in range(ROUNDS):
    for k in KERNELS:
        for t in (CT[r % 3:] + CT[:r % 3]):
            dt, ok, msg = compile_once(k, t)
            ctimes.setdefault((k, t), []).append(dt)
            cok[(k, t)] = (ok, msg)
    print('compile round %d done' % (r + 1), flush=True)

def ms(x): return '%.1f' % (x * 1000)
lines = []
lines.append('# clever-nat shootout (%d interleaved rounds, Apple M5 Max)\n' % ROUNDS)
lines.append('Runtime: wall time of the whole process (data generation included), milliseconds, median (min).')
lines.append('Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).\n')
lines.append('| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |')
lines.append('|---|---:|---:|---:|---:|---:|---:|---:|')
summary = {}
for k in KERNELS:
    med = {c: statistics.median(times[(k, c)]) for c in COMPILERS}
    mn = {c: min(times[(k, c)]) for c in COMPILERS}
    summary[k] = {c: {'median': med[c], 'min': mn[c], 'all': times[(k, c)]} for c in COMPILERS}
    row = '| %s | ' % k + ' | '.join('%s (%s)' % (ms(med[c]), ms(mn[c])) for c in COMPILERS)
    row += ' | %.2f | %.2f | %.2f |' % (med['clever-nat'] / med['clang -O3'], med['clever-nat'] / med['clang -O2'], med['clever-nat'] / med['clang -O0'])
    lines.append(row)
lines.append('\nCompile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.\n')
lines.append('| kernel | ' + ' | '.join(CT) + ' |')
lines.append('|---|' + '---:|' * len(CT))
for k in KERNELS:
    cells = []
    for t in CT:
        v = ctimes[(k, t)]
        ok, msg = cok[(k, t)]
        cells.append('%s (%s)%s' % (ms(statistics.median(v)), ms(min(v)), '' if ok else ' FAIL: ' + msg))
    lines.append('| %s | %s |' % (k, ' | '.join(cells)))
text = '\n'.join(lines) + '\n'
open(os.path.join(RES, 'shootout.md'), 'w').write(text)
json.dump({'runtime': {k: summary[k] for k in summary}, 'compile': {'%s|%s' % kt: v for kt, v in ctimes.items()}}, open(os.path.join(RES, 'shootout.json'), 'w'), indent=1)
print(text)
