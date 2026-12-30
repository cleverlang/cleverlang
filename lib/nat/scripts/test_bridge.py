#!/usr/bin/env python3
"""Bridge tests: every tests/bridge/NAME.natir is compiled with `clever-nat compile-ir` (the runtime
rt/natrt.clvr is linked automatically) and run; stdout must equal NAME.expect.
  a64: -O2, -O0 and -O2 --long-branches (every conditional branch relaxed), run natively
  linux-arm64: -O2 static ELF, run in an arm64 container
  x64: -O2 static ELF, run in an amd64 container (docker --platform linux/amd64)
Optional per test: NAME.args (command-line arguments), NAME.ulp (float lines `f64:0x..` may differ
by up to that many units in the last place), NAME.env (`KEY=VALUE` lines added to the environment).
--flags "..." adds compile-ir flags to every build (e.g. --flags=--linear-scan: every function through
the linear-scan register allocator).
Usage: test_bridge.py [--target a64|x64|linux-arm64|all] [--flags F] [NAME ...]"""
import os, sys, subprocess, argparse, glob, shlex, struct, tempfile

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument('--target', choices=['a64','x64','linux-arm64','all'], default='all')
ap.add_argument('--flags', default='')
ap.add_argument('only', nargs='*')
args = ap.parse_args()
extra = shlex.split(args.flags)
nat = os.path.join(here, 'bin/clever-nat')
work = tempfile.mkdtemp(prefix='natbridge-')
# generated tests (scripts/gen_bridge.py) live in the work directory
gen = os.path.join(work, 'gen'); os.makedirs(gen)
subprocess.run([sys.executable, os.path.join(here, 'scripts/gen_bridge.py'), gen], check=True)
src = {}
for d in (os.path.join(here, 'tests/bridge'), gen):
    for p in glob.glob(os.path.join(d, '*.natir')): src[os.path.basename(p)[:-6]] = d
tests = sorted(src)
if args.only: tests = [t for t in tests if t in args.only]

def rd(name, ext):
    p = os.path.join(src[name], name + ext)
    return open(p).read() if os.path.exists(p) else None

def fbits(tok):
    return int(tok.split('0x')[1], 16)

def ordered(b):  # IEEE bits -> monotonic integer
    return b if b < (1 << 63) else -(b - (1 << 63))

def same(out, want, ulp):
    if out == want: return True
    if ulp is None: return False
    a, b = out.split('\n'), want.split('\n')
    if len(a) != len(b): return False
    for x, y in zip(a, b):
        if x == y: continue
        if not (x.startswith('f64:0x') and y.startswith('f64:0x')): return False
        if abs(ordered(fbits(x)) - ordered(fbits(y))) > ulp: return False
    return True

def env_of(name):
    e = dict(os.environ)
    extra = rd(name, '.env')
    if extra:
        for l in extra.split('\n'):
            if '=' in l: k, v = l.split('=', 1); e[k] = v
    return e

results = []
def record(name, mode, ok, msg=''):
    results.append((name, mode, ok))
    print('%-5s %-14s %-12s %s' % ('PASS' if ok else 'FAIL', name, mode, msg))

if args.target in ('a64', 'all'):
    for name in tests:
        want = rd(name, '.expect')
        ulp = rd(name, '.ulp'); ulp = int(ulp) if ulp else None
        argv = shlex.split(rd(name, '.args') or '')
        for mode, flags in (('a64 -O2', ['-O2']), ('a64 -O0', ['-O0']), ('a64 long-br', ['-O2', '--long-branches'])):
            exe = os.path.join(work, name + '_' + mode.replace(' ', '_'))
            r = subprocess.run([nat, 'compile-ir', os.path.join(src[name], name + '.natir'), '-o', exe] + flags + extra,
                               capture_output=True, text=True)
            if r.returncode != 0:
                record(name, mode, False, 'compile: ' + (r.stderr or r.stdout).strip()[:200]); continue
            p = subprocess.run([exe] + argv, capture_output=True, text=True, env=env_of(name), cwd=work, timeout=600)
            ok = same(p.stdout, want, ulp)
            record(name, mode, ok, '' if ok else 'output differs (exit %d)' % p.returncode)
            if not ok:
                open(exe + '.out', 'w').write(p.stdout)

for target, platform in [('x64', 'linux/amd64'), ('linux-arm64', 'linux/arm64')]:
    if args.target not in (target, 'all'): continue
    xdir = os.path.join(work, target); os.makedirs(xdir, exist_ok=True)
    script = os.path.join(xdir, 'run.sh')
    built = []
    with open(script, 'w') as fh:
        fh.write('cd /w\n')
        for name in tests:
            exe = os.path.join(xdir, name)
            r = subprocess.run([nat, 'compile-ir', os.path.join(src[name], name + '.natir'), '-o', exe, '--target', target] + extra,
                               capture_output=True, text=True)
            if r.returncode != 0:
                record(name, target + ' -O2', False, 'compile: ' + (r.stderr or r.stdout).strip()[:200]); continue
            built.append(name)
            envs = ' '.join(shlex.quote(l) for l in (rd(name, '.env') or '').split('\n') if '=' in l)
            fh.write('%s ./%s %s > %s.out 2>/dev/null\n' % (('env ' + envs) if envs else '', name,
                     ' '.join(shlex.quote(a) for a in shlex.split(rd(name, '.args') or '')), name))
    subprocess.run(['docker', 'run', '--rm', '--platform', platform, '-v', xdir + ':/w', 'alpine:3.20', 'sh', '/w/run.sh'],
                   check=True, capture_output=True, timeout=1800)
    for name in built:
        want = rd(name, '.expect')
        ulp = rd(name, '.ulp'); ulp = int(ulp) if ulp else None
        op = os.path.join(xdir, name + '.out')
        out = open(op).read() if os.path.exists(op) else ''
        record(name, target + ' -O2', same(out, want, ulp))

npass = sum(1 for r in results if r[2])
print('bridge tests: %d / %d pass' % (npass, len(results)))
sys.exit(0 if npass == len(results) else 1)
