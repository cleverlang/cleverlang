#!/usr/bin/env python3
"""Differential test of clever-nat against tests/cases/*.expect (the reference interpreter's
outputs). Every case NAME.clvr with NAME.expect is compiled with `clever-nat build --harness`
(zero clang); every `>>> fn args` call is run as `./prog fn args` and its stdout compared byte
for byte with the expected block (trap reasons included).
  PASS   every call identical
  FAIL   compiled, some call differs
  CFAIL  not compiled (unsupported feature or compiler error)
Use --frontend clever for the full language through the reference compiler's NatIR
call harness. --via-ir then writes the module and runs compile-ir --verify explicitly.
Usage: run_cases.py [--target a64|x64] [--cases DIR] [--jobs N] [--out RECEIPT]"""
import os, sys, subprocess, concurrent.futures as cf, argparse, shlex, tempfile, shutil

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument('--cases', default=os.path.abspath(os.path.join(here, '../../tests/cases')))
ap.add_argument('--frontend', choices=('standalone', 'clever'), default='standalone')
ap.add_argument('--regalloc', choices=('auto', 'linear', 'graph'), default='auto')
ap.add_argument('--jobs', type=int, default=12)
ap.add_argument('--target', choices=('a64', 'x64'), default='a64')
ap.add_argument('--out', default=None)
ap.add_argument('--via-ir', action='store_true', help='emit-ir --harness, then compile-ir (the NatIR round trip)')
ap.add_argument('only', nargs='*')
args = ap.parse_args()

def parse_expect(path):
    calls = []
    cur = None
    for line in open(path, encoding='utf-8', errors='replace').read().split('\n'):
        if line.startswith('>>> '):
            if cur: calls.append(cur)
            cur = [line[4:], []]
        elif cur is not None:
            cur[1].append(line)
    if cur: calls.append(cur)
    res = []
    for c, out in calls:
        while out and out[-1] == '': out.pop()
        res.append((c, '\n'.join(out)))
    return res

names = sorted(f[:-7] for f in os.listdir(args.cases) if f.endswith('.expect') and not f.endswith('.native.expect')
               and not f.startswith('err_') and os.path.exists(os.path.join(args.cases, f[:-7] + '.clvr')))
if args.only: names = [n for n in names if n in args.only]
if args.regalloc != 'auto' and not (args.frontend == 'clever' and args.via_ir):
    ap.error('--regalloc requires --frontend clever --via-ir')
if args.frontend == 'clever':
    from reference_cases import run_reference
    sys.exit(run_reference(args, names))

work = tempfile.mkdtemp(prefix='natcases-')

def run_case(name):
    src = os.path.join(args.cases, name + '.clvr')
    exp = os.path.join(args.cases, name + '.expect')
    calls = parse_expect(exp)
    if not calls: return name, 'SKIP', 'no calls', 0
    prog = os.path.join(work, name)
    if args.via_ir:
        nir = prog + '.natir'
        r = subprocess.run([os.path.join(here, 'bin/clever-nat'), 'emit-ir', src, '-o', nir, '--harness'],
                           capture_output=True, text=True, timeout=300)
        if r.returncode == 0:
            r = subprocess.run([os.path.join(here, 'bin/clever-nat'), 'compile-ir', nir, '-o', prog, '--target', args.target],
                               capture_output=True, text=True, timeout=300)
    else:
        r = subprocess.run([os.path.join(here, 'bin/clever-nat'), 'build', src, '-o', prog, '--harness', '--target', args.target],
                           capture_output=True, text=True, timeout=300)
    if r.returncode != 0 or not os.path.exists(prog):
        msg = (r.stderr or r.stdout).strip().split('\n')[0][:150]
        return name, 'CFAIL', msg, len(calls)
    if args.target == 'x64':
        # all calls of the case in one container: outputs separated by a marker line
        script = os.path.join(work, name + '.sh')
        with open(script, 'w') as fh:
            for call, want in calls:
                fh.write('%s %s\necho "@@@END@@@"\n' % (prog, ' '.join(shlex.quote(a) for a in shlex.split(call))))
        try:
            p = subprocess.run(['docker', 'run', '--rm', '--platform', 'linux/amd64', '-v', work + ':' + work, 'alpine:3.20', 'sh', script],
                               capture_output=True, timeout=1200)
            outs = p.stdout.decode('utf-8', 'replace').split('@@@END@@@\n')
        except subprocess.TimeoutExpired:
            outs = []
        for k, (call, want) in enumerate(calls):
            got = outs[k].rstrip('\n') if k < len(outs) else '<missing>'
            if got != want:
                return name, 'FAIL', '%s: got %r want %r' % (call[:60], got[:80], want[:80]), len(calls)
        return name, 'PASS', '', len(calls)
    for call, want in calls:
        if '~ulp' in want:
            return name, 'FAIL', 'float formatting (~ulp) not supported', len(calls)
        try:
            cmd = [prog] + shlex.split(call)
            if args.target == 'x64':
                cmd = ['docker', 'run', '--rm', '--platform', 'linux/amd64', '-v', work + ':' + work, 'alpine:3.20'] + cmd
            p = subprocess.run(cmd, capture_output=True, timeout=60)
            got = p.stdout.decode('utf-8', 'replace').rstrip('\n')
        except subprocess.TimeoutExpired:
            got = '<timeout>'
        except Exception as e:
            got = '<error %s>' % e
        if got != want:
            return name, 'FAIL', '%s: got %r want %r' % (call[:60], got[:80], want[:80]), len(calls)
    return name, 'PASS', '', len(calls)

results = []
with cf.ThreadPoolExecutor(args.jobs) as ex:
    for res in ex.map(run_case, names):
        results.append(res)
cnt = {}
calls_pass = 0
lines = []
for name, st, msg, nc in results:
    cnt[st] = cnt.get(st, 0) + 1
    if st == 'PASS': calls_pass += nc
    lines.append('%-6s %s %s' % (st, name, msg))
summary = 'clever-nat (%s%s) differential cases: PASS %d / %d  (FAIL %d, CFAIL %d, SKIP %d); %d calls identical in passing cases' % (
    args.target, ', via NatIR text' if args.via_ir else '', cnt.get('PASS', 0), len(results), cnt.get('FAIL', 0), cnt.get('CFAIL', 0), cnt.get('SKIP', 0), calls_pass)
text = '\n'.join(lines) + '\n' + summary + '\n'
if args.out: open(args.out, 'w').write(text)
print(text)
shutil.rmtree(work, ignore_errors=True)
