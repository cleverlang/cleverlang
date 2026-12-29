#!/usr/bin/env python3
"""One differential case on a direct backend (scripts/run_cases_direct.sh): compile CASE.clvr
with `cleverc js` or `cleverc wasm --direct`, run every `>>> fn args` call of CASE.expect in
one Node process (a fresh instance per call) and compare stdout byte for byte with the Lean
reference's expected output. Prints `PASS name (n calls)`, `FAIL name (k/n wrong) first..`
or `CFAIL name: reason`.
    direct_case.py TARGET CASE.clvr OUTDIR"""
import os, subprocess, sys
target, src, outdir = sys.argv[1], sys.argv[2], sys.argv[3]
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
name = os.path.basename(src)[:-5]
exp = src[:-5] + '.expect'
work = os.path.realpath(os.path.join(outdir, name))
os.makedirs(work, exist_ok=True)
prog = os.path.join(work, 'prog.mjs' if target == 'js' else 'prog.wasm')
cmd = [os.path.join(here, 'bin', 'cleverc')] + (['js'] if target == 'js' else ['wasm', '--direct']) + [src, '-o', prog]
try:
    r = subprocess.run(cmd, capture_output=True, timeout=120)
except subprocess.TimeoutExpired:
    print('CFAIL %s: compile timeout' % name); sys.exit(0)
log = (r.stdout + r.stderr).decode('latin1')
if r.returncode != 0:
    first = next((l for l in log.splitlines() if l.strip()), '?')
    print('CFAIL %s: %s' % (name, first.split('/tests/cases/')[-1][:150])); sys.exit(0)
warn = next((l for l in log.splitlines() if 'not lowered' in l), '')
calls, exps = [], []
cur = None
for line in open(exp, 'rb').read().decode('latin1').split('\n'):
    if line.startswith('>>> '):
        calls.append(line[4:]); exps.append([]); cur = exps[-1]
    elif cur is not None:
        cur.append(line)
exps = ['\n'.join(e) for e in exps]
with open(os.path.join(work, 'calls.txt'), 'w', encoding='latin1') as f:
    for c in calls: f.write(c + '\n')
runner = prog if target == 'js' else prog + '.mjs'
try:
    r = subprocess.run(['node', '--stack-size=4000', runner, '--batch', os.path.join(work, 'calls.txt')], capture_output=True, timeout=120)
except subprocess.TimeoutExpired:
    print('FAIL %s (timeout)' % name); sys.exit(0)
outs = r.stdout.decode('latin1').split('\n\x00\n')
bad = 0; first = ''
for i, c in enumerate(calls):
    got = outs[i] + '\n' if i < len(outs) else '<no output: %s>' % r.stderr.decode('latin1')[-200:].replace('\n', ' ')
    want = exps[i]
    # an expect block ends before the next `>>>`: its text is the lines, newline-terminated
    if got.rstrip('\n') == want.rstrip('\n'): continue
    if want.startswith('~ulp'): pass
    bad += 1
    if bad == 1: first = '%s => got [%s] want [%s]' % (c, got[:80].replace('\n', '|'), want[:80].replace('\n', '|'))
if bad == 0:
    print('PASS %s (%d calls)' % (name, len(calls)))
else:
    print('FAIL %s (%d/%d wrong) %s%s' % (name, bad, len(calls), first, ('  [' + warn.split('first: ')[-1][:100] + ']') if warn else ''))
