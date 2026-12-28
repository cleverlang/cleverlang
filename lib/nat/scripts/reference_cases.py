#!/usr/bin/env python3
"""Run the repository frontend's full NatIR call harness through this worktree's native backend."""
import concurrent.futures
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parents[1]
root = here.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(root / 'tools'))
from difftest import parse_expect_lines

clever = os.environ.get('CLEVER', root / '.lake/build/bin/clever')
nat = here / 'bin/clever-nat'
env = dict(os.environ, CLEVER_NAT=str(nat))

def test(name, args):
    cases = Path(args.cases)
    target = 'darwin-arm64' if args.target == 'a64' else 'linux-x86_64'
    with tempfile.TemporaryDirectory(dir=here / 'out') as d:
        w = Path(d)
        src = cases / (name + '.clvr')
        calls = []
        for suffix in ('.expect', '.native.expect'):
            f = cases / (name + suffix)
            if f.exists():
                text = f.read_text()
                # Raw invalid host bytes have no representation in the typed NatIR
                # call table. These cases explicitly target the C and Wasm ABI.
                if 'C and wasm only' in text:
                    print('C/Wasm ABI fixture', f, flush=True)
                else:
                    calls += parse_expect_lines(text.splitlines())
        rows = w / 'calls'
        rows.write_text(''.join(' '.join([fn, *params]) + '\n' for fn, params, _ in calls))
        exe = w / 'app'
        cmd = [clever, 'c', src, '--natir', '--calls', rows, '--exe', '--platform', target, '-o', exe]
        if args.via_ir:
            cmd = [clever, 'c', src, '--natir', '--calls', rows, '--platform', target, '-o', w/'app.natir']
        if not calls:
            # Declaration-only fixtures (e.g. generated helpers) have no executable entry.
            cmd = [clever, 'c', src, '--natir', '-o', w/'lib.natir']
        r = subprocess.run(cmd, env=env, capture_output=True, timeout=600)
        if args.via_ir and calls and not r.returncode:
            r = subprocess.run([nat, 'compile-ir', w/'app.natir', '--target', target, '-o', exe,
                                '--regalloc=' + args.regalloc, '--verify'],
                               env=env, capture_output=True, timeout=600)
        if not calls and not r.returncode:
            r = subprocess.run([nat, 'precompile-rt', w/'lib.natir', '--target', target, '-o', w/'lib.nco'],
                               env=env, capture_output=True, timeout=600)
        if r.returncode:
            return 'CFAIL', name, len(calls), (r.stderr or r.stdout).decode(errors='replace')[:300].strip()
        if args.target == 'x64' and calls:
            (w / 'run').write_text(''.join(f'/w/app {i} > /w/{i}; echo $? > /w/{i}.rc\n' for i in range(len(calls))))
            subprocess.run(['docker','run','--rm','--platform','linux/amd64','-v',f'{w}:/w','alpine:3.20','sh','/w/run'],
                           check=True, capture_output=True, timeout=1200)
        errors = []
        for i, (fn, params, want) in enumerate(calls):
            if args.target == 'a64':
                r = subprocess.run([exe, str(i)], cwd=w, capture_output=True, timeout=120)
                result, rc = r.stdout, r.returncode
            else:
                result, rc = (w / str(i)).read_bytes(), int((w / f'{i}.rc').read_text())
            got = result.decode(errors='replace').rstrip('\n')
            if got != want or (rc != 0 and not want.startswith('trap:')):
                errors.append(f'{fn} row {i} exit {rc} got {got[:80]!r} want {want[:80]!r}')
        if errors:
            return 'FAIL', name, len(calls), f'{len(errors)} mismatches, first {errors[0]}'
        return 'PASS', name, len(calls), ''


def run_reference(args, names):
    if not names:
        sys.exit('No fixtures selected')
    passed = ncalls = 0
    lines = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for status, name, count, msg in pool.map(lambda n: test(n, args), names):
            lines.append(f'{status} {name} {count} {msg}'.rstrip())
            print(lines[-1], flush=True)
            if status == 'PASS':
                passed += 1
                ncalls += count
    lines.append(f'{args.target} {passed} / {len(names)} fixtures, {ncalls} calls in passing fixtures')
    print(lines[-1])
    if args.out:
        Path(args.out).write_text('\n'.join(lines) + '\n')
    return int(passed != len(names))
