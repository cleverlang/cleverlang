#!/usr/bin/env python3
"""From lib/nat after scripts/build.sh. Includes execution of both static ELF targets."""
from pathlib import Path
import concurrent.futures
import os
import re
import subprocess
import tempfile

from bench_speed import workload

nat = 'bin/clever-nat'
targets = {'a64': None, 'x64': 'linux/amd64', 'linux-arm64': 'linux/arm64'}
fixture = Path('tests/bridge/icf.natir')
names = ['left', 'right', 'extra', 'addressA', 'addressB', 'otherFlags']

def run(*args, success=True, env=None):
    p = subprocess.run([nat, *args], env=env, capture_output=True, text=True, timeout=180)
    assert (p.returncode == 0) == success, (args, p.stderr)
    return p.stdout if success else p.stderr

def compile_ir(src, out, *flags):
    return run('compile-ir', src, '-o', out, '--stats', '--verify', '--map', *flags)

def linear(stats):
    return int(re.search('functions allocated by linear scan (\\d+)', stats)[1])

def check_threshold(root):
    # AArch64 selects one register per constant, multiply and xor here,
    # plus the incoming parameter. Dropping the last xor leaves exactly 384.
    src = root / 'threshold.natir'
    workload(src, 1, 128)
    full = src.read_text()
    short = full.replace('%384 = xor i64 %383, %382\nret %384', 'ret %383')
    for count, text in [(384, short), (385, full)]:
        src.write_text(text)
        for level in ('-O2', '-O3'):
            stats = compile_ir(src, root / 'threshold', level, '--target', 'a64',
                               '--rt-cache', root / 'cache', '--regalloc=auto')
            assert f'most vregs in a function {count},' in stats, stats
            assert linear(stats) == int(count > 384), stats
    print('384/385 register dispatch at O2 and O3 passed')

def check_cache(root):
    cache = root / 'cache with spaces'
    out = root / 'image'
    def build(i):
        return compile_ir(fixture, root / f'app{i}', '--rt-cache', cache)
    with concurrent.futures.ThreadPoolExecutor(4) as ex:
        logs = list(ex.map(build, range(4)))
    assert any('runtime cache miss' in log for log in logs)
    assert 'runtime cache hit' in build(0)
    assert all((root / f'app{i}').read_bytes() == (root / 'app0').read_bytes() for i in range(4))
    blob, = cache.glob('*.nco')
    good = blob.read_bytes()
    for bad in [good[:64], good[:-1] + bytes([good[-1] ^ 1])]:
        blob.write_bytes(bad)
        assert run('link-cached', fixture, '--cached', blob, '-o', out, success=False)
        assert 'runtime cache miss' in build(1) and blob.read_bytes() == good
    assert 'another target' in run('link-cached', fixture, '--cached', blob, '-o', out, '--target', 'x64', success=False)
    changed = root / 'rt.clvr'
    changed.write_bytes(Path('rt/natrt.clvr').read_bytes() + b'\n')
    env = dict(os.environ, NAT_RT=str(changed))
    assert 'ABI hash mismatch' in run('link-cached', fixture, '--cached', blob, '-o', out, env=env, success=False)
    assert 'runtime cache miss' in run('compile-ir', fixture, '--rt-cache', cache, '--stats', '--verify', '-o', out, env=env)
    assert len(list(cache.glob('*.nco'))) == 2
    assert 'runtime uncached' in compile_ir(fixture, out, '--no-rt-cache')
    assert run('compile-ir', fixture, '--regalloc=typo', '-o', out, success=False)
    assert run('compile-ir', fixture, '--rt-cache', success=False)
    bad_signature = root / 'tuple.natir'
    bad_signature.write_text('fun @pair(i64): (i64, i64)\nfun @pair(i64): (i64, f64)\n')
    assert 'signature of @pair differs' in run('compile-ir', bad_signature, '-o', out, success=False)
    print('cache race, corruption, target, ABI, opt-out and argument checks passed')

def test_target(root, target, platform, large, want, expected):
    d = root / target
    d.mkdir()
    flags = ['--target', target, '--rt-cache', root / 'cache']
    for opt in range(4):
        out = d / f'icf{opt}'
        opts = [*flags, f'-O{opt}']
        log = compile_ir(fixture, out, *opts, '--regalloc=auto')
        symbols = {name: addr for addr, name in re.findall(r'^([0-9a-fA-F]{16}) (\w+)$', log, re.M)}
        assert symbols['left'] == symbols['right'] and len({symbols[n] for n in names}) == len(names) - 1
        assert 'folded functions 1,' in log and (linear(log) > 0) == (opt < 2), log
        separate = compile_ir(fixture, d / f'separate{opt}', *opts, '--no-icf')
        assert 'folded functions 0,' in separate
        for ra in ('linear', 'graph', 'auto'):
            name = f'large{opt}{ra}'
            stats = compile_ir(large, d / name, *opts, '--regalloc=' + ra)
            assert (linear(stats) > 0) == (ra != 'graph') and 'folded functions 4,' in stats, stats
            expected[name] = want
        for name in [f'icf{opt}', f'separate{opt}']:
            expected[name] = fixture.with_suffix('.expect').read_bytes()
    for src in Path('tests/e2e').glob('*.clvr'):
        for opt in range(4):
            name = f'{src.stem}{opt}'
            extra = ['--vectest'] if src.stem == 'vectest' else []
            run('build', src, '-o', d / name, *flags, f'-O{opt}', '--verify', *extra)
            if not platform and opt == 0:
                expected[name] = subprocess.check_output([d / name], timeout=60)
            else:
                expected[name] = expected[src.stem + '0']
    if platform:
        (d / 'run').write_text('set -e\n' + ''.join(f'/w/{n} > /w/{n}.out\n' for n in expected))
        subprocess.run(['docker', 'run', '--rm', '--platform', platform, '-v', f'{d}:/w',
                        'alpine:3.20','sh','/w/run'], check=True, timeout=600)
    else:
        subprocess.run(['codesign','--verify',d/'large2auto'], check=True)
    for name, want in expected.items():
        got = (d / (name+'.out')).read_bytes() if platform else subprocess.check_output([d/name], timeout=60)
        assert got == want, (target, name, got, want)
    print(target, len(expected), 'executables passed')

with tempfile.TemporaryDirectory(dir=Path('out').resolve()) as tmp:
    root = Path(tmp)
    check_cache(root)
    check_threshold(root)
    large = root / 'large.natir'
    want = workload(large, 8, 330)
    expected = {}
    for t, platform in targets.items():
        test_target(root, t, platform, large, want, expected)
