#!/usr/bin/env python3
"""Check wide fills, fill barriers and scalar-consumer F32 packs.

python3 tests/natir/v12_w3_simd.py path/to/cleverc [--orb]
"""
from pathlib import Path
import platform
import re
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CC = Path(sys.argv[1]).resolve()
HERE = {('Darwin', 'arm64'): 'darwin-arm64', ('Linux', 'x86_64'): 'linux-x86_64',
        ('Linux', 'aarch64'): 'linux-arm64'}[platform.system(), platform.machine()]


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, timeout=180)


def tree(width):
    # Each leaf is private. All operations down to the final scalar
    # subtraction(s) are isomorphic. The two-lane case must not overread.
    code = ['  %0 = param i64 #0']

    def value(expr):
        name = f'%{len(code)}'
        code.append(f'  {name} = {expr}')
        return name

    lanes = []
    for i in range(width):
        a, b, c, d = [value(f'load f32 #{4*(k*width+i)} %0') for k in range(4)]
        x = value(f'fsub f32 {a}, {b}')
        y = value(f'fadd f32 {c}, {d}') if width == 2 else c
        lanes.append(value(f'fmul f32 {x}, {y}'))
    while len(lanes) > 1:
        lanes = [value(f'fsub f32 {a}, {b}') for a, b in zip(lanes[::2], lanes[1::2])]
    return f'fun @tree{width}(i64): f32 noinline {{\nb0:\n' + '\n'.join(code) + f'\n  ret {lanes[0]}\n}}\n'


def fills(name, between):
    return f"""
fun @{name}(i64): i64 noinline {{
slot #0 size 65536
b0:
  %0 = param i64 #0
  %1 = slotaddr i64 #0
  %2 = const i64 #65536
  %3 = const i64 #0
  %4 = call i64 @__rt_memset %1, %3, %2
  %7 = icmp i1 eq %0, %3
  cbr %7, b1, b2
b1:
  %8 = load i64 #8 %1
  ret %8
b2:
  {between}
  %5 = call i64 @__rt_memset %1, %3, %2
  %6 = load i64 %1
  ret %6
}}
"""


def program():
    # Exercise signed zeros, signaling and quiet payloads, and cancellation.
    # Supply the exceptional encodings as bytes to avoid host FP conversion.
    special = [0x7f801234, 0xffc14321, 0xff800001, 0x7fc22222]
    cases = [[5., 6., 10., 14., 2., 1., 4., 7., 2., 5., 10., 9., 1., 1., 4., 1.],
             [-0., 0., -0., 0.] + [0.] * 4 + [1.] * 8,
             [struct.pack('<I', x) for x in special + special[::-1]] + [1.] * 8,
             [16777216., -1., 16777216., 1.] + [0.] * 4 + [1.] * 4 + [0.] * 4]
    inputs = bytearray()
    code = ['  %0 = gaddr i64 #0', '  %1 = const i64 #1', '  %2 = const i64 #4',
            '  %3 = call i64 @__t_sets', '  %4 = call i64 @clean %1',
            '  %5 = call i64 @dirty %1', '  %6 = or i64 %3, %4', '  %7 = or i64 %6, %5']

    def value(expr):
        name = f'%{len(code)}'
        code.append(f'  {name} = {expr}')
        return name

    for width in [4, 2]:
        for case in cases:
            off = value(f'const i64 #{len(inputs)}')
            for k in range(0, 16, 4):
                for x in case[k:k+width]:
                    inputs += x if isinstance(x, bytes) else struct.pack('<f', x)
            ptr = value(f'add i64 %0, {off}')
            result = value(f'call f32 @tree{width} {ptr}')
            code.append(f'  store {result}, {ptr}')
            value(f'call i64 @__rt_write %1, {ptr}, %2')
    return (f'global mut #0 align 16 hex "{inputs.hex()}"\n' + tree(2) + tree(4)
            + fills('clean', '') + fills('dirty', 'store %0, %1')
            + 'fun @main(i64,i64): i64 noinline {\nb0:\n' + '\n'.join(code) + '\n  ret %7\n}\n')


def body(opt, name):
    return re.search(r'^fun @' + name + r'\(.*?^}', opt, re.M | re.S).group()


with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    d = Path(tmp).relative_to(ROOT)
    nat, rt, ir, exe = [d / n for n in ('nat', 'rt', 'main.natir', 'test')]
    run(CC, 'exe', 'lib/nat/src/main.clvr', '--backend=nat', '-O2', '--toolchain', '.', '-o', nat)
    (ROOT / nat).chmod(0o755)
    (ROOT / rt).write_bytes(b'\n'.join((ROOT / p).read_bytes() for p in [
        'lib/nat/rt/natrt.clvr', 'tests/natir/v9_b_rt_mem.clvr', 'tests/natir/v12_w3_memset.clvr']))
    (ROOT / ir).write_text(program())
    # One differing constant on the odd stream rules out reshuffling
    # the inputs before arithmetic. Both cases include a scalar tail.
    src, mixed = d / 'mix.clvr', d / 'mix.natir'
    kernel = """
export fun expandK(dst: &mut Array<U32, 262>, src: &Array<U32, 131>) {
  for (i in 0u64 until 131u64) {
    val w = src[i]
    val a = (w & 65535u32).truncU16().toU32()
    val b = (w >> 16).truncU16().toU32()
    dst[2 * i] = a *% 17u32
    dst[2 * i + 1] = b *% Ku32
  }
}
"""
    main = """
fun main(io: Io) {
  var src = [0u32; 131]
  var dst = [0u32; 262]
  var bytes = Bytes()
  for (i in 0u64 until 131u64) { src[i] = i.truncU32() *% 2654435761u32 }
  expand17(dst, src)
  for (i in 0u64 until 262u64) { bytes.pushLe32(dst[i]) }
  expand19(dst, src)
  for (i in 0u64 until 262u64) { bytes.pushLe32(dst[i]) }
  io.out.write(bytes)
}
"""
    (ROOT / src).write_text(kernel.replace('K', '17') + kernel.replace('K', '19') + main)
    run(CC, 'natir', src, '-O3', '--toolchain', '.', '-o', mixed)
    expected = b''.join(struct.pack('<II', (w & 65535) * 17, (w >> 16) * factor)
                        for factor in [17, 19] for w in [(i * 2654435761) & 0xffffffff for i in range(131)])
    for target, flags in [('darwin-arm64', []), ('linux-arm64', []),
                          ('linux-x86_64', []), ('linux-x86_64', ['--cpu=v3'])]:
        runner = [] if target == HERE else ['orb'] if '--orb' in sys.argv and target.startswith('linux') else None
        for level in ['-O0', '-O3']:
            opt = run(ROOT / nat, 'compile-ir', ir, '--target', target, *flags, level, '--verify',
                      '--opt', '--all', '--no-rt-cache', '--rt', rt, '-o', exe).decode()
            if level == '-O3':
                memset = body(opt, '__rt_memset')
                assert memset.count('splat v2i64') == 1, memset
                for width in [2, 4]:
                    packed = body(opt, f'tree{width}')
                    assert packed.count('fmul v4f32') == 1, packed
                    assert packed.count('extract f32') == width, packed
                assert body(opt, 'clean').count('call i64 @__rt_memset') == 1, body(opt, 'clean')
                assert body(opt, 'dirty').count('call i64 @__rt_memset') == 2, body(opt, 'dirty')
            if runner is not None:
                (ROOT / exe).chmod(0o755)
                result = run(*runner, ROOT / exe)
                if level == '-O0':
                    gold = result
                    assert len(gold) == 32
                else:
                    assert result == gold, (result.hex(), gold.hex())
        opt = run(ROOT / nat, 'compile-ir', mixed, '--target', target, *flags, '-O3', '--verify',
                  '--opt', '--no-rt-cache', '--rt', rt, '-o', exe).decode()
        for factor, tables in [(17, 2), (19, 4)]:
            name = re.search(rf'^fun @(f\d+_expand{factor})\(', opt, re.M)[1]
            assert body(opt, name).count('vtbl1 ') == tables, body(opt, name)
        if runner is not None:
            (ROOT / exe).chmod(0o755)
            assert run(*runner, ROOT / exe) == expected
        print('pass', target, flags, 'IR and execution' if runner is not None else 'IR')
