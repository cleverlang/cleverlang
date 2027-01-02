#!/usr/bin/env python3
"""v11_c regression: sparse AArch64 trap blocks, edge-indexed phi copies,
mixed I32/F32 vector loops, and scalar-FP A_FCSEL pattern. Usage:

    python3 tests/natir/v11_c_fpsel_mix.py path/to/cleverc [--orb]

Check Clever and raw NatIR against independent byte references. The optional
--orb also runs Linux x86-64 images under OrbStack on macOS.
"""
from pathlib import Path
import operator
import platform
import random
import re
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CC = Path(sys.argv[1]).resolve()


def run(*args, **kw):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=180, **kw)


SRC = r"""
// (1) Mixed I32 + F32 vector loop: integer loads, bitcast to F32, FP compute,
//     bitcast back, integer stores. The loop is elementwise with one lane type
//     per instruction but uniform 32-bit lane width across the body.
export fun mixLoop(dst: &mut Array<U32, 256>, src: &Array<U32, 256>) {
  for (i in 0u64 until 256) {
    val raw = src[i]
    val f = F32.fromBits(raw)
    val g = f + 1.0f32
    dst[i] = g.toBits()
  }
}

// (2) Scalar FP select pattern: the codegen should fold the cross-class FMOV
//     on the result into a single A_FCSEL when the single use of the integer
//     select is a bitcast back to FP.
export fun scalarFpSel(cond: Bool, a: F32, b: F32): F32 = if (cond) a else b

// (3) Many independent trap-triggering checks in one function. With the
//     sparse-trap-block change we emit only the trap stubs that are reachable.
export fun manyBounds(a: &Array<U32, 16>, i: U64, j: U64, k: U64): U32 {
  val x = a[i]
  val y = a[j]
  val z = a[k]
  x +% y +% z
}

fun main(io: Io) {
  var src = [0u32; 256]
  var dst = [0u32; 256]
  for (i in 0u64 until 256) { src[i] = (i + 1u64).truncU32().toF32().toBits() }
  mixLoop(dst, src)
  var s = 0u64
  for (i in 0u64 until 256) { s = s +% dst[i].toU64() }

  val r = scalarFpSel(true, 1.5f32, 2.5f32)

  val a = [42u32; 16]
  val t = manyBounds(a, 0u64, 1u64, 15u64)

  io.out.println("${s} ${r.toBits().toU64()} ${t}")
}
"""


def expected():
    def f32bits(x):
        return struct.unpack('<I', struct.pack('<f', x))[0]
    s = 0
    for i in range(256):
        f = float(i + 1) + 1.0
        s = (s + f32bits(f)) & ((1 << 64) - 1)
    r_bits = f32bits(1.5)
    t = (42 * 3) & ((1 << 32) - 1)
    return f"{s} {r_bits} {t}"


target = expected()
with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    d = Path(tmp).relative_to(ROOT)
    source, image = d / "test.clvr", d / "test"
    (ROOT / source).write_text(SRC)

    for level in ["-O0", "-O2", "-O3"]:
        run(CC, "exe", source, "--toolchain", ".", "--backend=nat", level, "-o", image)
        out = run(ROOT / image).strip()
        assert out == target, (level, out, target)
    # Also generate NatIR text so a reader can inspect the lowering
    run(CC, "natir", source, "--toolchain", ".", "-O3", "-o", d / "test.natir")

print("pass v11_c: mixed I32/F32 loop, scalar FP select, sparse trap stubs")

# Full output, including signaling NaN payloads. Independent reference
# converts finite halves with struct and widens exceptional encodings by hand.
MIX = r"""
inline fun widen(h: U16): U32 {
  val x = h.toU32()
  val mag = (x & 32767u32) << 13
  val scaled = (F32.fromBits(mag) * F32.fromBits(0x77800000u32)).toBits()
  val bits = if (mag >= 0x0f800000u32) mag | 0x7f800000u32 else scaled
  bits | ((x & 32768u32) << 16)
}
export fun expand(dst: &mut Array<U32, 256>, src: &Array<U32, 128>) {
  for (i in 0u64 until 128) {
    val w = src[i]
    dst[2 * i] = widen((w & 65535u32).truncU16())
    dst[2 * i + 1] = widen((w >> 16).truncU16())
  }
}
export fun shared(a: F32, b: F32, scratch: &mut Array<U32, 3>): F32 {
  val x = a - 1.0f32
  val y = b - 1.0f32
  val low = if (x < y) x else y
  val high = if (x > y) x else y
  scratch[0] = x.toBits() ^ 7u32
  scratch[1] = low.toBits()
  scratch[2] = high.toBits()
  if (high > low) low else high
}
fun main(io: Io) {
  var src = [0u32; 128]
  var dst = [0u32; 256]
  var bytes = Bytes()
  var seed = 17u32
  for (j in 0u64 until 528) {
    for (k in 0u64 until 128) {
      val x = (128 * j + k).truncU32()
      seed = seed *% 1664525u32 +% 1013904223u32
      src[k] = if (j < 512) x | ((65535u32 - x) << 16) else seed
    }
    expand(dst, src)
    for (k in 0u64 until 256) { bytes.pushLe32(dst[k]) }
  }
  var aux = [0u32; 3]
  val edge = [0u32, 0x80000000u32, 0x3f800000u32, 0x40800000u32, 0x7f800000u32, 0xff800000u32]
  for (i in 0u64 until 6) {
    for (j in 0u64 until 6) {
      val r = shared(F32.fromBits(edge[i]), F32.fromBits(edge[j]), aux)
      bytes.pushLe32(r.toBits())
      for (k in 0u64 until 3) { bytes.pushLe32(aux[k]) }
    }
  }
  io.out.write(bytes)
}
"""


def widened(x):
    if x & 0x7c00 == 0x7c00:
        return struct.pack('<I', (x & 0x8000) << 16 | 0x7f800000 | (x & 1023) << 13)
    return struct.pack('<f', struct.unpack('<e', struct.pack('<H', x))[0])


def reference():
    buf = bytearray()
    seed = 17
    for x in range(528 * 128):
        seed = (seed * 1664525 + 1013904223) & 0xffffffff
        w = x | ((65535 - x) << 16) if x < 65536 else seed
        buf += widened(w & 65535) + widened(w >> 16)
    edge = (0., -0., 1., 4., float('inf'), -float('inf'))
    for a in edge:
        for b in edge:
            x, y = a - 1, b - 1
            bits = struct.unpack('<I', struct.pack('<f', x))[0]
            buf += struct.pack('<fIff', min(x, y), bits ^ 7, min(x, y), max(x, y))
    return buf


def check_image(image, want, runner=()):
    image = ROOT / image
    image.chmod(0o755)
    got = subprocess.check_output([*runner, image], cwd=ROOT, timeout=120)
    assert got == want, (image, len(got), len(want),
                         next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), None))


with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    d = Path(tmp).relative_to(ROOT)
    source, image = d / 'mix.clvr', d / 'mix'
    (ROOT / source).write_text(MIX)
    want = reference()
    for level in ['-O0', '-O2', '-O3']:
        run(CC, 'exe', source, '--toolchain', '.', '--backend=nat', level, '-o', image)
        check_image(image, want)
    if '--orb' in sys.argv:
        for flags in [[], ['--cpu=v3']]:
            run(CC, 'exe', source, '--toolchain', '.', '--backend=nat', '-O3',
                '--platform', 'linux-x86_64', *flags, '-o', image)
            check_image(image, want, ['orb'])
    print('pass full half domain per position, random words and shared selects')

# Raw pointers deliberately lack noalias annotations. This allows exact and
# partial overlaps that would violate Clever's source borrowing rules.
PAIR_IR = """
fun @pair(i64,i64,i64): void noinline {
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = param i64 #2
  %3 = const i64 #0
  %4 = const i64 #1
  %5 = const i64 #2
  %6 = const i64 #3
  %7 = const f32 #2147483648
  %8 = const i32 #123
  br b1
b1:
  %9 = phi i64 [b0: %3], [b2: %20]
  %10 = icmp i1 ult %9, %2
  cbr %10, b2, b3
b2:
  %11 = shl i64 %9, %5
  %12 = add i64 %0, %11
  %13 = load i32 %12
  %14 = bitcast f32 %13
  %15 = fcmp i1 sle %14, %7
  %16 = select f32 %15, %14, %7
  %17 = add i32 %13, %8
  %18 = shl i64 %9, %6
  %19 = add i64 %1, %18
  store #4 %17, %19
  store %16, %19
  %20 = add i64 %9, %4
  br b1
b3:
  ret
}
fun @shared(i64): void noinline {
b0:
  %0 = param i64 #0
  %1 = load f32 %0
  %2 = load f32 #4 %0
  %3 = bitcast i32 %1
  %4 = bitcast i32 %2
  %5 = fcmp i1 slt %1, %2
  %6 = select i32 %5, %3, %4
  %7 = bitcast f32 %6
  %8 = fcmp i1 sgt %1, %2
  %9 = select i32 %8, %3, %4
  %10 = bitcast f32 %9
  %11 = fcmp i1 sgt %10, %7
  %12 = select f32 %11, %7, %10
  %13 = xor i32 %3, %6
  store #8 %12, %0
  store #12 %13, %0
  ret
}
fun @arithmetic(i64): void noinline {
b0:
  %0 = param i64 #0
  %1 = load f64 %0
  %2 = load f64 #8 %0
  %3 = load f64 #16 %0
  %4 = load f64 #24 %0
  %5 = load f64 #32 %0
  %6 = load f64 #40 %0
  %7 = fsub f64 %1, %3
  %8 = fsub f64 %2, %4
  %9 = fmul f64 %7, %5
  %10 = fmul f64 %8, %6
  %11 = fsub f64 %9, %10
  store #48 %11, %0
  ret
}
"""


def memory_cases():
    rng = random.Random(512)
    edge = [0, 0x80000000, 0x7f800000, 0xff800000, 0x7fc12345, 0xff801234,
            0x3f800000, 0xbf800000, 1, 0x80000001]
    initial, want = bytearray(), bytearray()
    calls = ['  %0 = gaddr i64 #0']

    def val(op):
        name = f'%{len(calls)}'
        calls.append(f'  {name} = {op}')
        return name

    def ptr(offset):
        return val('add i64 %0, ' + val(f'const i64 #{offset}'))

    def fp(x):
        return struct.unpack('<f', struct.pack('<I', x))[0]

    for n in range(10):
        for k, (src, dst) in enumerate([(0, 80), (80, 0), (0, 0), (0, 4),
                                        (4, 0), (24, 0), (0, 3), (1, 96)]):
            start = len(initial)
            src += (n + k) % 16
            dst += (n + k) % 16
            data = bytearray(rng.getrandbits(8) for _ in range(192))
            for i in range(n):
                struct.pack_into('<I', data, src + 4*i, edge[(k + i) % len(edge)])
            initial.extend(data)
            for i in range(n):
                x, = struct.unpack_from('<I', data, src + 4*i)
                struct.pack_into('<II', data, dst + 8*i, x if fp(x) <= 0 else 0x80000000,
                                 (x + 123) & 0xffffffff)
            want.extend(data)
            args = [ptr(start + src), ptr(start + dst), val(f'const i64 #{n}')]
            calls.append('  call @pair ' + ', '.join(args))
    # Exercise every predicate with unordered values and both signs. Keep
    # the compare and the raw bits selected by it independent in the oracle.
    kernels = PAIR_IR
    template = PAIR_IR.split('fun @shared')[0]
    for kind in ('icmp', 'fcmp'):
        for cc in 'eq ne slt sle sgt sge ult ule ugt uge'.split():
            if kind == 'fcmp' and cc.startswith('u'):
                continue
            name = kind + cc
            rhs = 0xbf800000
            code = template.replace('@pair', '@' + name).replace('2147483648', str(rhs))
            if kind == 'icmp':
                code = code.replace('  %15 = fcmp i1 sle %14, %7',
                                    f'  %21 = const i32 #{rhs}\n  %15 = icmp i1 {cc} %13, %21')
            else:
                code = code.replace('fcmp i1 sle', 'fcmp i1 ' + cc)
            kernels += code
            words = edge + [rng.getrandbits(32) for _ in range(54)]
            start = len(initial)
            src = struct.pack('<64I', *words)
            initial.extend(src + bytes(512))
            want.extend(src)
            def key(x):
                if kind == 'fcmp':
                    return fp(x)
                return x - 2**32 if cc.startswith('s') and x >= 2**31 else x
            cmp = getattr(operator, cc[-2:])
            for x in words:
                want.extend(struct.pack('<II', x if cmp(key(x), key(rhs)) else rhs, (x + 123) & 0xffffffff))
            args = [ptr(start), ptr(start + 256), val('const i64 #64')]
            calls.append('  call @' + name + ' ' + ', '.join(args))
    for x in edge:
        for y in edge:
            p = ptr(len(initial))
            calls.append(f'  call @shared {p}')
            initial.extend(struct.pack('<IIII', x, y, 0, 0))
            low = x if fp(x) < fp(y) else y
            high = x if fp(x) > fp(y) else y
            want.extend(struct.pack('<IIII', x, y, low if fp(high) > fp(low) else high, x ^ low))
    p = ptr(len(initial))
    calls.append(f'  call @arithmetic {p}')
    initial.extend(struct.pack('<7d', 5, 17, 2, 4, 7, 11, 0))
    want.extend(initial[-56:-8] + struct.pack('<d', 3*7 - 13*11))
    fd = val('const i64 #1')
    size = val(f'const i64 #{len(initial)}')
    val(f'call i64 @__rt_write {fd}, %0, {size}')
    zero = val('const i64 #0')
    ir = f'global mut #0 align 16 hex "{initial.hex()}"\n' + kernels
    ir += 'fun @main(i64,i64): i64 noinline {\nb0:\n' + '\n'.join(calls) + f'\n  ret {zero}\n}}\n'
    return ir, want


def replay_driver(d):
    # Same final-image checker as v9_a_replay, applied to the standalone
    # NatIR driver, which also exposes optimized IR for structural assertions.
    src = (ROOT / 'lib/nat/src/main.clvr').read_text().replace('package nat', 'import nat.*', 1)
    marker = '  if (showStats) {'
    assert src.count(marker) == 1
    hook = """
  var unused = natNewModule(target, opt)
  if (blob.len != 0 || !natWeaveImage(m, o, o, img, unused, rtSrc, blob, errs)) {
    io.err.write(errs)
    return 1u8
  }
"""
    (ROOT / d / 'main.clvr').write_text(src.replace(marker, hook + marker))
    (ROOT / d / 'clever.toml').write_text('[deps]\nnat = { path = "../lib/nat/src" }\n')
    run(CC, 'exe', d / 'main.clvr', '--toolchain', '.', '--backend=nat', '-O2', '-o', d / 'nat')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        d = Path(tmp).relative_to(ROOT)
        nat, raw, image = (d / name for name in ('nat', 'pair.natir', 'pair'))
        ir, want = memory_cases()
        (ROOT / raw).write_text(ir)
        replay_driver(d)
        (ROOT / d / 'mix.clvr').write_text(MIX)
        run(CC, 'natir', d / 'mix.clvr', '--toolchain', '.', '-O3', '-o', d / 'mix.natir')
        for arch, flags in [('darwin-arm64', []), ('linux-x86_64', []), ('linux-x86_64', ['--cpu=v3'])]:
            args = ['--target', arch, '-O3', '--opt', '--verify', '--rt',
                    'lib/nat/rt/natrt.clvr', '--no-rt-cache', '-o', image, *flags]
            mixed = run(ROOT / nat, 'compile-ir', d / 'mix.natir', *args)
            expand = re.search(r'^fun @f\d+_expand\(.*?^}', mixed, re.M | re.S).group()
            for token in ['fmul v4f32', 'vcmhi v4i32', 'vbsl ', 'vtbl1 ']:
                assert token in expand, token
            opt = run(ROOT / nat, 'compile-ir', raw, *args)
            pair = re.search(r'^fun @pair\(.*?^}', opt, re.M | re.S).group()
            assert 'vbsl ' in pair and pair.count('vtbl1 ') == 4, pair
            assert 'fmul v2f64' in opt, 'pair SLP did not fire'
            if arch == 'darwin-arm64' and platform.system() == 'Darwin':
                asm = run('otool', '-tv', image)
                assert len(re.findall(r'\bfcsel\s+s', asm)) >= 3, 'missing shared FCSEL'
                assert 'tbl.16b' in asm
            native = {('Darwin', 'arm64'): 'darwin-arm64', ('Linux', 'x86_64'): 'linux-x86_64'}
            if arch == native.get((platform.system(), platform.machine())) and not flags:
                check_image(image, want)
            elif '--orb' in sys.argv and arch == 'linux-x86_64':
                check_image(image, want, ['orb'])
            print('pass', arch, flags, 'SIMD IR, tails, overlaps, alignment and FP pairs')
