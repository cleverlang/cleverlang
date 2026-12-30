#!/usr/bin/env python3
"""`clever wasm --nat` in Node, from the repository root.

    python3 tests/natir/wasm.py            the checks below, and tests/io through its wasm host
    python3 tests/natir/wasm.py --cases    every call of tests/cases (tools/difftest.py)
    python3 tests/natir/wasm.py --cases --no-opt

The cases use the harness and the expectations of `clever wasm --direct` (tools/wasm_run.mjs): the
module has the same ABI. CLEVER, NODE and CLEVER_NAT_WASM name other programs.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
clever = str(Path(os.environ.get('CLEVER', '.lake/build/bin/clever')).resolve())
node = os.environ.get('NODE', 'node')


def cases(rest):
    """difftest's wasm-direct target, with a compiler that answers `--direct` by `--nat`."""
    with tempfile.TemporaryDirectory(prefix='natwasm-') as tmp:
        shim = Path(tmp) / 'clever'
        level = [a for a in rest if a in ('--no-opt', '--dev')]
        # (difftest knows --no-opt but does not pass it to the direct emitter)
        rest = [a for a in rest if a not in level]
        shim.write_text(f'''#!/usr/bin/env python3
import os, sys
a = sys.argv[1:]
if a[:1] == ['wasm']:
    a = ['--nat' if x == '--direct' else x for x in a] + {level!r}
os.execv({clever!r}, [{clever!r}] + a)
''')
        shim.chmod(0o755)
        # difftest writes to the `out` of its own tree: a tree per run, so that levels can run at once
        tree = Path(tmp) / 'tree'
        tree.mkdir()
        for entry in root.iterdir():
            if entry.name != 'out':
                (tree / entry.name).symlink_to(entry)
        cmd = [sys.executable, str(tree / 'tools/difftest.py'), '--clever', str(shim), '--targets', 'wasm-direct',
               '--no-cache'] + rest
        return subprocess.run(cmd, cwd=tree).returncode


SOURCE = '''
export fun mix(a: U64, b: U64, c: U32): U64 = (a *% b) ^ (c.toU64() << 7) +% (a >> 3)
export fun permute(a: U32, b: U32): U32 {
  val x = Vec<U32, 4>(a, b, a, b)
  val y = rotl(x, 8)
  val z = shuffle2(x, y, 5, 0, 7, 2)
  z.shuffle(1, 0, 3, 2).lane(1) ^ z.lane(3)
}
export fun divide(a: U32, b: U32): U32 = a / b
export fun wide(a: U128, b: U128): U128 = a *% b
export fun flip(b: Bool): Bool = !b
export fun low(x: U8): U8 = x +% 1u8
export fun poly(x: F64, y: F64): F64 = (x * x - y) / (x + 0.5f64)
export fun root(x: F32): F32 = x.sqrt() * 2.0f32
export fun fused(a: F64, b: F64, c: F64): F64 = a.fma(b, c)
export fun fused32(a: F32, b: F32, c: F32): F32 = a.fma(b, c)
export fun trunc(x: F64): I64 = x.truncI64()
export fun harmonic(n: U64): F64 {
  var s = 0.0f64
  for (i in 0u64 until n) { s = s + 1.0f64 / (i + 1u64).toF64() }
  s
}
export partial fun collatz(n: U64): U64 {
  var x = n
  var k = 0u64
  while (x != 1u64) {
    x = if (x & 1u64 == 0u64) x >> 1 else 3u64 *% x +% 1u64
    k = k +% 1u64
  }
  k
}
export partial fun sieve(n: U64): U64 {
  var composite = Bytes.zeros(n)
  var count = 0u64
  for (i in 2u64 until n) {
    if (composite[i] == 0u8) {
      count = count +% 1u64
      var j = i * i
      while (j < n) { composite[j] = 1u8; j = j + i }
    }
  }
  count
}
'''

CHECKS = r'''
import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import assert from 'node:assert/strict'
const load = f => new WebAssembly.Instance(new WebAssembly.Module(readFileSync(f)),
  { env: new Proxy({}, { get: (_, n) => () => assert.fail(String(n)) }) }).exports
const u64 = x => BigInt.asUintN(64, x), M = (1n << 64n) - 1n
const [dir] = process.argv.slice(2)
for (const level of ['release', 'dev', 'no-opt']) {
  const x = load(`${dir}/unit.${level}.wasm`)
  assert(x.__heap_base.value % 1 === 0 && x.__data_end.value <= x.__heap_base.value)
  assert(x.memory.buffer.byteLength >= x.__heap_base.value + 65536)
  for (const [a, b, c] of [[0n, 0n, 0], [M, 3n, 0xffffffff], [0x123456789abcdefn, 0xfedcba987654321n, 77]])
    // (`+%` binds tighter than `^`)
    assert.equal(u64(x.mix(a, b, c)), u64(a * b) ^ u64((BigInt(c) << 7n) + (a >> 3n)))
  assert.equal(x.permute(0x12345678, 0x89abcdef) >>> 0, (0xabcdef89 ^ 0x12345678) >>> 0)
  assert.equal(x.divide(0xfffffffe, 7) >>> 0, Math.floor(0xfffffffe / 7))
  assert.throws(() => x.divide(1, 0), WebAssembly.RuntimeError)
  const p = 0x0123456789abcdef0011223344556677n, q = 0xffeeddccbbaa99887766554433221100n
  const [lo, hi] = x.wide(p & M, p >> 64n, q & M, q >> 64n)
  assert.equal(u64(lo) | u64(hi) << 64n, BigInt.asUintN(128, p * q))
  assert.equal(x.flip(1), 0); assert.equal(x.flip(0), 1)
  assert.throws(() => x.flip(2), WebAssembly.RuntimeError)
  assert.equal(x.low(255), 0); assert.equal(x.low(-1), 0)
  const bits = v => { const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0, v); return b.getBigInt64(0) }
  const f64 = v => { const b = new DataView(new ArrayBuffer(8)); b.setBigInt64(0, v); return b.getFloat64(0) }
  const bits32 = v => { const b = new DataView(new ArrayBuffer(4)); b.setFloat32(0, v); return b.getInt32(0) }
  for (const [a, b] of [[1.5, 0.25], [-3e200, 7], [0.1, 0.2]])
    assert.equal(f64(x.poly(bits(a), bits(b))), (a * a - b) / (a + 0.5))
  assert.equal(x.root(bits32(2)), bits32(Math.fround(Math.fround(Math.sqrt(2)) * 2)))
  assert.equal(x.trunc(bits(-1234.75)), -1234n)
  let s = 0; for (let i = 0; i < 1000; i++) s += 1 / (i + 1)
  assert.equal(f64(x.harmonic(1000n)), s)
  assert.equal(x.collatz(27n), 111n)
  assert.equal(x.sieve(100000n), 9592n); assert.equal(x.sieve(100000n), 9592n)
  console.log(`PASS arithmetic, floats, loops, heap (${level})`)

  // wasm has no fma: the module's own against the one of the C route, on bits that round, cancel,
  // underflow and overflow
  const viaC = load(`${dir}/unit.c.wasm`)
  let seed = 0x9e3779b97f4a7c15n
  const rnd = () => (seed ^= u64(seed << 13n), seed ^= seed >> 7n, seed ^= u64(seed << 17n), seed)
  const float = (mb, eb) => {
    const r = rnd(), top = (1n << eb) - 1n, frac = (1n << mb) - 1n
    const e = [0n, 1n, top - 1n, top, (top >> 1n) + (r >> 40n) % 64n - 32n, r >> 50n][Number(r % 11n) % 6] & top
    const f = [0n, frac, 1n << rnd() % mb, rnd() & frac][Number(rnd() % 7n) % 4]
    return (r >> 63n) << (mb + eb) | e << mb | f
  }
  for (let i = 0; i < 100000; i++) {
    const a = float(52n, 11n), b = float(52n, 11n)
    const c = i % 3 ? float(52n, 11n) : u64(bits(-f64(a) * f64(b))) ^ rnd() % 3n
    assert.equal(x.fused(a, b, c), viaC.fused(a, b, c), `fma ${a} ${b} ${c}`)
    const p = Number(float(23n, 8n)), q = Number(float(23n, 8n)), r = Number(float(23n, 8n))
    assert.equal(x.fused32(p, q, r), viaC.fused32(p, q, r), `fmaf ${p} ${q} ${r}`)
  }
  console.log(`PASS fma, 200000 cases (${level})`)

  // the exported kernel of examples/verified-silicon/sha256.clvr against node:crypto
  const h = load(`${dir}/sha256.${level}.wasm`)
  const at = h.__heap_base.value
  for (const n of [0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 1000, 5000]) {
    const msg = Buffer.from(Array.from({ length: n }, (_, i) => (i * 31 + n) & 255))
    // out: 32 bytes, state: 8 words, last: 128 bytes, and the message as `&Bytes`: address, length
    new Uint8Array(h.memory.buffer).set(msg, at + 256)
    h.sha256(at, at + 32, at + 64, at + 256, BigInt(n))
    assert.equal(Buffer.from(h.memory.buffer, at, 32).toString('hex'),
      createHash('sha256').update(msg).digest('hex'), `sha256 of ${n} bytes`)
  }
  console.log(`PASS sha256, 12 messages (${level})`)
}
'''


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, **kw)


def main():
    with tempfile.TemporaryDirectory(prefix='nat wasm ') as tmp:
        work = Path(tmp)
        (work / 'unit.clvr').write_text(SOURCE)
        for name, src in [('unit', work / 'unit.clvr'), ('sha256', 'examples/verified-silicon/sha256.clvr')]:
            for level in ['release', 'dev', 'no-opt']:
                p = run([clever, 'wasm', '--nat', src, '--' + level, '-o', work / f'{name}.{level}.wasm'])
                assert p.returncode == 0, (name, level, p.stderr.decode())
        # shuffle2(x, y, 5, 0, 7, 2) should survive lowering as one i8x16.shuffle.
        mask = bytes(4 * lane + byte for lane in (5, 0, 7, 2) for byte in range(4))
        assert bytes([0xfd, 13]) + mask in (work / 'unit.release.wasm').read_bytes()
        p = run([clever, 'wasm', work / 'unit.clvr', '-o', work / 'unit.c.wasm'])
        assert p.returncode == 0, p.stderr.decode()
        # `--backend natir` is the same option; the output is deterministic
        for flags in [['--backend', 'natir'], ['--backend=natir'], ['--natir']]:
            p = run([clever, 'wasm', work / 'unit.clvr', *flags, '-o', work / 'again.wasm'])
            assert p.returncode == 0, p.stderr.decode()
            assert (work / 'again.wasm').read_bytes() == (work / 'unit.release.wasm').read_bytes()
        for bad in [['--direct'], ['--via-c'], ['-g'], ['--caps=host'], ['--exe']]:
            p = run([clever, 'wasm', work / 'unit.clvr', '--nat', *bad, '-o', work / 'bad.wasm'])
            assert p.returncode == 2 and not (work / 'bad.wasm').exists(), (bad, p)
        print('PASS option spellings and conflicts')
        (work / 'checks.mjs').write_text(CHECKS)
        subprocess.run([node, work / 'checks.mjs', work], check=True)

        # main(io: Io) on the host of tests/io, as tests/io/run.sh
        def io(job):
            given, level = job
            out = work / f'{given.stem}.{level}.wasm'
            p = run([clever, 'wasm', given.with_suffix('.clvr'), '--nat', '--' + level, '-o', out])
            assert p.returncode == 0, (given.stem, level, p.stderr.decode())
            p = run([node, 'tests/io/main.mjs', out], stdin=given.open('rb'))
            want = [given.with_suffix(s).read_bytes() for s in ('.out', '.err')]
            assert [p.stdout, p.stderr] == want, (given.stem, level, p)

        jobs = [(g, l) for g in sorted(Path('tests/io').glob('*.in')) for l in ['release', 'dev', 'no-opt']]
        with ThreadPoolExecutor(4) as pool:
            n = len(list(pool.map(io, jobs)))
        print(f'PASS {n} runs of tests/io programs')
    return 0


if __name__ == '__main__':
    if '--cases' in sys.argv[1:]:
        sys.exit(cases([a for a in sys.argv[1:] if a != '--cases']))
    sys.exit(main())
