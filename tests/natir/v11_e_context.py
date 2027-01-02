"""Run with a native cleverc. Optional second argument is clever-redis/src/core."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1

MODE = """fun sum(n: U64, x: U64, mode: U64): U64 {
  var a = x
  for (i in 0u64 until n) {
    if (mode == 1u64) { a = (a *% 13u64) ^ i }
    else if (mode == 2u64) { a = (a *% 7u64) +% i }
    else if (mode == 3u64) { a = (a +% i) *% 191u64 }
    else if (mode == 4u64) { a = (a +% i) *% 137u64 }
    else if (mode == 5u64) { a = (a +% i) *% 115u64 }
    else { a = (a +% i) ^ mode }
  }
  a
}
partial fun main(io: Io): U8 {
  var a = 0u64
  for (i in 0u64 until 4096u64) {
    a = sum(i & 31u64, a, 1u64)
  }
  io.out.printU64(a)
  0u8
}
"""


def expected(modes):
    a = 0
    for j in range(4096):
        for mode in modes:
            for i in range(j & 31):
                a = ((a * 13 ^ i) if mode == 1 else (a + i) * 115) & MASK
    return [str(a)]


def lookup(keys, fallback):
    # Include holes, the high and low boundary, and all out-of-range bytes.
    arms = ''.join(f'if (x == {k}) {{ {v}u64 }} else ' for k, v in keys.items())
    return f"""fun classify(x: U64): U64 = {arms}{{ {fallback}u64 }}
partial fun main(io: Io): U8 {{
  var v = Bytes.zeros(256)
  for (i in 0u64 until v.len) {{ v[i] = i.truncU8() }}
  for (i in 0u64 until v.len) {{ io.out.printU64(classify(v[i].toU64())) }}
  0u8
}}
"""


def frames():
    cases = ["*2\r\n$3\r\nGET\r\n$12\r\nabcdefghijkl\r\n", "*12\r\n" + "$1\r\na\r\n" * 12,
             "*1\r\n$120\r\n" + "x" * 120 + "\r\n", "*01\r\n", "*1\r\n$-1\r\n",
             "*1\r\n$12\r\nxx", "*1\r\n!3\r\nabc\r\n", "*9223372036854775808\r\n",
             "*1\r\n$0\r\n\r\n", "*1\r\n$xyz\r\n", "*2\r", "*-1\r\n"]
    pushes = ''.join('  v.push(b"' + x.replace('\r', r'\r').replace('\n', r'\n') + '")\n'
                     for x in cases)
    return '''import rcore.*
partial fun main(io: Io): U8 {
  var h = 0u64
  var v = Buf<Bytes>()
''' + pushes + '''  for (i in 0u64 until 500000u64) {
    for (k in 0u64 until v.len) {
      val n = rc_frame_end(v[k], 0u64, v[k].len)
      if (i == 0u64) { io.out.printU64(n); io.out.write(b" ") }
      h = (h *% 17u64) +% n
    }
  }
  io.out.printU64(h)
  0u8
}
'''


def run(cc, work, redis):
    src = work / 'src'
    src.mkdir()

    def program(text, dep='', path=None):
        manifest = '[deps]\n'
        if dep:
            manifest += f'{dep} = {{ path = "{os.path.relpath(path, ROOT / src)}" }}\n'
        (src / 'clever.toml').write_text(manifest)
        (src / 'main.clvr').write_text(text)

    def build(jobs, cache=False, level='-O3'):
        image = work / ('cached' if cache else 'fresh')
        # The compiler resolves dependencies inside cwd, including optional
        # sibling repositories. Use root-relative paths for all inputs.
        def rel(p):
            return (ROOT / p).relative_to('/')

        cmd = [cc, 'exe', rel(src / 'main.clvr'), '--toolchain', rel(ROOT), '--backend=nat',
               '--jobs', str(jobs), level, '-o', rel(image), '--rt-cache', rel(work / 'rt')]
        if cache:
            cmd += ['--cache', rel(work / 'cache')]
        subprocess.run(cmd, cwd="/", check=True)
        return image

    def parity(want):
        cached = build(8, True).read_bytes()
        assert cached == build(1, True).read_bytes()
        exe = build(1)
        assert cached == exe.read_bytes()
        got = subprocess.check_output([exe], cwd=ROOT, text=True).split()
        assert got == want, (got[:20], want[:20])
        return cached

    # The edit in mode 5 must disappear when every call uses mode 1.
    # Without the specialization the loop exceeds the NatIR inline cap
    # and the changed multiplier is visible in the image.
    program(MODE.replace('115u64', '113u64'))
    edited = parity(expected((1,)))
    program(MODE)
    assert parity(expected((1,))) == edited

    # Only edit the caller. Revoke a common literal by adding another
    # call, then specialize again, keeping the same cache throughout.
    for modes in ((1, 5), (5,), (1,)):
        calls = '\n'.join(f'    a = sum(i & 31u64, a, {k}u64)' for k in modes)
        program(MODE.replace('    a = sum(i & 31u64, a, 1u64)', calls))
        parity(expected(modes))
    print('ok  mode agreement and revocation, cached jobs 8/1 and fresh')
    for keys, default in (({70: 203, 71: 31, 72: 71, 74: 25, 75: 18, 76: 72, 77: 12}, 205),
                          ({20: 9, 21: 12, 24: 7, 28: 2, 30: 5, 32: 15, 35: 11}, 1)):
        program(lookup(keys, default))
        parity([str(keys.get(i, default)) for i in range(256)])
    print('ok  byte and nibble defaults over all 256 inputs')
    program(Path(__file__).with_name('v11_e_switch.clvr').read_text(), 'nat', ROOT / 'lib/nat/src')
    subprocess.run([build(8, level='-O2')], cwd=ROOT, check=True)
    if redis:
        program(frames(), 'rcore', redis)
        parity('32 89 132 0 0 0 0 0 10 0 0 5 11748860495646520704'.split())
        print('ok  multi-digit and malformed frames')


if __name__ == '__main__':
    (ROOT / 'out').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / 'out') as tmp:
        run(Path(sys.argv[1]).resolve(), Path(tmp).relative_to(ROOT),
            Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None)
