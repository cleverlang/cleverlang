#!/usr/bin/env python3
"""The native `clever prove` and `clever laws --cex` (lib/cleverc/src/prove) against Lean's.

    tests/prove_native/check.py [BIN] [--only parity,random,..] [--slow]

BIN: the native compiler (default lib/cleverc/out/cleverc-nat). Lean's: $CLEVER_LEAN_BIN, or
.lake/build/bin/clever. About a minute; --slow adds the files on which Lean takes minutes.

  parity    the same output, manifest bytes and exit code as Lean's prover, file by file
  manifests the same verdicts as the committed Lean manifests
  cex       `laws --cex`: the same lines as Lean's
  random    random laws over U8 x U8: the verdict and the least counterexample against all 65536
            inputs, computed here
  programs  the same for random functions with loops, `break`, assignments, records, arrays, tuples,
            casts and wider words, for `ensures` clauses and for value classes
  mutants   false laws of every kind: each refuted, each witness checked by Lean's interpreter
  lrat      forged, damaged and truncated refutations: none accepted that the checker below refuses
  fallback  what is left to Lean, and with which arguments
  cli       --strict, --jobs, packages, no files left behind
"""
import concurrent.futures as cf
import hashlib, json, os, random, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
os.chdir(ROOT)
ARGS = [a for a in sys.argv[1:] if not a.startswith('-')]
ONLY = None
if '--only' in sys.argv:
    ONLY = set(sys.argv[sys.argv.index('--only') + 1].split(','))
    ARGS.remove(sys.argv[sys.argv.index('--only') + 1])
SLOW = '--slow' in sys.argv
BIN = os.path.abspath(ARGS[0] if ARGS else 'lib/cleverc/out/cleverc-nat')
LEAN = os.path.abspath(os.environ.get('CLEVER_LEAN_BIN') or '.lake/build/bin/clever')
TMP = Path('out') / f'prove_native.{os.getpid()}'   # relative: the native Fs opens nothing else
PROVEN = 'proven (clever kernel)'
fails, notes = [], []
pool = cf.ThreadPoolExecutor(6)


def fail(what):
    fails.append(what)
    print('FAIL', what, flush=True)


def run(cmd, timeout=100, **env):
    e = {k: v for k, v in os.environ.items() if not k.startswith('CLEVER_')}
    e.update({k: str(v) for k, v in env.items()})
    try:
        r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=timeout, env=e)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        return 124, '', 'timeout'


def native(*cmd, engine='nat', cache='native', **env):
    """Without Lean to fall back on: rc 2 when a file is left to it."""
    return run([BIN, *cmd], CLEVER_ENGINE=engine, CLEVER_PROVE_STATS=1, CLEVER_PROVE_CACHE=TMP / cache,
               CLEVER_LEAN_BIN=LEAN, **env)


def lean(*cmd, **kw):
    return run([LEAN, *cmd], CLEVER_CACHE=ROOT / TMP / 'lean', CLEVER_PROVE_JOBS=2, **kw)


def left(r):
    return r[0] == 2 and 'left to Lean' in r[2]


def laws(path):
    return {l['name']: l for l in json.load(open(path))['laws']}


def write(name, text):
    p = TMP / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    return p


def values(w):
    return tuple(int(v) for v in w.values())


# ---- parity ----

# Lean takes most of a minute of processor time for these: compared with --slow only
LEAN_SLOW = {'tests/kernel/aggregates.clvr'}


def corpus():
    fs = [p for d in ('tests/kernel', 'tests/laws', 'tests/proof/strict', 'examples/verified-silicon')
          for p in sorted(Path(d).glob('*.clvr'))]
    fs += [Path('lib/isa/src') / f for f in ('bits.clvr', 'x64.clvr', 'arm64.clvr')]
    # the programs of the documentation that it says are proven
    for doc in ['README.md'] + sorted(str(p) for p in Path('docs/book').glob('*.md')):
        for i, b in enumerate(re.findall(r'^```clever prove\n(.*?)^```', open(doc).read(), re.S | re.M)):
            name = {('README.md', 0): 'average', ('docs/book/01-quickstart.md', 0): 'clamp'}.get((doc, i), f'{Path(doc).stem.replace("-", "_")}_{i}')
            fs.append(write(f'docs/{name}.clvr', b))
    return fs


def same_file(f):
    key = str(f).replace('/', '_')
    a, b = TMP / f'{key}.n.json', TMP / f'{key}.l.json'
    n = native('prove', f, '-o', a, '--jobs', 2)
    if left(n):
        return f, 'left', n[2].split('\n')[0]
    if n[0] == 2 or 'requires Lean' in n[2]:
        return f, 'FAIL', f'exit {n[0]}: {n[2][:300]}'
    if str(f) in LEAN_SLOW and not SLOW:
        if any(l['status'] != PROVEN for l in laws(a).values()): return f, 'FAIL', 'a law is not proven'
        return f, 'slow', len(laws(a))
    l = lean('prove', f, '-o', b, timeout=600 if SLOW else 100)
    if l[0] == 124:
        return f, 'FAIL', 'Lean did not finish'
    if n[0] == l[0] and n[1].replace(str(a), '') == l[1].replace(str(b), '') and a.read_bytes() == b.read_bytes():
        return f, 'same', len(laws(a))
    # Lean shrinks a counterexample for two seconds, so on a busy machine its own may not be the least
    A, B = laws(a), laws(b)
    odd = [k for k in A if A[k] != B.get(k)]
    if n[0] == l[0] and list(A) == list(B) and all(
            A[k]['status'] == B[k]['status'] == 'failed' and values(A[k]['witness']) < values(B[k]['witness']) for k in odd):
        return f, 'same', f'{len(A)}, {len(odd)} of them with a smaller counterexample than Lean found in time'
    return f, 'FAIL', f'exit {n[0]}/{l[0]}, laws {[(k, A[k], B.get(k)) for k in odd][:2]} {n[2][:200]}'


def parity():
    same = n = 0
    kept, why = [], {}
    for f, how, what in pool.map(same_file, corpus()):
        if how == 'FAIL':
            fail(f'parity {f}: {what}')
        elif how == 'left':
            kept.append(str(f))
            why[str(f)] = what
        elif how == 'slow':
            notes.append(f'{f}: {what} laws proven; Lean is asked only with --slow')
        else:
            same += 1
            n += what if isinstance(what, int) else int(what.split(',')[0])
            if not isinstance(what, int):
                notes.append(f'{f}: {what}')
    for must in ('bits', 'arm64', 'x64', 'average', 'clamp', 'aggregates_false', 'bv_share_clz', 'proven'):
        if any(Path(k).stem == must for k in kept):
            fail(f'parity: {must}.clvr was left to Lean')
    if '--why' in sys.argv:
        for k in kept: print('  left:', k, why[k])
    print(f'parity: {same} files, {n} laws: output, manifest and exit code are those of Lean; {len(kept)} files left to Lean')
    # a file left to Lean gives Lean's answer: the same process does it, so a few are enough
    sample = [k for k in kept if Path(k).stem in ('ac_tauto', 'lemmas', 'err_ring_mutant', 'linear_ring_demo')]
    if SLOW:
        sample = kept

    def whole(k):
        a, b = TMP / 'fb.n.json', TMP / 'fb.l.json'
        a, b = (Path(str(p) + '.' + Path(k).stem) for p in (a, b))
        l = lean('prove', k, '-o', b, timeout=600)
        x = run([BIN, 'prove', k, '-o', a], timeout=600, CLEVER_LEAN_BIN=LEAN, CLEVER_CACHE=ROOT / TMP / 'lean', CLEVER_PROVE_JOBS=2)
        # (whether Lean ran or had it all in its cache is another matter)
        said = lambda t, m: re.sub(r'Lean \S+ (ran|was not started.*)', '', t.replace(str(m), ''))
        ok = x[0] == l[0] and said(x[1], a) == said(l[1], b) and (
            a.read_bytes() == b.read_bytes() if a.exists() and b.exists() else a.exists() == b.exists())
        return k, ok, x[0], l[0]
    for k, ok, x, l in pool.map(whole, sample):
        if not ok:
            fail(f'parity: {k} by way of the fallback: exit {x}, Lean {l}')
    print(f'parity: {len(sample)} of them compared through the fallback')


def manifests():
    def one(m):
        src = Path(m[:-len('.proofs.json')] + '.clvr')
        if not src.exists():
            return None
        out = TMP / ('m_' + m.replace('/', '_'))
        r = native('prove', src, '-o', out, '--jobs', 2)
        if left(r):
            return m, 'left', 0
        if r[0] != 0:
            return m, f'exit {r[0]}: {r[2][:200]}', 0
        a, b = ({k: v['status'] for k, v in laws(p).items()} for p in (out, m))
        return m, 'same' if a == b else f'{[k for k in {**a, **b} if a.get(k) != b.get(k)][:4]}', len(a)
    ms = run(['git', 'ls-files', '*.proofs.json'])[1].split()
    n = same = kept = 0
    for r in pool.map(one, ms):
        if r is None:
            continue
        if r[1] == 'left':
            kept += 1
        elif r[1] != 'same':
            fail(f'manifest {r[0]}: {r[1]}')
        else:
            same, n = same + 1, n + r[2]
    if same < 14:
        fail(f'manifests: only {same} files decided natively')
    print(f'manifests: {same} files, {n} laws: the verdicts of the committed Lean manifests; {kept} left to Lean')


# ---- laws --cex ----

def cex():
    fs = sorted(Path('tests/laws').glob('*.clvr')) + [Path('lib/isa/src/bits.clvr')] + [
        Path('tests/kernel') / f for f in ('bv_share_clz.clvr', 'bv_share_codec.clvr', 'err_linear_mutant.clvr', 'err_modp_mutant_mlkem.clvr')
    ] + [Path('tests/proof/strict/proven.clvr')]
    fs.append(write('cex_traps.clvr', '''law shifts(x: U32, k: U32): (x << k) >= 0u32
law divides(x: U8, y: U8): x / y <= x
law adds(b: Bool, x: U16): !b || x + 1u16 > x
law no_inputs(): 1u8 == 2u8
law fine(x: U128, b: Bool): b || x == x
'''))
    # where the solver's first model is shown, it depends on the solver
    plain = lambda t: re.sub(r' \(shrunk from [^\n]*\)', '', t)
    point = re.compile(r'^(bv FAIL law \S+: .* at )(.*)$')

    def one(f):
        r = native('laws', f, '--cex', '-n', 200, '--seed', 7)
        if left(r):
            return f, 'left'
        l = lean('laws', f, '--cex', '-n', 200, '--seed', 7)
        x, y = plain(r[1]).split('\n'), plain(l[1]).split('\n')
        if r[0] != l[0] or len(x) != len(y):
            return f, f'exit {r[0]}/{l[0]}, {len(x)}/{len(y)} lines'
        for p, q in zip(x, y):
            if p == q:
                continue
            a, b = point.match(p), point.match(q)
            nums = lambda m: [int(v) for v in re.findall(r'= (\d+)', m.group(2))]
            if not (a and b and a.group(1) == b.group(1) and nums(a) < nums(b)):
                return f, f'{p!r} / {q!r}'
        return f, 'same'
    res = dict(pool.map(one, fs))
    for f, r in res.items():
        if r not in ('same', 'left'):
            fail(f'cex {f}: {r}')
    same = sum(r == 'same' for r in res.values())
    if same < 8:
        fail(f'cex: only {same} files decided natively')
    print(f'cex: {same} files with the lines of Lean, {len(res) - same} left to Lean')


# ---- random laws against every input ----

class Trap(Exception):
    pass


def arith(op, a, b, w=255):
    if op == '+': r = a + b
    elif op == '-': r = a - b
    elif op == '*': r = a * b
    elif op == '+%': return (a + b) & w
    elif op == '-%': return (a - b) & w
    elif op == '*%': return (a * b) & w
    elif op in '/%':
        if b == 0: raise Trap
        return a // b if op == '/' else a % b
    elif op in ('<<', '>>'):
        if b >= w.bit_length(): raise Trap
        return (a << b) & w if op == '<<' else a >> b
    elif op == '&': return a & b
    elif op == '|': return a | b
    elif op == '^': return a ^ b
    if not 0 <= r <= w: raise Trap
    return r


def expr(r, d):
    """(Clever text, Python text) of a random U8."""
    if d == 0 or r.random() < .15:
        k = r.randrange(5)
        if k < 2: return 'x', 'x'
        if k < 4: return 'y', 'y'
        c = r.choice([0, 1, 2, 3, 7, 8, 15, 16, 85, 127, 128, 254, 255])
        return f'{c}u8', str(c)
    k = r.random()
    if k < .12:
        c, e, f = boolean(r, d - 1), expr(r, d - 1), expr(r, d - 1)
        return f'(if ({c[0]}) {{ {e[0]} }} else {{ {f[0]} }})', f'({e[1]} if {c[1]} else {f[1]})'
    if k < .18:
        e, i = expr(r, d - 1), expr(r, d - 1)
        f = expr(r, d - 1)
        return f'pick({e[0]}, {f[0]}, {i[0]})', f'pick({e[1]}, {f[1]}, {i[1]})'
    if k < .24:
        e = expr(r, d - 1)
        return f'half({e[0]})', f'half({e[1]})'
    op = r.choice(['+', '-', '*', '+%', '-%', '*%', '/', '%', '<<', '>>', '&', '|', '^', '&', '+%', '-%'])
    e, f = expr(r, d - 1), expr(r, d - 1)
    if op in ('<<', '>>') and r.random() < .7:
        f = f'({f[0]} & 7u8)', f'({f[1]} & 7)'
    return f'({e[0]} {op} {f[0]})', f'A({op!r}, {e[1]}, {f[1]})'


def boolean(r, d):
    k = r.random()
    if d > 0 and k < .4:
        a, b = boolean(r, d - 1), boolean(r, d - 1)
        op = r.choice([('&&', 'and'), ('||', 'or')])
        return f'({a[0]} {op[0]} {b[0]})', f'({a[1]} {op[1]} {b[1]})'
    if d > 0 and k < .5:
        a = boolean(r, d - 1)
        return f'!{a[0]}' if a[0].startswith('(') else f'!({a[0]})', f'(not {a[1]})'
    a, b = expr(r, d), expr(r, d)
    op = r.choice(['==', '!=', '<', '<=', '>', '>='])
    return f'({a[0]} {op} {b[0]})', f'({a[1]} {op} {b[1]})'


# always true, so that the random laws are not all false; {e}, {f}: random expressions in wrapping
# operators only
TRUE = [('(({e}) ^ ({f})) == (({e}) | ({f})) -% (({e}) & ({f}))', '+% -% ^ & |'),
        ('(({e}) +% ({f})) == (({e}) ^ ({f})) +% ((({e}) & ({f})) *% 2u8)', '+% -% ^ & |'),
        ('(({e}) & ({f})) <= ({f})', '+% -% ^ & | *%'),
        ('({f}) == 0u8 || (({e}) % ({f})) < ({f})', '+% ^ & |'),
        ('({f}) == 0u8 || ({e}) / ({f}) <= ({e})', '+% ^ & |')]


def calm(r, d, ops):
    if d == 0:
        return r.choice(['x', 'y', 'x', 'y', '3u8', '255u8', '128u8'])
    return f'({calm(r, d - 1, ops)} {r.choice(ops)} {calm(r, d - 1, ops)})'


HELP = '''fun half(v: U8): U8
  requires v != 77u8
{ v / 2u8 }
fun pick(a: U8, b: U8, i: U8): U8 {
  val t = [a, b, a ^ b]
  t[i]
}
'''


def half(v):
    if v == 77: raise Trap
    return v // 2


def pick(a, b, i):
    if i > 2: raise Trap
    return (a, b, a ^ b)[i]




def truth(py):
    """The least (x, y) at which the claim is false or traps, and which it is."""
    f = eval(f'lambda x, y: {py}', {'A': arith, 'half': half, 'pick': pick})
    for x in range(256):
        for y in range(256):
            try:
                if not f(x, y): return (x, y), 'false'
            except Trap:
                return (x, y), 'trap'
    return None


def random_laws():
    r = random.Random(int(os.environ.get('SEED', '20250706')))
    files, want = [], {}
    for k in range(6):
        text = HELP
        for i in range(45):
            name = f'r{k}_{i}'
            if i % 4 == 0:
                t, ops = r.choice(TRUE)
                src = t.format(e=calm(r, 2, ops.split()), f=calm(r, 1, ops.split()))
                want[name] = None
            else:
                src, py = boolean(r, 3 if i % 4 == 1 else 2)
                want[name] = py
            text += f'law {name}(x: U8, y: U8): {src}\n  proof by bv\n'
        files.append(write(f'random{k}.clvr', text))
    with cf.ProcessPoolExecutor(6) as px:
        asked = [n for n in want if want[n] is not None]
        true = dict(zip(asked, px.map(truth, [want[n] for n in asked], chunksize=4)))
    bad = kinds = proven = 0
    for f, r1 in zip(files, pool.map(lambda f: native('prove', f, '-o', f'{f}.json', '--jobs', 2), files)):
        if r1[0] != 4:
            fail(f'random {f}: exit {r1[0]} {r1[2][:200]}')
            continue
        for name, l in laws(f'{f}.json').items():
            t = true.get(name)
            if t is None:
                proven += 1
                if l['status'] != PROVEN: fail(f'random {name}: true, but {l}')
            elif l['status'] != 'failed' or (values(l['witness']), l['witness_kind']) != t:
                fail(f'random {name}: want {t}, got {l}')
            else:
                bad += 1
                kinds += t[1] == 'trap'
    if len(true) - bad > 60 or proven < 60:
        notes.append(f'random: {proven} true laws')
    print(f'random: {bad} false laws refuted at their least input ({kinds} by a trap), {proven} true ones proven')


# ---- random programs ----

PROGRAM_HELP = HELP + """data R(val u: U8, val v: U16)
value class Pct(val v: U8) requires v <= 100u8
"""


class Prog:
    """A random function body, as Clever and as Python: locals a, b: U8, w: U16, t: Array<U8, 4>, p: R."""
    def __init__(self, r):
        self.r, self.c, self.p, self.loops, self.names = r, [], [], [], 0

    def out(self, d, c, p):
        self.c.append('  ' * d + c)
        self.p.append('  ' * d + p)

    def word(self):
        r = self.r
        k = r.randrange(9)
        if k < 5:
            v = r.choice(['x', 'y', 'a', 'b', 'a', 'b'])
            return v, v
        if k == 5: return 'p.u', 'p[0]'
        if k == 6: return 't[2]', 't[2]'
        if k == 7 and self.loops:
            i = r.choice(self.loops)
            return f'{i}.truncU8()', i
        c = r.choice([0, 1, 2, 3, 7, 16, 100, 127, 128, 255])
        return f'{c}u8', str(c)

    def expr(self):
        r = self.r
        e, f = self.word(), self.word()
        k = r.randrange(12)
        if k == 0: return e
        if k == 1: return f'half({e[0]})', f'half({e[1]})'
        if k == 2: return f't[({e[0]} & 3u8).toU64()]', f't[{e[1]} & 3]'
        if k == 3: return f'pick({e[0]}, {f[0]}, {e[0]} % 3u8)', f'pick({e[1]}, {f[1]}, {e[1]} % 3)'
        if k == 4: return f'clz({e[0]}.toU64()).truncU8()', f'(64 - ({e[1]}).bit_length())'
        if k == 5: return f'ctz({e[0]}.toU64()).truncU8()', f'ctz({e[1]})'
        op = r.choice(['+', '-', '*', '+%', '-%', '*%', '/', '%', '&', '|', '^', '+%', '-%', '^', '+%', '&'])
        return f'({e[0]} {op} {f[0]})', f'A({op!r}, {e[1]}, {f[1]})'

    def cond(self):
        e, f = self.expr(), self.word()
        op = self.r.choice(['==', '!=', '<', '<=', '>', '>='])
        c = f'{e[0]} {op} {f[0]}', f'{e[1]} {op} {f[1]}'
        if self.r.random() < .3:
            g, h = self.word(), self.word()
            j = self.r.choice([('&&', 'and'), ('||', 'or')])
            return f'{c[0]} {j[0]} {g[0]} < {h[0]}', f'{c[1]} {j[1]} {g[1]} < {h[1]}'
        return c

    def stmt(self, d, nest):
        r = self.r
        k = r.randrange(17)
        e = self.expr()
        v = r.choice('ab')
        if k < 3: self.out(d, f'{v} = {e[0]}', f'{v} = {e[1]}')
        elif k == 3: self.out(d, f'w = {e[0]}.toU16() *% 257u16', f'w = {e[1]} * 257 & 65535')
        elif k == 4:
            op = r.choice(['+', '-', '*', '+%', '-%', '*%', '/', '^', '>>', '<<'])
            m = '(b & 15u8).toU16()', '(b & 15)'
            self.out(d, f'w = w {op} {m[0]}', f'w = A({op!r}, w, {m[1]}, 65535)')
        elif k == 5: self.out(d, f'w = rotl(w, {e[0]}.toU16())', f'k = {e[1]} % 16; w = (w << k | w >> (16 - k)) & 65535')
        elif k == 6: self.out(d, f'{v} = (w >> 5).truncU8()', f'{v} = w >> 5 & 255')
        elif k == 7: self.out(d, f'{v} = (mulHi(w, {e[0]}.toU16()) ^ p.v).truncU8()', f'{v} = (w * {e[1]} >> 16 ^ p[1]) & 255')
        elif k == 8:
            i = self.word()
            self.out(d, f't[({i[0]} & 3u8).toU64()] = {e[0]}', f't[{i[1]} & 3] = {e[1]}')
        elif k == 9:
            i = self.word()
            self.out(d, f't[({i[0]} >> 5).toU64()] = {e[0]}', f'j = {i[1]} >> 5; k = {e[1]}; t[T(j)] = k')
        elif k == 10: self.out(d, f'p.u = {e[0]}', f'p[0] = {e[1]}')
        elif k == 11: self.out(d, f'p = R({e[0]}, w +% p.v)', f'p = [{e[1]}, w + p[1] & 65535]')
        elif k == 12:
            f = self.expr()
            self.names += 1
            m, n = f'm{self.names}', f'n{self.names}'
            self.out(d, f'val ({m}, {n}) = ({e[0]}, {f[0]})', f'{m}, {n} = {e[1]}, {f[1]}')
            self.out(d, f'{v} = {m} -% {n}', f'{v} = {m} - {n} & 255')
        elif k in (13, 14) and nest:
            c = self.cond()
            self.out(d, f'if ({c[0]}) {{', f'if {c[1]}:')
            for _ in range(r.randrange(1, 3)): self.stmt(d + 1, nest - 1)
            if r.random() < .6:
                self.c.append('  ' * d + '} else {')
                self.p.append('  ' * d + 'else:')
                for _ in range(r.randrange(1, 3)): self.stmt(d + 1, nest - 1)
            self.c.append('  ' * d + '}')
        elif k in (15, 16) and nest:
            self.names += 1
            i, n = f'i{self.names}', r.randrange(1, 5)
            self.out(d, f'for ({i} in 0u64 until {n}u64) {{', f'for {i} in range({n}):')
            self.loops.append(i)
            for _ in range(r.randrange(1, 3)): self.stmt(d + 1, nest - 1)
            if r.random() < .6:
                c = self.cond()
                self.out(d + 1, f'if ({c[0]}) {{', f'if {c[1]}:')
                self.stmt(d + 2, 0)
                self.out(d + 2, 'break', 'break')
                self.c.append('  ' * (d + 1) + '}')
            self.loops.pop()
            self.c.append('  ' * d + '}')
        else: self.out(d, f'{v} = {v} +% {e[0]}', f'{v} = {v} + {e[1]} & 255')

    def body(self):
        self.out(1, 'var a = x', 'a = x')
        self.out(1, 'var b = y', 'b = y')
        self.out(1, 'var w = x.toU16() *% 300u16 +% y.toU16()', 'w = x * 300 + y & 65535')
        self.out(1, 'var t = [x, y, 9u8, x ^ y]', 't = [x, y, 9, x ^ y]')
        self.out(1, 'var p = R(y, 1000u16)', 'p = [y, 1000]')
        for _ in range(self.r.randrange(3, 8)): self.stmt(1, 2)
        self.out(1, 'a ^ b ^ p.u ^ t[1] ^ w.truncU8()', 'return a ^ b ^ p[0] ^ t[1] ^ w & 255')
        return '\n'.join(self.c), '\n'.join(self.p)


def ctz(v):
    return (v & -v).bit_length() - 1 if v else 64


def inside(j):
    if j > 3: raise Trap
    return j


def program_truth(job):
    kind, body, claim = job
    env = {'A': arith, 'half': half, 'pick': pick, 'T': inside, 'ctz': ctz}
    exec(f'def g(x, y):\n{body}\ndef q(x, y, result):\n  return {claim}', env)
    g, q = env['g'], env['q']
    for x in range(101 if kind == 'class' else 256):
        for y in range(256):
            v = None
            if kind == 'ensures':
                try: v = g(x, y)
                except Trap: continue      # it speaks of calls that return
            try:
                if not q(x, y, v): return (x, y), 'false'
            except Trap: return (x, y), 'trap'
    return None


def programs():
    r = random.Random(int(os.environ.get('SEED', '20250706')) + 1)
    files, jobs = [], {}
    for k in range(6):
        text = PROGRAM_HELP
        for i in range(25):
            n = f'q{k}_{i}'
            body, py = Prog(r).body()
            kind = ['law', 'law', 'class', 'ensures', 'law'][i % 5]
            c = r.choice([('{} != 77u8', '{} != 77'), ('{} == {}', '({} or True)'), ('{} <= 255u8', '({} or True)'), ('{} != x', '{} != x'),
                          ('({} & 15u8) != 13u8 || y > 200u8', '({} & 15) != 13 or y > 200'), ('y == 0u8 || {} / y <= 255u8 / y', 'y == 0 or {} // y <= 255 // y')])
            if kind == 'ensures':
                text += f'fun {n}(x: U8, y: U8): U8\n  ensures {c[0].replace("{}", "result")} proof by bv\n{{\n{body}\n}}\n'
                n += '.ensures.0'
            else:
                call = f'f{n}(x, y)' if kind == 'law' else f'f{n}(z.v, y)'
                claim = c[0].replace('{}', call)
                if kind == 'class': claim = claim.replace('!= x', '!= z.v')
                text += f'fun f{n}(x: U8, y: U8): U8 {{\n{body}\n}}\nlaw {n}({"x: U8" if kind == "law" else "z: Pct"}, y: U8): {claim}\n  proof by bv\n'
            jobs[n] = (kind, py, c[1].replace('{}', 'result' if kind == 'ensures' else 'g(x, y)'))
        files.append(write(f'programs{k}.clvr', text))
    with cf.ProcessPoolExecutor(6) as px:
        true = dict(zip(jobs, px.map(program_truth, jobs.values(), chunksize=4)))
    count = {}
    for f, x in zip(files, pool.map(lambda f: native('prove', f, '-o', f'{f}.json', '--jobs', 2), files)):
        if x[0] != 4:
            fail(f'programs {f}: exit {x[0]} {x[2][:300]}')
            continue
        for n, l in laws(f'{f}.json').items():
            t = true[n]
            got = None if l['status'] == PROVEN else (values(l['witness']), l['witness_kind']) if l['status'] == 'failed' else l
            if got != t: fail(f'programs {n}: want {t}, got {got}')
            what = 'true' if t is None else t[1]
            count[what] = count.get(what, 0) + 1
    print(f'programs: {count.get("false", 0) + count.get("trap", 0)} false claims refuted at their least input '
          f'({count.get("trap", 0)} by a trap), {count.get("true", 0)} true ones proven')


# ---- false laws of every kind ----

MUTANTS = [
    # wrong claims
    ('x: U64', 'x ^ x == 1u64'), ('x: U64', '(x & 0xFFu64) < 0xFFu64'), ('x: U32', 'x >> 1 != 0x7FFF_FFFFu32'),
    ('x: U128', 'x != 0x1234_5678_9ABC_DEF0_0FED_CBA9_8765_4321u128'), ('x: U8, y: U8', 'x -% y == y -% x'),
    ('x: U16, y: U16', 'x < y || y < x'), ('x: U64, y: U64', '(x | y) == x +% y'), ('b: Bool, c: Bool', '(b || c) == (b && c)'),
    ('x: U32', 'rol1(x) == x'), ('x: U32', 'rol1(ror1(x)) == x +% 0u32 && rol1(x) != 0x8000_0001u32'),
    ('x: U64', 'x.truncU32().toU64() == x'), ('x: U8', '(x *% 3u8) *% 171u8 == x && x != 200u8'),
    ('x: U64, y: U64', 'maxOf(x, y) >= x && maxOf(x, y) > y'), ('x: U32', 'clamp(x) < 100u32'),
    ('p: Pt', 'swap(p).a == p.a'), ('p: Pt', 'swap(swap(p)).b == p.b && p.b != 9u32'),
    ('x: U8', 'sum4(x) != 252u8'), ('x: U64', 'x % 8 == (x & 6u64)'), ('x: U32', 'x / 16 == x >> 3'),
    ('x: U64', 'mix(x) != 0u64'), ('x: U8, y: U8', 'x % 16 != 7u8 || y != 255u8 || x < 0xF0u8'),
    # overflow
    ('x: U64', 'x + 1 > x'), ('x: U32, y: U32', '(x + y) / 2 >= 0u32'), ('x: U8', 'x - 1 < x'),
    ('x: U16', 'x * 2 >= x'), ('x: U128', 'x * 3u128 >= x'), ('x: U64, y: U64', 'x < y || x - y - 1 <= x'),
    ('x: U32, y: U32', 'x > 65536u32 || y > 65536u32 || x * y <= 0xFFFF_0000u32'), ('x: U8', 'x == x && x + 255u8 >= x'),
    # shifts
    ('x: U64, k: U64', '(x >> k) <= x'), ('x: U8, k: U8', 'k > 8u8 || (x << k) >= 0u8'), ('x: U32', '(1u32 << x) != 0u32'),
    # division by zero
    ('x: U32, y: U32', 'x / y <= x'), ('x: U64, y: U64', 'x % y <= x'), ('x: U8', 'x / x == 1u8'),
    ('x: U8, y: U8', 'x < y || x / (x - y) >= 0u8'),
    # bounds and requires
    ('i: U64', 'at4(i) < 50u8'), ('i: U64', 'i > 4u64 || at4(i) != 0u8'), ('x: U32', 'small(x) < 20u32'),
    ('x: U32', 'x > 10u32 || small(x) < 20u32'), ('x: U8', 'if (x == 131u8) { x - 132u8 == 0u8 } else { true }'),
    # a trap that the value hides, and one behind the other operand
    ('x: U8', '(x + 1u8 == 0u8) == false'), ('x: U8, y: U8', 'x == y && x / y >= 0u8 || true'), ('x: U8', 'x != 0u8 && 1u8 / x <= 1u8 || 1u8 / x <= 1u8'),
    ('x: U64', 'val t = x + 1u64; true'),
]
MUTANT_HELP = '''data Pt(val a: U32, val b: U32)
fun swap(p: Pt): Pt = Pt(p.b, p.a)
fun rol1(x: U32): U32 = (x << 1) | (x >> 31)
fun ror1(x: U32): U32 = (x >> 1) | (x << 31)
fun maxOf(x: U64, y: U64): U64 = if (x > y) { x } else { y }
fun clamp(x: U32): U32 = if (x > 100u32) { 100u32 } else { x }
fun mix(x: U64): U64 = (x ^ 0x1234_5678_9ABC_DEF0u64) *% 0x9E37_79B9_7F4A_7C15u64
fun sum4(x: U8): U8 {
  var s = 0u8
  for (i in 0u64 until 4u64) { s = s +% x }
  s
}
fun at4(i: U64): U8 {
  val t = [10u8, 20u8, 30u8, 40u8]
  t[i]
}
fun small(x: U32): U32
  requires x < 10u32
{ x + 5u32 }
'''


def mutants():
    # `a; b` is a block
    body = lambda c: '{\n  ' + '\n  '.join(c.split('; ')) + '\n}' if ';' in c else c
    ls = [(f'm{i}', ps, body(c)) for i, (ps, c) in enumerate(MUTANTS)]
    f = write('mutants.clvr', MUTANT_HELP + ''.join(f'law {n}({ps}): {c}\n  proof by bv\n' for n, ps, c in ls))
    r = native('prove', f, '-o', TMP / 'mutants.json', '--jobs', 6)
    if r[0] != 4:
        return fail(f'mutants: exit {r[0]} {r[2][:400]}')
    got = laws(TMP / 'mutants.json')
    # each claim as a function, for the reference interpreter
    g = write('claims.clvr', MUTANT_HELP + ''.join(
        f'export fun {n}({ps.replace("p: Pt", "a: U32, b: U32")}): Bool = ' + (c.replace('swap(p)', 'swap(Pt(a, b))').replace('p.a', 'a').replace('p.b', 'b')) + '\n'
        for n, ps, c in ls))

    def one(n):
        l = got[n]
        if l['status'] != 'failed' or 'witness' not in l:
            return f'mutant {n}: {l}'
        e = run([LEAN, 'run', g, n] + [str(v).lower() for v in l['witness'].values()])
        ok = e[0] == 3 if l['witness_kind'] == 'trap' else (e[0] == 0 and e[1].strip() == 'false')
        return None if ok else f'mutant {n}: the interpreter gives exit {e[0]} {e[1].strip()} {e[2][:120]} at {l}'
    for e in pool.map(one, got):
        if e: fail(e)
    traps = sum(l.get('witness_kind') == 'trap' for l in got.values())
    b = lean('prove', f, '-o', TMP / 'mutants.lean.json')
    B = laws(TMP / 'mutants.lean.json')
    for n in got:
        if got[n] != B[n] and not values(got[n]['witness']) < values(B[n]['witness']):
            fail(f'mutant {n}: native {got[n]}, Lean {B[n]}')
    print(f'mutants: {len(got)} false laws refuted ({traps} by a trap), each witness confirmed by the interpreter, as Lean has them')


# ---- refutations ----

FACTOR = 'law semiprime(x: U16, y: U16): x.toU32() * y.toU32() != 4230494407u32\n  proof by bv\n'   # 65521 * 64567
DIST = '''law dist(x: U8, y: U8, z: U8): (x & M) *% ((y & M) +% (z & M)) == (x & M) *% (y & M) +% (x & M) *% (z & M)
  proof by bv
'''.replace('M', '7')


def cnf(path):
    out, cur = [], []
    for line in open(path):
        if line[0] in 'pc': continue
        for t in line.split():
            if t == '0': out.append(cur); cur = []
            else: cur.append(int(t))
    return out


def rup(clauses, proof):
    """A second LRAT checker (binary form, RUP steps only)."""
    db = dict(enumerate(clauses, 1))
    i = 0

    def num():
        nonlocal i
        v = s = 0
        while True:
            b = proof[i]
            i += 1
            v |= (b & 127) << s
            s += 7
            if b < 128: return v
    try:
        while i < len(proof):
            tag = proof[i]
            i += 1
            if tag == ord('d'):
                num_or = num()
                while num_or: num_or = num()   # (deletions make no difference to what is implied)
                continue
            if tag != ord('a'): return False
            me = num()
            if me & 1 or me == 0: return False
            lits, hints = [], []
            while (v := num()): lits.append(-(v >> 1) if v & 1 else v >> 1)
            while (v := num()): hints.append(v)
            true = {-l for l in lits}
            closed = any(-l in true for l in true)
            for h in hints:
                if closed: break
                if h & 1 or h >> 1 not in db: return False
                rest = [l for l in db[h >> 1] if -l not in true]
                if not rest: closed = True
                elif len(set(rest)) > 1: return False
                else: true.add(rest[0])
            if not closed: return False
            if not lits: return True
            db[me >> 1] = lits
    except IndexError:
        return False
    return False


def solver(name, body):
    p = write(f'solvers/{name}', '#!/bin/sh\n# $1: the clauses, $2: the refutation\n' + body)
    p.chmod(0o755)
    return p.resolve()


def lrat():
    find = run(['sh', '-c', 'command -v cadical'])[1].strip()
    v = Path('lean-toolchain').read_text().strip().split(':')[1]
    real = os.environ.get('CLEVER_CADICAL') or next((str(p) for p in Path.home().glob(f'.elan/toolchains/*{v}/bin/cadical')), find)
    if not real:
        return fail('lrat: no cadical')
    true, false = write('dist.clvr', DIST), write('factor.clvr', FACTOR)
    keep = (TMP / 'kept').resolve()
    keep.mkdir()
    r = native('prove', true, '-o', TMP / 'd.json', cache='none',
               CLEVER_CADICAL=solver('keep', f'"{real}" "$@"; r=$?\ncp "$1" "{keep}/cnf"; cp "$2" "{keep}/lrat"\nexit $r\n'))
    if r[0] != 0 or not (keep / 'lrat').exists():
        return fail(f'lrat: the true law was not proven with the solver: {r}')
    clauses, proof = cnf(keep / 'cnf'), (keep / 'lrat').read_bytes()
    if not rup(clauses, proof):
        return fail('lrat: the checker here refuses the honest refutation')

    # a model of nothing, no answer, text instead of binary
    text = native('prove', true, '-o', TMP / 't.json', cache='none_t', CLEVER_CADICAL=solver(
        'text', f'"{real}" "$1" "$2" --lrat --binary=false --quiet > /dev/null\n'))
    if text[0] != 0 or not next(iter(laws(TMP / 't.json').values()))['status'] == PROVEN:
        fail(f'lrat: a refutation in text: {text}')

    # damaged refutations of the true law, each with an empty cache: an honest one that took long is kept
    rnd = random.Random(5)
    forged = [b'', b'\0', b'a', proof[:-1], proof[:-2], proof[:len(proof) // 2], proof[1:], proof[::-1], bytes(len(proof)),
              b'a' + proof, b'a\x02\0\0', bytes([97, 2 * (len(clauses) + 1) & 127 | 128, (2 * (len(clauses) + 1)) >> 7, 0, 0]),
              b'garbage\n', b'1 0 1 0\n', os.urandom(300)]
    for _ in range(75):
        b = bytearray(proof)
        for _ in range(rnd.choice([1, 1, 1, 2, 8])):
            b[rnd.randrange(len(b))] ^= 1 << rnd.randrange(8)
        forged.append(bytes(b))
    for _ in range(20):      # a stretch cut out
        i = rnd.randrange(len(proof))
        forged.append(proof[:i] + proof[i + rnd.choice([1, 2, 5, 40]):])

    def damaged(k):
        p = write(f'forged/{k}', '')
        p.write_bytes(forged[k])
        r = native('prove', true, '-o', TMP / f'f{k}.json', '--jobs', 1, cache=f'none_f{k}',
                   CLEVER_CADICAL=solver(f'forge{k}', f'cp "{p.resolve()}" "$2"\nexit 20\n'))
        return k, r, rup(clauses, forged[k])
    refused = kept = 0
    for k, r, valid in pool.map(damaged, range(len(forged))):
        if r[0] == 0 and not valid:
            fail(f'lrat: refutation {k} was accepted and is not one')
        elif r[0] not in (0, 2) or (r[0] == 2 and not left(r)):
            fail(f'lrat: refutation {k}: exit {r[0]} {r[2][:200]}')
        elif r[0] == 2 and valid:
            notes.append(f'lrat: damaged refutation {k} is still one and was refused')
        refused += r[0] == 2
        kept += r[0] == 0
    if refused < 40:
        fail(f'lrat: only {refused} damaged refutations refused')

    # numbers of steps that jump: a small gap, as lratTrim leaves, is fine; for a large one no memory is taken
    first = 2 * (len(clauses) + 1)

    def renumbered(gap):
        out, i, lits, kind = bytearray(), 0, False, 0
        while i < len(proof):
            if not kind:
                kind, lits, first_number = proof[i], proof[i] == 97, True
                out.append(kind)
                i += 1
            x = s = 0
            while True:
                x, s, i = x | (proof[i] & 127) << s, s + 7, i + 1
                if proof[i - 1] < 128:
                    break
            if (first_number or not lits) and x >= first:
                x += 2 * gap
            if x == 0:
                kind, lits = kind if lits else 0, False
            first_number = False
            while x > 127:
                out.append(x & 127 | 128)
                x >>= 7
            out.append(x)
        return bytes(out)
    for gap, good in (0, True), (1000000, True), (99000000, False), (2**40, False), (2**61, False):
        p = write(f'gap/{gap}', '')
        p.write_bytes(renumbered(gap))
        env = {k: v for k, v in os.environ.items() if not k.startswith('CLEVER_')}
        env.update(CLEVER_ENGINE='nat', CLEVER_PROVE_CACHE=str(TMP / f'none_g{gap}'), CLEVER_LEAN_BIN=LEAN,
                   CLEVER_CADICAL=str(solver(f'gap{gap}', f'cp "{p.resolve()}" "$2"\nexit 20\n')))
        q = subprocess.Popen([BIN, 'prove', str(true), '-o', str(TMP / f'g{gap}.json'), '--jobs', '1'], env=env,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        _, status, use = os.wait4(q.pid, 0)
        q.returncode = os.waitstatus_to_exitcode(status)
        mb = use.ru_maxrss * (1 if sys.platform == 'darwin' else 1024) >> 20
        if q.returncode != (0 if good else 2) or mb > 600:
            fail(f'lrat: a gap of {gap} in the numbers: exit {q.returncode}, {mb} MB')

    # a solver that says "unsatisfiable" of a claim that is false, with all kinds of proofs
    lies = [('empty', ': > "$2"\nexit 20\n'), ('none', 'exit 20\n'), ('other', f'cp "{keep}/lrat" "$2"\nexit 20\n'),
            ('just', 'printf "a\\377\\177\\0\\0" > "$2"\nexit 20\n'),
            ('sat', 'echo "s SATISFIABLE"; echo "v 1 -2 3 0"\nexit 10\n'), ('model', 'echo "v 0"\nexit 10\n'),
            ('crash', 'exit 1\n'), ('missing', None)]
    for i, l in enumerate(clauses[:6]):
        n = 400 + i
        lies.append((f'step{i}', f'printf "a\\{n % 128 + 128:o}\\{n // 128:o}\\0\\2\\4\\6\\0" > "$2"\nexit 20\n'))

    def lie(x):
        s = solver('lie_' + x[0], x[1]) if x[1] else TMP.resolve() / 'nothing'
        return x[0], native('prove', false, '-o', TMP / f'lie_{x[0]}.json', cache=f'none_l{x[0]}', CLEVER_CADICAL=s)
    for name, r in pool.map(lie, lies):
        if not left(r):
            fail(f'lrat: a false law with the solver `{name}`: exit {r[0]} {r[1][:200]}')
    r = native('prove', false, '-o', TMP / 'factor.json', cache='none_x')
    w = values(next(iter(laws(TMP / 'factor.json').values())).get('witness', {})) if r[0] == 4 else None
    if w != (64567, 65521):
        fail(f'lrat: the false law with the real solver: {r[0]} {w}')

    # the cache: kept when the solver took long, checked when it is read
    calls = TMP.resolve() / 'calls'
    slow = solver('slow', f'echo x >> "{calls}"\nsleep 0.6\nexec "{real}" "$@"\n')
    count = lambda: len(calls.read_text().split()) if calls.exists() else 0
    p = lambda: native('prove', true, '-o', TMP / 'c.json', cache='kept_cache', CLEVER_CADICAL=slow)[0]
    first, one, again, two = p(), count(), p(), count()
    files = list((TMP / 'kept_cache').rglob('*.lrat'))
    if (first, one, again, two) != (0, 1, 0, 1) or len(files) != 1:
        fail(f'lrat: the cache: {(first, one, again, two)} {files}')
    else:
        if not rup(clauses, files[0].read_bytes()):
            fail('lrat: the refutation kept is not one')
        files[0].write_bytes(files[0].read_bytes()[:-3] + b'zzz')
        if (p(), count()) != (0, 2):
            fail('lrat: a damaged file of the cache was not replaced')
    print(f'lrat: {len(forged)} damaged refutations: {refused} refused, {kept} that are still valid by the second checker accepted; '
          f'{len(lies)} lying solvers: no false law proven; the cache checks what it reads')


# ---- fallback ----

def fallback():
    log = TMP.resolve() / 'lean.log'
    fake = solver('lean', f'echo "$CLEVER_PROVE_JOBS|$*" >> "{log}"\necho from-lean\nexit 7\n')
    bv = write('bv.clvr', 'law ok(x: U8): x <= 255u8\n  proof by bv\n')
    ring = write('ring.clvr', 'law sq(x: U64, y: U64): (x +% y) *% (x +% y) == x *% x +% 2u64 *% x *% y +% y *% y\n  proof by ring\n')
    mixed = write('mixed.clvr', bv.read_text() + ring.read_text())
    byl = write('bylean.clvr', bv.read_text() + 'law l(x: U8): x == x\n  proof by lean: intro x; rfl\n')
    broken = write('broken.clvr', 'law l(x: U8): x == y\n  proof by bv\n')
    cases = [(['prove', bv], None), (['prove', bv, '--strict'], None), (['laws', bv, '--cex'], None),
             (['prove', bv, '--via', 'lean'], f'|prove {bv} --via lean'),
             (['prove', bv, '--audit-lean'], f'|prove {bv} --via lean'),
             (['prove', bv, '--verify', 'm.json'], f'|prove {bv} --verify m.json'),
             (['prove', ring], f'|prove {ring}'), (['prove', mixed, '--strict'], f'|prove {mixed} --strict'),
             (['prove', mixed, '--jobs', '3'], f'3|prove {mixed}'), (['prove', byl], f'|prove {byl}'),
             (['prove', broken], f'|prove {broken}'), (['prove'], '|prove'), (['prove', '--help'], '|prove --help'),
             (['prove', bv, '--all-deps'], f'|prove {bv} --all-deps'),
             (['laws', bv, '--explain'], f'|laws {bv} --explain'), (['laws', bv, '--vacuity'], f'|laws {bv} --vacuity'),
             (['laws', bv, '--cex', '--no-shrink'], f'|laws {bv} --cex --no-shrink')]
    for cmd, want in cases:
        log.unlink(missing_ok=True)
        r = run([BIN, *cmd], CLEVER_LEAN_BIN=fake, CLEVER_PROVE_CACHE=TMP / 'native')
        got = log.read_text().strip() if log.exists() else None
        if got != want or r[0] != (0 if want is None else 7) or (want and r[1] != 'from-lean\n'):
            fail(f'fallback {" ".join(map(str, cmd))}: Lean got {got!r}, want {want!r}; exit {r[0]} {r[1][:100]!r} {r[2][:200]}')
        log.unlink(missing_ok=True)
        r = native(*cmd)
        if (r[0] == 2) != (want is not None):
            fail(f'fallback {" ".join(map(str, cmd))} with CLEVER_ENGINE=nat: exit {r[0]}')
    log.unlink(missing_ok=True)
    r = run([BIN, 'prove', bv], CLEVER_LEAN_BIN=fake, CLEVER_ENGINE='lean')
    if r[0] != 7: fail('fallback: CLEVER_ENGINE=lean')
    print(f'fallback: {len(cases)} commands: Lean started only where it is needed, with its arguments')


# ---- the command ----

def cli():
    f = write('strict.clvr', 'law yes(x: U8): x <= 255u8\n  proof by bv\nlaw open_(x: U8): x == x\nlaw no(x: U8): x < 255u8\n  proof by bv\n')
    r = native('prove', f, '--strict')
    if r[0] != 4 or 'clever prove --strict: 2 of 3 laws are not proven: open_ (unproven), no (failed)' not in r[2]:
        fail(f'cli --strict: {r}')
    m = laws(TMP / 'strict.proofs.json')
    if (m['no'].get('witness'), m['no'].get('witness_kind')) != ({'x': 255}, 'false'):
        fail(f'cli: witness {m["no"]}')
    g = write('open.clvr', 'law open_(x: U8): x == x\n')
    if (native('prove', g)[0], native('prove', g, '--strict')[0]) != (0, 4):
        fail('cli: an unproven law fails only with --strict')
    # the order and the bytes do not depend on --jobs
    outs = set()
    for j in (1, 2, 6):
        r = native('prove', 'lib/isa/src/x64.clvr', '-o', TMP / 'jobs.json', '--jobs', j)
        outs.add((r[0], r[1], (TMP / 'jobs.json').read_text()))
    if len(outs) != 1: fail('cli: --jobs changes the output')
    # a package
    shutil.copytree('lib/isa', TMP / 'isa')
    for m in (TMP / 'isa/src').glob('*.proofs.json'): m.unlink()
    r = native('prove', TMP / 'isa')
    made = sorted(p.name for p in (TMP / 'isa/src').glob('*.proofs.json'))
    if r[0] != 0 or made != sorted(p.name for p in Path('lib/isa/src').glob('*.proofs.json')):
        fail(f'cli: the package: exit {r[0]}, {made} {r[2][:300]}')
    src = Path('lib/cleverc/src/cli_prove.clvr').read_text()
    if f'pvLeanVersion: Bytes = b"{Path("lean-toolchain").read_text().strip().split(":v")[1]}"' not in src:
        fail('cli: pvLeanVersion is not the Lean of lean-toolchain')
    print('cli: --strict, --jobs, packages')


def main():
    TMP.mkdir(parents=True)
    begin = time.time()
    try:
        for name, f in [('parity', parity), ('manifests', manifests), ('cex', cex), ('random', random_laws), ('programs', programs), ('mutants', mutants),
                        ('lrat', lrat), ('fallback', fallback), ('cli', cli)]:
            if ONLY is None or name in ONLY:
                f()
        stray = [str(p) for p in TMP.rglob('*.tmp*')]
        if stray: fail(f'files left behind: {stray[:5]}')
    finally:
        if '--keep' not in sys.argv: shutil.rmtree(TMP, ignore_errors=True)
    for n in notes: print('note:', n)
    print(f'prove_native: {"FAILED, " + str(len(fails)) + " problems" if fails else "PASS"} ({time.time() - begin:.0f} s)')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
