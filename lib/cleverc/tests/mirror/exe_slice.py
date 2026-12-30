#!/usr/bin/env python3
"""Edits of function bodies on the incremental path (FTL.md, "The slice"): exe_slice.py COMPILER [--work DIR],
from the repository root. After every edit a build with --cache must say and make what one without it does: the
same diagnostics and exit status, the same image (--backend=llvm) or the same output (nat). The table
says which edits the front end takes from a slice (`[slice] used`), which of them with stubs (slice_stub.clvr),
and which need the whole program."""
import argparse, concurrent.futures, os, pathlib, platform, re, subprocess, sys
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--work", default=f"lib/cleverc/out/slice-{os.getpid()}")
opts = ap.parse_args()
C, W = os.path.abspath(opts.compiler), pathlib.Path(opts.work)

# a slice gets stubs only when it would be large
PAD = "".join(f"  // padding {i} so that the bodies behind `main` are too much text for a slice\n" for i in range(500))
MAIN = '''package slicetest
import std.collections.*
data Node(val name: Bytes, val kids: Buf<U64>)
data Tree(val nodes: Buf<Node>, val seen: U64)
fun use(v: &mut Bytes, c: Bytes): U64 {
  v[0] = 9u8
  c.len
}
partial fun big(t: &mut Tree, n: U64): U64 {
PAD  if (n == 0) { return t.nodes.len }
  t.nodes.push(Node(Bytes.zeros(n), Buf<U64>()))
  t.seen += n
  middle(t, n - 1)
}
partial fun middle(t: &mut Tree, n: U64): U64 {
  if (n > 3) { return big(t, n / 2) }
  t.seen + n
}
partial fun look(t: &Tree, i: U64): Bytes {
PAD  if (i >= t.nodes.len) { return b"none" }
  b"some"
}
partial fun keeps(t: &Tree, i: U64): Bytes {
PAD  if (i >= t.nodes.len) { return b"none" }
  t.nodes[i].name.share()
}
partial fun first(t: &Tree): U64? {
PAD  if (t.nodes.len == 0) { return null }
  Some(t.nodes[0].name.len / t.nodes.len)
}
partial fun log(out: &mut Out, what: &Bytes, n: U64) {
PAD  out.println("${String(what.toBuf())} ${100 / (n + 1)}".utf8)
}
partial fun quiet(n: U64): U64 {
PAD  100 / (n + 1)
}
partial fun counted(b: &Buf<Bytes>): U64 {
  var i = b.len
  while (i > 5) { i -= 1 }
  i
}
partial fun borrower(b: &Buf<Bytes>): Bytes {
  var i = b.len
  while (i > 9) { i -= 1 }
  if (i == 0) { return b"q" }
  b"zz"
}
partial fun caller(): U64 {
  var b = Buf<Bytes>()
  b.push(b"abc")
  use(b[0], borrower(b))
}
partial fun work(out: &mut Out): U64 {
  var t = Tree(Buf<Node>(), 0)
  val a = big(t, 9)
  val b = look(t, 0)
  val n = first(t) ?: 0
  t.nodes[0].name[0] = 5u8
  log(out, b, a + n)
  a + b.len
}
@limits(heap = 64 MiB)
partial fun main(io: Io): U8 {
  val n = work(io.out)
  log(io.out, b"main", n)
  io.out.println("${caller()} ${n}".utf8)
  if (n == 1000) { return 3 }
  0
}
'''
USED, STUBS, FULL, ERROR = "used", "stubs", "full", "error"
# name, old text, new text, what the front end does; for an error a part of its message
CASES = [
    ("main", "n == 1000", "n == 1001", STUBS),
    ("a call in main", 'log(io.out, b"main", n)', 'log(io.out, b"main", n + quiet(n))', STUBS),
    ("a function that calls stubs", "a + b.len", "a + b.len + 1", STUBS),
    ("a leaf", "while (i > 9)", "while (i > 8)", USED),
    ("in a recursion", "if (n > 3)", "if (n > 4)", None),
    ("a value kept, seen by no one", "  a + b.len", "  val c = keeps(t, 0)\n  a + b.len + c.len", STUBS),
    ("a comment", "  a + b.len", "  // nothing\n  a + b.len", None),
    ("a type error in main", "n == 1000", "n == true", "type mismatch"),
    ("a syntax error in main", "if (n == 1000) {", "if (n == 1000 {", ERROR),
    ("an unknown name", "a + b.len", "a + bb.len", "bb"),
    ("a moved value", "  a + b.len", "  val c = b\n  a + b.len + c.len", "moved"),
    ("an argument moved twice", "log(out, b, a + n)", "log(out, b, a + use(b, b))", ERROR),
    ("a callee that keeps", "use(b[0], borrower(b))", "use(b[0], b[0].share())", "borrowed by this call"),
    ("a stub that keeps", "  t.nodes[0].name[0] = 5u8", "  val u = use(t.nodes[0].name, keeps(t, 0))", "borrowed by this call"),
    ("a stub that does not", "  t.nodes[0].name[0] = 5u8", "  val u = use(t.nodes[0].name, look(t, 0))", STUBS),
    ("the edited function keeps, a caller minds", '  b"zz"', "  b[0].share()", "borrowed by this call"),
    ("a new recursion through a stub", "  t.seen + n", "  if (n == 99) { return work2(t) }\n  t.seen + n", ERROR),
    ("recursion with a function above", "  while (i > 5) { i -= 1 }", "  while (i > 5) { i -= 1 }\n  if (i == 77) { return caller() }", None),
    ("a capability moved out of a borrow", "  val a = big(t, 9)", "  val o = out\n  val a = big(t, 9)", None),
    ("a plain function calls a partial one", "  c.len\n", "  quiet(c.len)\n", "partial"),
    ("two mistakes", "a + b.len", "a + b.len + zz + yy", ERROR),
    ("a signature", "partial fun quiet(n: U64)", "partial fun quiet(n: U64, m: U64 = 1)", FULL),
    ("a signature that callers miss", "partial fun look(t: &Tree, i: U64)", "partial fun look(t: &Tree, i: U64, j: U64)", ERROR),
    ("partial taken away", "partial fun counted", "fun counted", None),
    ("partial taken away, callers partial", "partial fun main(io", "fun main(io", ERROR),
    ("partial added", "fun use(v", "partial fun use(v", FULL),
    ("suspend added", "partial fun work(", "suspend fun work(", ERROR),
    ("limits", "heap = 64 MiB", "heap = 65 MiB", FULL),
    ("an import more", "import std.collections.*", "import std.collections.*\nimport std.math.*", None),
    ("an import less", "import std.collections.*\n", "", None),
    ("a field", "val seen: U64)", "val seen: U64, val more: U64 = 0)", FULL),
    ("a field with no default", "val seen: U64)", "val seen: U64, val more: U64)", ERROR),
    ("a function more", "partial fun counted", "partial fun fresh(): U64 = 4\npartial fun counted", FULL),
    ("a contract", "partial fun quiet(n: U64): U64 {", "partial fun quiet(n: U64): U64 requires n < 5 {", None),
]
LANES = [["--backend=nat", "--dev"], ["--backend=llvm", "--dev"], ["--backend=llvm", "-O2"]]
if platform.machine() != "arm64" or sys.platform != "darwin": LANES = LANES[1:]

def lane(flags, cases, tag):
    d = W / tag
    (d / "p").mkdir(parents=True)
    (d / "p/clever.toml").write_text('[package]\nname = "slicetest"\n')
    src, bad = d / "p/main.clvr", []
    text = MAIN.replace("PAD", PAD)
    def build(out, *more):
        (d / out).mkdir(exist_ok=True)
        r = subprocess.run([C, "exe", str(src), "-o", str(d / out / "a"), "--toolchain", ".", "--time", *flags, *more], capture_output=True, text=True)
        said = "\n".join(l for l in r.stderr.splitlines() if not re.match(r"\[(time|slice|source|incr|nat|llvm|flow|ticket|cache|pages?)\]", l))
        m = re.search(r"^\[slice\] (.*?): funcs=.* stubs=(\d+)", r.stderr, re.M)
        return r.returncode, said, (m[1], int(m[2])) if m else None
    def run(out):
        r = subprocess.run([str(d / out / "a")], capture_output=True)
        return r.returncode, r.stdout, r.stderr
    def check(name, expect):
        code, said, how = build("i", "--cache", str(d / "c"))
        code2, said2, _ = build("n", "--rt-cache", str(d / "rt"))
        if (code, said) != (code2, said2) if code2 else code: return bad.append(f"{name}: exit {code}, without the cache {code2}\n--- {said[:300]}\n--- {said2[:300]}")
        if code2:
            if expect in (USED, STUBS, FULL): bad.append(f"{name}: {said[:200]}")
            elif expect not in (None, ERROR) and expect not in said: bad.append(f"{name}: another message: {said[:200]}")
            return
        if expect not in (None, USED, STUBS, FULL): return bad.append(f"{name}: no error")
        if run("i") != run("n"): bad.append(f"{name}: another output")
        if "--backend=llvm" in flags and (d / "i/a").read_bytes() != (d / "n/a").read_bytes(): bad.append(f"{name}: another image")
        got = None if how is None else FULL if how[0] != "used" else STUBS if how[1] else USED
        # what small functions cost is part of what callers see at -O2
        if expect and got != expect and not ("-O2" in flags and got == FULL): bad.append(f"{name}: {got} {how}, not {expect}")
    src.write_text(text)
    check("cold", None)
    for name, old, new, expect in cases:
        assert text.count(old) == 1, (name, text.count(old))
        src.write_text(text.replace(old, new)); check(name, expect)
        # back, from what the edit left, error or not
        src.write_text(text); check(f"back from `{name}`", None)
    return [f"{' '.join(flags)}: {b}" for b in bad]

W.mkdir(parents=True)
jobs = [(f, CASES[k::3], f"{i}-{k}") for i, f in enumerate(LANES) for k in range(3)]
with concurrent.futures.ThreadPoolExecutor(4) as pool: bad = sum(pool.map(lambda a: lane(*a), jobs), [])
for b in bad: print("BAD", b)
if not bad: subprocess.run(["rm", "-rf", str(W)])
print(f"{'FAILED' if bad else 'ok'}: {len(CASES)} edits, {len(LANES)} lanes")
sys.exit(bool(bad))
