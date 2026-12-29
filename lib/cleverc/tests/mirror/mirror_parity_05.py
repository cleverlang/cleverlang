#!/usr/bin/env python3
"""Compare `cleverc` with the Lean `clever` of this checkout, byte for byte.

Every tests/cases/*.clvr and tests/io/*.clvr goes through both compilers, unoptimized (--no-opt)
and optimized (--standalone-opt):

  check   `clever check` and `cleverc check` accept and reject the same programs
  lib     .flow and .ll of the module (`cleverc both`)
  exe     .flow and .ll of the executable with its runtime (`cleverc bundle`), for tests/io
  self    .flow and .ll of the source of cleverc, a package of many files (not run by default)
  matrix  programs built by {cleverc, Lean} x {nat, llvm} run alike

The reference .flow and .ll come from tests/flow/Golden.lean, linked with the objects of
.lake/build: the CLI of `clever` prints Flow as text, not in the encoding `cleverc` writes. Run
`lake build` first. Exits 1 on any difference; the outputs that differ stay in --work.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from filecmp import cmp
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

CLEVERC = Path(__file__).resolve().parents[2]
ROOT = CLEVERC.parents[1]
TARGETS = ("darwin-arm64", "linux-arm64", "linux-x86_64")
MODES = {"no-opt": "--no-opt", "standalone-opt": "--standalone-opt"}
# Programs of tests/io that run without input files, sockets or a clock, and small ones made here.
MATRIX_IO = ("cap_siblings", "cap_tuple", "hello", "ledger", "moves", "print_string", "u128_edges", "wc")
MATRIX = {
    "arith": """fun main(io: Io) {
  var h = 14695981039346656037u64
  for (i in 0u64 until 1000) { h = (h ^ i) *% 1099511628211u64 }
  io.out.println("$h")
}
""",
    "continue": """fun pick(x: U64): U64? = if (x % 3 == 0) null else Some(x)
fun main(io: Io) {
  var sum = 0u64
  for (i in 0u64 until 20) {
    if (i % 5 == 0) { continue }
    val x = pick(i)
    if (x == null) { continue }
    if (x > 17) { break }
    sum += x
  }
  io.out.println("$sum")
}
""",
    "elvis": """fun pick(x: U64): U64? = if (x > 6) null else Some(x)
fun total(n: U64): U64 {
  var sum = 0u64
  for (i in 0u64 until n) { sum += pick(i) ?: break }
  val last = pick(n) ?: return sum
  sum + last
}
fun main(io: Io) { io.out.println("${total(4)} ${total(100)}") }
""",
    "strings": """fun main(io: Io) {
  var b = Bytes()
  for (i in 0u64 until 26) { b.push(97u8 + i.truncU8()) }
  io.out.println(String(b))
}
""",
    "status": """fun main(io: Io): U8 {
  io.out.println("before")
  7u8
}
""",
}


# Golden.lean writes the secret parameters behind every function; Serial does so itself since 0.5.
TWICE = "pushIds (encodeFuncInto id primText b f) f.secretParams"


ESCAPE = {b"n": b"\n", b"t": b"\t", b"r": b"\r", b"0": b"\0"}


def literals(c):
    """The bytes of the C strings in c, one after another."""
    unescape = lambda m: bytes([int(m[1][1:], 16)]) if m[1][0] == 120 else ESCAPE.get(m[1], m[1])
    parts = re.findall(rb'"((?:[^"\\\n]|\\.)*)"', c)
    return b"\0".join(re.sub(rb"\\(x[0-9a-fA-F]{2}|.)", unescape, x) for x in parts)


def embedding(work, env, objects):
    """Lake does not rebuild a module when a file it embeds with include_str changes, so the reference
    could carry an old lib/std. Such modules are compiled again here; .lake stays as it is."""
    out = []
    for o in objects:
        name = o.relative_to(ROOT / ".lake/build/ir").as_posix().removesuffix(".c.o.export")
        src, built = ROOT / f"{name}.lean", ROOT / f".lake/build/ir/{name}.c"
        files = re.findall(r'include_str\s+"([^"]+)"', src.read_text()) if src.exists() else []
        held = literals(built.read_bytes()) if files else b""
        if any((src.parent / f).read_bytes() not in held for f in files):
            c = work / (name.replace("/", ".") + ".c")
            subprocess.run(["lean", "--setup", built.with_suffix(".setup.json"), "-c", c, src], cwd=ROOT, env=env, check=True)
            o = c.with_suffix(".o")
            subprocess.run(["leanc", "-c", "-o", o, c], cwd=ROOT, env=env, check=True)
            print(f"reference: {name} compiled again, a file it embeds has changed since .lake/build", flush=True)
        out.append(o)
    return out


def oracle(work):
    """tests/flow/Golden.lean with the objects of .lake/build, linked once for each build of them."""
    objects = sorted((ROOT / ".lake/build/ir/Clever").rglob("*.c.o.export"))
    if not objects:
        raise SystemExit("run `lake build` first: .lake/build has no objects")
    source = (CLEVERC / "tests/flow/Golden.lean").read_text()
    source = source.replace(TWICE, "encodeFuncInto id primText b f")
    lean, c, exe = work / "Golden.lean", work / "Golden.c", work / "oracle"
    embedded = [p for d in ("lib/std", "runtime") for p in (ROOT / d).rglob("*") if p.is_file()]
    newest = max(p.stat().st_mtime for p in objects + embedded)
    if exe.exists() and exe.stat().st_mtime > newest and lean.exists() and lean.read_text() == source:
        return exe
    lean.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    subprocess.run(["lean", "-c", c, lean], cwd=ROOT, env=env, check=True)
    subprocess.run(["leanc", "-o", exe, c, *embedding(work, env, objects)], cwd=ROOT, env=env, check=True)
    return exe


def run(cmd, seconds=120, **kw):
    try:
        p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, timeout=seconds, **kw)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, b"", b"timeout"


def last(text):
    lines = text.decode(errors="replace").strip().splitlines()
    return lines[-1][:200] if lines else "no message"


def plus(stem, ext):
    """with_suffix would take the `.gen` of `macro_fields.gen` for a suffix."""
    return stem.with_name(stem.name + ext)


def rel(p):
    """cleverc opens files beneath its root, the current directory."""
    return Path(p).relative_to(ROOT)


def crashed(code, log):
    return code not in (0, 1) or (code == 1 and (not log.strip() or log.startswith(b"trap")))


class Parity:
    def __init__(self, o):
        self.o, self.bad = o, 0
        self.pool = ThreadPoolExecutor(o.jobs)
        cases, io = (sorted((ROOT / "tests" / d).glob("*.clvr")) for d in ("cases", "io"))
        self.sources = [p for p in cases + io if re.search(o.only, p.stem)]
        k, n = o.shard
        self.sources = self.sources[k - 1::n]
        self.io = {p for p in io}

    def differ(self, *what):
        self.bad += 1
        print("DIFF", *what, flush=True)

    # accept and reject

    def check(self):
        def one(p):
            lean = run([self.o.lean, "check", p.relative_to(ROOT)])
            new = run([self.o.compiler, "check", p.relative_to(ROOT), "--toolchain", "."])
            return p, lean, new

        count = Counter()
        for p, lean, new in self.pool.map(one, self.sources):
            name = p.relative_to(ROOT / "tests")
            if crashed(new[0], new[1] + new[2]):
                self.differ("check", name, f"cleverc exit {new[0]}: {last(new[1] + new[2])}")
                continue
            if (lean[0] == 0) != (new[0] == 0):
                self.differ("check", name, f"Lean {'accepts' if lean[0] == 0 else 'rejects: ' + last(lean[2] + lean[1])},",
                            f"cleverc {'accepts' if new[0] == 0 else 'rejects: ' + last(new[2] + new[1])}")
                continue
            count["accepted" if new[0] == 0 else "rejected"] += 1
            if p.name.startswith("err_") and new[0] == 0:
                count["err_* accepted by both (rejected later)"] += 1
        same = count["accepted"] + count["rejected"]
        print(f"check: {same}/{len(self.sources)} decisions identical ({dict(count)})", flush=True)

    # .flow and .ll

    def references(self, d, target, mode, rows):
        """{stem: accepted} of the Lean side."""
        flags = ["--no-opt"] if mode == "no-opt" else []

        def batch(k):
            part = rows[k::self.o.jobs]
            manifest = d / f"batch{k}"
            manifest.write_text("".join(f"{p.relative_to(ROOT)}\t{stem}\t{kind}\n" for p, stem, kind in part))
            code, out, err = run([self.oracle, target, manifest, *flags], 3600,
                                 env=dict(os.environ, CLEVER_TOOLCHAIN=str(ROOT)))
            if code != 0:
                raise SystemExit(f"the reference failed on {manifest}: {last(err + out)}")

        list(self.pool.map(batch, range(self.o.jobs)))
        return {stem: plus(stem, ".flow").exists() and plus(stem, ".ll").exists()
                for _, stem, _ in rows}

    def bytes(self, target, mode):
        d = self.o.work / target / mode
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir(parents=True)
        rows = []
        if "bytes" in self.o.parts:
            rows += [(p, d / f"lean-{p.parent.name}-{p.stem}", "lib") for p in self.sources]
            rows += [(p, d / f"lean-exe-{p.stem}", "exe") for p in self.sources if p in self.io]
        if "self" in self.o.parts:
            rows.append((CLEVERC / "src/main.clvr", d / "lean-self", "self"))
        accepted = self.references(d, target, mode, rows)

        def one(row):
            p, stem, kind = row
            new = stem.with_name(stem.name.replace("lean-", "new-", 1))
            code, out, err = run([self.o.compiler, "bundle" if kind == "exe" else "both", rel(p), "-o", rel(new),
                                  "--toolchain", ".", "--platform", target, MODES[mode]], 1800 if kind == "self" else 120)
            same = {}
            if code == 0 and accepted[stem]:
                for ext in (".flow", ".ll"):
                    a, b = plus(stem, ext), plus(new, ext)
                    same[ext] = b.exists() and cmp(a, b, shallow=False)
                    if same[ext]:
                        a.unlink()
                        b.unlink()
            return row, code, out + err, same

        count = {k: Counter() for k in ("lib", "exe", "self")}
        for (p, stem, kind), code, log, same in self.pool.map(one, rows):
            name, n = f"{target} {mode} {kind} {p.relative_to(ROOT if kind == 'self' else ROOT / 'tests')}", count[kind]
            if crashed(code, log):
                self.differ(name, f"cleverc exit {code}: {last(log)}")
            elif (code == 0) != accepted[stem]:
                self.differ(name, "Lean accepts, cleverc rejects: " + last(log) if code else "Lean rejects, cleverc accepts")
            elif code != 0:
                n["rejected"] += 1
            else:
                n["accepted"] += 1
                if p.name.startswith("err_"):
                    self.differ(name, "both accept a negative test")
                for ext, ok in same.items():
                    n[ext] += ok
                    if not ok:
                        self.differ(name, ext)
        for kind, n in count.items():
            if n:
                k = n["accepted"]
                print(f"{target} {mode} {kind}: {n['.flow']}/{k} .flow byte-identical, {n['.ll']}/{k} .ll byte-identical, "
                      f"{n['rejected']} rejected by both", flush=True)
        self.total["flow"] += sum(n[".flow"] for n in count.values())
        self.total["ll"] += sum(n[".ll"] for n in count.values())
        self.total["pairs"] += sum(n["accepted"] for n in count.values())

    # the programs

    def matrix(self):
        d = self.o.work / "matrix"
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir(parents=True)
        programs = [(ROOT / f"tests/io/{n}.clvr") for n in MATRIX_IO]
        for name, text in MATRIX.items():
            (d / f"{name}.clvr").write_text(text)
            programs.append(d / f"{name}.clvr")
        programs = [p for p in programs if re.search(self.o.only, p.stem)]
        link = CLEVERC / "scripts/link-llvm.sh"

        def build(p, side, backend):
            out = d / f"{p.stem}-{side}-{backend}"
            if side == "lean":
                flag = "--natir" if backend == "nat" else "--llvm"
                return out, run([self.o.lean, "c", rel(p), "--exe", flag, "-o", rel(out)])
            r = run([self.o.compiler, "exe", rel(p), "-o", rel(out), "--toolchain", ".", f"--backend={backend}",
                     "-O2", "--rt-cache", rel(d)])
            if r[0] == 0 and backend == "llvm":
                r = run(["sh", link, "-O2", f"{out}.ll", out])
            return out, r

        def one(p):
            given = p.with_suffix(".in")
            stdin = given.read_bytes() if given.exists() else b""
            seen, skipped = {}, []
            for side in ("cleverc", "lean"):
                for backend in ("nat", "llvm"):
                    out, (code, a, b) = build(p, side, backend)
                    if code != 0:
                        # Lean's own NatIR route has no Fs, Net or argument import; cleverc's has
                        if side == "lean" and backend == "nat" and b"unsupported host import" in a + b:
                            skipped.append(f"lean+nat: {last(b + a)}")
                            continue
                        seen[f"{side}+{backend}"] = ("build", last(b + a))
                        continue
                    seen[f"{side}+{backend}"] = run([out], 60, input=stdin)
            return p, seen, skipped

        n = same = 0
        for p, seen, skipped in self.pool.map(one, programs):
            results = list(seen.values())
            for why in skipped:
                print(f"matrix {p.stem}: not built by {why}")
            n += 1
            if any(r != results[0] for r in results) or results[0][0] in ("build", 124):
                self.differ("matrix", p.stem, seen)
            else:
                same += 1
                self.runs += len(results)
        print(f"matrix: {same}/{n} programs run alike, {self.runs} executables compared", flush=True)

    def main(self):
        o = self.o
        o.work.mkdir(parents=True, exist_ok=True)
        self.total, self.runs = Counter(), 0
        if "check" in o.parts:
            self.check()
        if {"bytes", "self"} & set(o.parts):
            self.oracle = oracle(o.work)
            for target in o.target or TARGETS[:1]:
                for mode in o.mode or MODES:
                    self.bytes(target, mode)
            t = self.total
            print(f"total: {t['flow']}/{t['pairs']} .flow and {t['ll']}/{t['pairs']} .ll byte-identical", flush=True)
        if "matrix" in o.parts:
            self.matrix()
        print("no differences" if not self.bad else f"{self.bad} differences", flush=True)
        return int(self.bad != 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--compiler", type=Path, default=CLEVERC / "out/cleverc-05")
    ap.add_argument("--lean", type=Path, default=ROOT / ".lake/build/bin/clever")
    ap.add_argument("--target", action="append", choices=TARGETS, help="may be repeated; darwin-arm64 if not given")
    ap.add_argument("--parts", type=lambda s: s.split(","), default=["check", "bytes", "matrix"],
                    help="a comma-separated part of check,bytes,self,matrix")
    ap.add_argument("--mode", action="append", choices=MODES, help="may be repeated; both if not given")
    ap.add_argument("--shard", type=lambda s: tuple(map(int, s.split("/"))), default=(1, 1), metavar="K/N",
                    help="every N-th program from the K-th on; give shards that run together their own --work")
    ap.add_argument("--only", default="", help="a regular expression that the file's name contains")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--work", type=Path, default=CLEVERC / "out/parity-05")
    o = ap.parse_args()
    o.compiler, o.lean, o.work = o.compiler.resolve(), o.lean.resolve(), o.work.resolve()
    return Parity(o).main()


if __name__ == "__main__":
    sys.exit(main())
