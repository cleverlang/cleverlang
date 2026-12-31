#!/usr/bin/env python3
"""Run time of the nat backend against LLVM on real programs, both through cleverc.

Every program is built four ways: `cleverc exe --backend=nat` at -O2 and -O3, and `cleverc bundle`
with scripts/link-llvm.sh at -O2 and -O3. All four must print the same bytes and exit alike (files a
program writes count as output) before anything is timed. Then --rounds interleaved rounds run every
build once, starting with a different one each time.

Times are CPU time and cycles of the process, from `/usr/bin/time -l`. On a machine with other work
the wall clock says little; cycles repeat to about 2%. The medians of cycles make the ratios
(nat / LLVM at the same level; below 1.00 nat is faster). Wall time is reported next to them.

    python3 tests/natir/bench_nat_vs_llvm.py                       # everything
    python3 tests/natir/bench_nat_vs_llvm.py --only json,chacha    # some programs
    python3 tests/natir/bench_nat_vs_llvm.py --compiler A --baseline B   # nat of B next to nat of A

Programs of neighbour repositories (clever-json, clever-solc, ...) are found in $CLEVER_PROJECTS or the
nearest directory above that has them, and are skipped, by name, when missing.

On Linux there is no `time -l`: the CPU time comes from wait4, and where the machine shows no cycle counter
(most virtual machines) the ratios are of CPU time, the least of the rounds, because other work on the machine
only ever adds to it."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
LEVELS = ["-O2", "-O3"]
LINUX = sys.platform.startswith("linux")
os.environ["PATH"] = f"{os.environ.get('LLVM_BIN', '/opt/homebrew/opt/llvm/bin')}:{os.environ['PATH']}"

# ---- drivers: the libraries on inputs large enough to time, results printed ----
CRYPTO = """import std.*
import crypto.*

fun show(out: &mut Out, b: &Bytes) {
  var h = 0xcbf29ce484222325u64
  for (i in 0u64 until b.len) { h = (h ^ b[i].toU64()) *% 0x100000001b3u64 }
  out.printU64(h)
}
partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val n = 262144u64
  var msg = Bytes.zeros(n)
  for (i in 0u64 until n) { msg[i] = (i *% 131u64 +% (i >> 7)).truncU8() }
  var key: Array<Secret<U8>, 32> = [7; 32]
  var nonce: Array<U8, 12> = [3; 12]
  val aad = b"header"
  var ct = Bytes.zeros(n)
  var tag: Array<U8, 16> = [0; 16]
  for (r in 0u64 until 48u64) {
    nonce[0] = r.truncU8()
    chacha20poly1305_seal(ct, tag, key, nonce, aad, msg)
    msg[r] = tag[0]
  }
  show(out, ct)
  for (i in 0u64 until 16u64) { out.printU64(tag[i].toU64()) }
  var pk: Array<U8, 32> = [0; 32]
  var k: Array<Secret<U8>, 32> = [9; 32]
  for (r in 0u64 until 200u64) {
    k[1] = r.truncU8()
    k[2] = pk[5]
    x25519_base(pk, k)
  }
  for (i in 0u64 until 32u64) { out.printU64(pk[i].toU64()) }
  var d: Array<U8, 32> = [0; 32]
  for (r in 0u64 until 24u64) {
    sha3_256(d, msg)
    msg[r] = d[0]
  }
  for (i in 0u64 until 32u64) { out.printU64(d[i].toU64()) }
  for (r in 0u64 until 24u64) {
    val h = blake2b(msg, 64u64)
    msg[r] = h[0]
  }
  show(out, msg)
  0u8
}
"""
JSON = """import std.io.*
import json.*

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val src = fs.readFile(b"gsoc") ?: return 2u8
  var idx = Buf<U32>.zeros(clever_json_idx_size(src.len))
  var stack = Buf<U64>.zeros(clever_json_stack_size())
  var dst = Bytes.zeros(clever_json_minify_size(src.len))
  var n = 0u64
  for (r in 0u64 until 40u64) {
    if (clever_json_validate(src, idx, stack) != 0) { return 3u8 }
    n = clever_json_minify(src, dst)
    if (clever_json_is_error(n)) { return 4u8 }
  }
  out.write(dst.sub(0, n))
  0u8
}
"""
MARKDOWN = """import std.io.*
import markdown.*

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val src = fs.readFile(b"spec") ?: return 2u8
  var ws = Buf<U32>.zeros(clever_md_ws_size(src.len))
  var arenaBuf = Bytes.zeros(clever_md_arena_size(src.len))
  var dst = Bytes.zeros(8 * src.len + 65536)
  var n = 0u64
  for (r in 0u64 until 40u64) {
    n = clever_md_to_html(src, dst, arenaBuf, ws, 0u32)
    if (clever_md_is_error(n)) { return 3u8 }
  }
  out.write(dst.sub(0, n))
  0u8
}
"""
UNZSTD = """import std.io.*
import zstd.*

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val src = fs.readFile(b"book.zst") ?: return 2u8
  var dst = Bytes.zeros(clever_zstd_get_frame_content_size(src))
  var ws = Bytes.zeros(clever_zstd_dctx_size())
  var n = 0u64
  for (r in 0u64 until 60u64) {
    n = clever_zstd_decompress_ws(dst, src, ws)
    if (clever_zstd_is_error(n)) { return 3u8 }
  }
  out.write(dst.sub(0, n))
  0u8
}
"""
ZSTD = """import std.io.*
import zstd.*

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val src = fs.readFile(b"book") ?: return 4u8
  var dst = Bytes.zeros(clever_zstd_compress_bound(src.len))
  var ws = Bytes.zeros(clever_zstd_cctx_size(3i32, src.len))
  var n = 0u64
  for (r in 0u64 until 12u64) {
    n = clever_zstd_compress_ws(dst, src, 3i32, false, ws)
    if (clever_zstd_is_error(n)) { return 5u8 }
  }
  out.write(dst.sub(0, n))
  0u8
}
"""
EVM = """import std.io.*
import evm.*

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  var src = fs.readFile(b"book") ?: return 2u8
  var words = Buf<U64>.zeros(4)
  for (r in 0u64 until 60u64) {
    clever_evm_keccak256(src, words)
    src[r] = words[0].truncU8()
  }
  for (i in 0u64 until 4) { out.printU64(words[i]) }
  0u8
}
"""
PQ = """import pq.*

fun main(io: Io): U8 {
  var ek: Array<U8, 1184> = [0; 1184]
  var dk: Array<Secret<U8>, 2400> = [0; 2400]
  var d: Array<Secret<U8>, 32> = [0; 32]
  var z: Array<Secret<U8>, 32> = [7; 32]
  for (i in 0u64 until 6000) {
    d[0] = i.truncU8()
    d[1] = (i >> 8).truncU8()
    pq_mlkem768_keygen_internal(ek, dk, d, z)
    if (!pq_mlkem768_check_ek(ek)) { return 3u8 }
    if (i % 100 == 0) { io.out.printU64(ek[i % 1184].toU64()) }
  }
  0u8
}
"""


class Program:
    """src: a path below ROOT ("repo:..."), below the projects ("proj:...") or a driver's text (with
    lib = its package, project directory)."""

    def __init__(self, name, what, src, args=(), lib=None, stdin=None, files=(), out=(), line=None, prepare=None):
        self.name, self.what, self.src, self.args, self.lib = name, what, src, list(args), lib
        self.stdin, self.files, self.out, self.line, self.prepare = stdin, files, out, line, prepare


def ledger(n):
    x, out = 12345, []
    for _ in range(n):
        x = (x * 1103515245 + 12345) & 0x7FFFFFFF
        k = x >> 8
        out.append([f"0 {k % 4} {k % 9973}", f"1 {k % 4} {(k >> 4) % 4} {k % 499}", "2", f"3 {k % 4}"][(k >> 9) % 4])
    return ("\n".join(out) + "\n").encode()


def sql(n):
    x, out = 1, ["create table t(id integer primary key, k integer, s text);", "begin;"]
    for i in range(n):
        x = (x * 1103515245 + 12345) & 0x7FFFFFFF
        out.append(f"insert into t values({i}, {(x >> 8) % 1000}, 'row {x >> 4} text');")
    out += ["commit;", "select count(*), sum(k), min(s), max(s) from t;"]
    out += [f"select count(*), sum(id) from t where k > {q * 90} and s like '%{q}%';" for q in range(10)]
    out += ["select k, count(*) from t group by k order by 2 desc, 1 limit 20;"]
    return "\n".join(out).encode()


def programs():
    kernels = "lib/nat/bench/kernels"
    many = [f"clever-solc/bench/big/UniswapV4PoolManager{a}_{b}.sol" for a in (10, 11) for b in range(10)]
    return [
        Program("sha256", "SHA-256 of 48 MiB (verified-silicon)", "repo:examples/verified-silicon/sha256.clvr", ["bench", "48"], line=1),
        Program("crypto", "ChaCha20-Poly1305, X25519, SHA-3, BLAKE2b (lib/crypto)", CRYPTO, lib=("crypto", "@lib/crypto")),
        Program("json", "validate + minify, 40 rounds of gsoc-2018", JSON, lib=("json", "clever-json"), files=["gsoc"]),
        Program("markdown", "SPEC-v3.md to HTML, 40 rounds", MARKDOWN, lib=("markdown", "clever-markdown"), files=["spec"]),
        Program("unzstd", "decompress Sherlock Holmes, 60 rounds", UNZSTD, lib=("zstd", "clever-zstd"), files=["book.zst"]),
        Program("zstd", "compress it at level 3, 12 rounds", ZSTD, lib=("zstd", "clever-zstd"), files=["book"]),
        Program("evm", "Keccak-256 of 60 books", EVM, lib=("evm", "clever-evm/src"), files=["book"]),
        Program("pq", "6000 ML-KEM-768 key generations", PQ, lib=("pq", "clever-pq")),
        Program("solc", "clever-solc: 20 pool managers", "proj:clever-solc/src/main.clvr",
                ["compile", *many, "--out-dir", "@out"], out=["out"]),
        Program("sqlite", "clever-sqlite: 20000 inserts, scans, group by", "proj:clever-sqlite/src/main.clvr", ["@work/db.sqlite"],
                stdin=lambda: sql(20000), out=["db.sqlite"]),
        Program("git", "clever-git: diff of two commits, 400 files", "proj:clever-git/src/main.clvr", ["@git"], prepare="git"),
        Program("natc", "lib/nat compiles lib/nat's kernels to -O2 images", "repo:lib/nat/src/main.clvr", ["@natir"], out=["image"], prepare="natir"),
        Program("cleverc", "cleverc builds lib/nat, --jobs 1", "repo:lib/cleverc/src/main.clvr",
                ["exe", "lib/nat/src/main.clvr", "-o", "@out/nat", "--backend=nat", "-O2", "--toolchain", ".", "--jobs", "1"], out=["out"]),
        Program("arena", "200000 arenas (mem_arena_stress)", "repo:tests/cleverlibc/mem_arena_stress.clvr"),
        Program("arenas", "tests/heap/arena", "repo:tests/heap/arena/exe.clvr"),
        Program("ledger", "300000 commands through Io and Storage", "repo:tests/io/ledger.clvr", stdin=lambda: ledger(300000)),
        *[Program("k." + k, w, f"repo:{kernels}/{k}.clvr") for k, w in [
            ("vec", "sum, dot, saxpy"), ("bytes", "byte scans"), ("field", "2^255-19 multiply"), ("chacha", "ChaCha20 blocks"),
            ("sha256", "SHA-256 blocks"), ("control", "search, quicksort, sieve"), ("matmul", "F32 matrix product")]],
    ]


class Bench:
    def __init__(self, o):
        self.o = o
        self.projects = self.find_projects()
        self.base = self.projects if self.projects else ROOT      # cleverc reads below its directory
        self.root = os.path.relpath(ROOT, self.base)
        self.work = o.work.resolve()
        self.images = self.work / "llvm"       # LLVM's images by the hash of their module, kept between runs
        self.images.mkdir(parents=True, exist_ok=True)
        for d in self.work.iterdir():
            if d != self.images:
                shutil.rmtree(d) if d.is_dir() else d.unlink()
        (self.work / "data").mkdir()
        self.builds = [("nat", l) for l in LEVELS] + [("llvm", l) for l in LEVELS]
        self.llvm = subprocess.run(["opt", "--version"], capture_output=True).stdout + (ROOT / "lib/cleverc/scripts/link-llvm.sh").read_bytes()
        self.compilers = {"nat": o.compiler.resolve(), "llvm": o.compiler.resolve()}
        if o.baseline:
            self.builds = [("base", l) for l in LEVELS] + self.builds
            self.compilers["base"] = o.baseline.resolve()

    def find_projects(self):
        given = os.environ.get("CLEVER_PROJECTS")
        for d in [Path(given).resolve()] if given else ROOT.parents:
            if (d / "clever-json").is_dir() and ROOT.is_relative_to(d):
                return d
        return None

    def data(self):
        d, p = self.work / "data", self.projects
        shutil.copy(ROOT / "docs/spec/SPEC-v3.md", d / "spec")
        if p:
            for a, b in [("bench-corpora/sherlock/sherlock.txt", "book"),
                         ("clever-json/deps/simdjson-data/jsonexamples/gsoc-2018.json", "gsoc")]:
                if (p / a).exists():
                    shutil.copy(p / a, d / b)
        if (d / "book").exists() and shutil.which("zstd"):
            subprocess.run(["zstd", "-3", "-q", "-f", d / "book", "-o", d / "book.zst"], check=True)

    def source(self, p):
        """the source below self.base, or None with a reason"""
        for f in p.files:
            if not (self.work / "data" / f).exists():
                return None, f"no {f}"
        if p.src.startswith("repo:"):
            s = ROOT / p.src[5:]
        elif p.src.startswith("proj:"):
            if not self.projects:
                return None, "no neighbour projects"
            s = self.projects / p.src[5:]
        else:
            pkg, where = p.lib
            lib = ROOT / where[1:] if where[0] == "@" else self.projects / where if self.projects else None
            if not lib or not (lib / "clever.toml").exists():
                return None, f"no {where}"
            d = self.work / "src" / p.name
            d.mkdir(parents=True)
            (d / "clever.toml").write_text(f'[deps]\n{pkg} = {{ path = "{os.path.relpath(lib, d)}" }}\n'
                                           f'std = {{ path = "{os.path.relpath(ROOT / "lib/std", d)}" }}\n')
            s = d / "main.clvr"
            s.write_text(p.src)
        return (s, "") if s.exists() else (None, f"no {s}")

    def build(self, p, src, b):
        side, level = b
        exe = self.work / "bin" / f"{p.name}.{side}{level}"
        exe.parent.mkdir(exist_ok=True)
        rel = lambda x: os.path.relpath(x, self.base)
        cc = self.compilers[side]
        if side != "llvm":
            # (the compiled runtime is cached under a name that need not change with the compiler)
            rt = self.work / "rt" / hashlib.sha256(Path(cc).read_bytes()).hexdigest()[:16]
            rt.mkdir(parents=True, exist_ok=True)
            cmds = [[cc, "exe", rel(src), "-o", rel(exe), "--backend=nat", level, "--toolchain", self.root, "--jobs", "4", "--rt-cache", rel(rt)]]
        else:
            cmds = [[cc, "bundle", rel(src), "-o", rel(exe) + ".m", "--toolchain", self.root],
                    ["sh", ROOT / "lib/cleverc/scripts/link-llvm.sh", level, f"{exe}.m.ll", exe]]
        cpu, kept = 0.0, None
        for c in cmds:
            if side == "llvm" and c is cmds[1]:
                kept = self.images / hashlib.sha256(self.llvm + level.encode() + Path(f"{exe}.m.ll").read_bytes()).hexdigest()[:24]
                if kept.exists():
                    shutil.copy(kept, exe)
                    cpu += float(kept.with_suffix(".cpu").read_text())
                    break
            r = self.timed(c, self.base)
            if r["code"]:
                return None, r["err"].decode(errors="replace").strip()[:200] or r["out"].decode(errors="replace").strip()[:200]
            cpu += r["cpu"]
            if kept:
                kept.with_suffix(".cpu").write_text(str(r["cpu"]))
                shutil.copy(exe, kept)
        for x in (".m.ll", ".m.flow"):
            Path(str(exe) + x).unlink(missing_ok=True)
        exe.chmod(0o755)
        return exe, cpu

    def timed(self, cmd, cwd, stdin=None):
        import tempfile
        if LINUX:
            with tempfile.TemporaryFile(dir=self.work) as i, tempfile.TemporaryFile(dir=self.work) as o, tempfile.TemporaryFile(dir=self.work) as e:
                i.write(stdin or b"")
                i.seek(0)
                t = time.perf_counter()
                p = subprocess.Popen([*map(str, cmd)], cwd=cwd, stdin=i, stdout=o, stderr=e)
                _, status, u = os.wait4(p.pid, 0)
                wall = time.perf_counter() - t
                p.returncode = os.waitstatus_to_exitcode(status)
                o.seek(0)
                e.seek(0)
                cpu = u.ru_utime + u.ru_stime
                return {"code": p.returncode, "out": o.read(), "err": e.read(), "wall": wall, "cpu": cpu, "cycles": cpu * 1e9, "insts": 0.0}
        with tempfile.NamedTemporaryFile(dir=self.work) as t:
            r = subprocess.run(["/usr/bin/time", "-l", "-o", t.name, *map(str, cmd)], cwd=cwd, input=stdin, capture_output=True,
                               stdin=None if stdin is not None else subprocess.DEVNULL, timeout=300)
            s = Path(t.name).read_text()
        num = lambda pat: float(m.group(1)) if (m := re.search(pat, s)) else 0.0
        return {"code": r.returncode, "out": r.stdout, "err": r.stderr, "wall": num(r"([\d.]+) real"),
                "cpu": num(r"([\d.]+) user") + num(r"([\d.]+) sys"), "cycles": num(r"(\d+)\s+cycles elapsed"),
                "insts": num(r"(\d+)\s+instructions retired")}

    def prepare(self, p):
        if p.prepare == "git":
            g = self.work / "repo"
            g.mkdir()
            run = lambda *a: subprocess.run(["git", "-c", "user.name=b", "-c", "user.email=b@example.invalid", *a], cwd=g, check=True, capture_output=True)
            text = (ROOT / "docs/spec/SPEC-v3.md").read_text().splitlines()
            run("init", "-q")
            for i in range(400):
                (g / f"d{i % 20}").mkdir(exist_ok=True)
                (g / f"d{i % 20}/f{i}.txt").write_text("\n".join(text[i:i + 300]) + "\n")
            run("add", "-A")
            run("commit", "-q", "-m", "one")
            for i in range(0, 400, 2):
                (g / f"d{i % 20}/f{i}.txt").write_text("\n".join(x for q, x in enumerate(text[i:i + 300]) if q % 17) + "\n")
            run("commit", "-q", "-a", "-m", "two")
        elif p.prepare == "natir":
            src = [self.o.compiler.resolve(), "natir", "lib/nat/bench/kernels/control.clvr", "-o", os.path.relpath(self.work / "k.natir", ROOT), "--toolchain", "."]
            subprocess.run(src, cwd=ROOT, check=True, capture_output=True)

    def instructions(self, p, exe):
        """instructions executed, counted by valgrind (for a machine whose counters cannot be read), or 0"""
        log = self.work / f"count.{exe.name}"
        r = self.run(p, exe, f"count.{exe.name}.d", [self.o.valgrind, "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", f"--log-file={log}"])
        m = re.search(r"I\s+refs:\s+([\d,]+)", log.read_text()) if log.exists() else None
        return float(m[1].replace(",", "")) if m and r["code"] == 0 else 0.0

    def run(self, p, exe, name="run", under=()):
        w = self.work / name
        shutil.rmtree(w, ignore_errors=True)
        (w / "out").mkdir(parents=True)
        cwd, args = w, []
        if p.files:
            cwd = self.work / "data"
        elif p.src.startswith("proj:clever-solc"):
            cwd = self.projects
        elif p.name == "cleverc" or p.prepare == "natir":
            cwd = ROOT
        rel = lambda x: os.path.relpath(x, cwd)
        for a in p.args:
            if a == "@out" or a.startswith("@out/"):
                args.append(rel(w / a[1:]))
            elif a.startswith("@work/"):
                args.append(rel(w / a[6:]))
            elif a == "@git":
                cwd = self.work / "repo"
                args += ["diff", "HEAD~1", "HEAD"]
            elif a == "@natir":
                args += ["compile-ir", rel(self.work / "k.natir"), "-o", rel(w / "image"), "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr"]
            else:
                args.append(a)
        r = self.timed([*under, exe, *args], cwd, p.stdin() if p.stdin else None)
        h = hashlib.sha256(b"%d\0" % r["code"])
        out = b"\n".join(r["out"].split(b"\n")[:p.line]) if p.line else r["out"]
        h.update(out + b"\0" + r["err"])
        for o in p.out:
            for f in sorted((w / o).rglob("*")) if (w / o).is_dir() else [w / o]:
                if f.is_file():
                    h.update(f.name.encode() + b"\0" + f.read_bytes())
        r["hash"] = h.hexdigest()
        return r


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--compiler", type=Path, default=ROOT / "lib/cleverc/out/cleverc-05")
    ap.add_argument("--baseline", type=Path, help="another cleverc; its nat builds are timed too")
    ap.add_argument("--only", help="programs, separated by commas")
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--valgrind", help="path of valgrind: count the instructions of each program too (cleverc is left out: minutes each)")
    ap.add_argument("--jobs", type=int, default=4, help="builds at a time (runs are one at a time)")
    ap.add_argument("--work", type=Path, default=ROOT / "out/bench-nat-vs-llvm")
    ap.add_argument("--json", type=Path, help="write all samples here")
    o = ap.parse_args()
    b = Bench(o)
    b.data()
    todo, skipped = [], []
    for p in programs():
        if o.only and p.name not in o.only.split(","):
            continue
        src, why = b.source(p)
        if src:
            todo.append((p, src))
        else:
            skipped.append(f"{p.name}: {why}")
    bad = []
    with ThreadPoolExecutor(o.jobs) as ex:
        built = {(p.name, x): ex.submit(b.build, p, src, x) for p, src in todo for x in b.builds}
        built = {k: f.result() for k, f in built.items()}
    ready = []
    for p, _ in todo:
        fail = [f"{x[0]} {x[1]}: {built[p.name, x][1]}" for x in b.builds if not built[p.name, x][0]]
        if fail:
            bad.append(f"{p.name} does not build: {fail[0]}")
            continue
        if p.prepare:
            b.prepare(p)
        got = {x: b.run(p, built[p.name, x][0]) for x in b.builds}
        if len({r["hash"] for r in got.values()}) != 1:
            bad.append(f"{p.name}: different output: " + ", ".join(f"{x[0]}{x[1]} exit {r['code']} {r['hash'][:8]}" for x, r in got.items()))
            continue
        if got["llvm", "-O2"]["code"]:
            bad.append(f"{p.name}: exit {got['llvm', '-O2']['code']}: {got['llvm', '-O2']['err'][:200]!r}")
            continue
        ready.append((p, got["llvm", "-O2"]["hash"]))
    samples = {(p.name, x): [] for p, _ in ready for x in b.builds}
    for r in range(o.rounds):
        for p, want in ready:
            for k in range(len(b.builds)):
                x = b.builds[(k + r) % len(b.builds)]
                got = b.run(p, built[p.name, x][0])
                if got["hash"] != want:
                    sys.exit(f"{p.name} {x}: output changed between runs")
                samples[p.name, x].append({k: got[k] for k in ("wall", "cpu", "cycles", "insts")})
    med = lambda n, x, k: (min if LINUX else statistics.median)(s[k] for s in samples[n, x])
    head = [f"{s} {l}" for s, l in b.builds]
    print(f"CPU ms, least of {o.rounds} interleaved rounds; ratios nat / LLVM of the same level\n" if LINUX else f"Mcycles, median of {o.rounds} interleaved rounds; ratios nat / LLVM of the same level\n")
    print("| program | " + " | ".join(head) + " | O2 ratio | O3 ratio |" + (" before O2 |" if o.baseline else ""))
    print("|---|" + "---:|" * (len(head) + 2 + bool(o.baseline)))
    ratios = {l: [] for l in LEVELS}
    for p, _ in ready:
        row = [f"{med(p.name, x, 'cycles') / 1e6:.0f}" for x in b.builds]
        for l in LEVELS:
            ratios[l].append(med(p.name, ("nat", l), "cycles") / med(p.name, ("llvm", l), "cycles"))
            row.append(f"{ratios[l][-1]:.2f}")
        if o.baseline:
            row.append(f"{med(p.name, ('base', '-O2'), 'cycles') / med(p.name, ('llvm', '-O2'), 'cycles'):.2f}")
        print(f"| {p.name} | " + " | ".join(row) + " |")
    if ready:
        print("| geometric mean |" + " |" * len(head) + "".join(f" {statistics.geometric_mean(ratios[l]):.2f} |" for l in LEVELS) + (" |" if o.baseline else ""))
    print("\nCPU ms (wall ms) of a run; CPU s to build; KB of the image\n")
    print("| program | " + " | ".join(head) + " |\n|---|" + "---:|" * len(head))
    for p, _ in ready:
        print(f"| {p.name} | " + " | ".join(
            f"{med(p.name, x, 'cpu') * 1e3:.0f} ({med(p.name, x, 'wall') * 1e3:.0f}); {built[p.name, x][1]:.2f}; {built[p.name, x][0].stat().st_size // 1024}"
            for x in b.builds) + " |")
    if o.valgrind:
        counted = [p for p, _ in ready if p.name != "cleverc"]
        with ThreadPoolExecutor(o.jobs) as ex:
            count = {(p.name, x): ex.submit(b.instructions, p, built[p.name, x][0]) for p in counted for x in b.builds}
        print("\nMillion instructions of a run (valgrind; - where it cannot run the program)\n")
        print("| program | " + " | ".join(head) + " |\n|---|" + "---:|" * len(head))
        for p in counted:
            print(f"| {p.name} | " + " | ".join(f"{n / 1e6:.1f}" if (n := count[p.name, x].result()) else "-" for x in b.builds) + " |")
    print("\n" + "\n".join(f"- {p.name}: {p.what}" for p, _ in ready))
    for s in skipped:
        print(f"skipped {s}")
    for s in bad:
        print(f"FAIL {s}")
    if o.json:
        o.json.write_text(json.dumps({f"{n} {x[0]}{x[1]}": s for (n, x), s in samples.items()}, indent=1))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
