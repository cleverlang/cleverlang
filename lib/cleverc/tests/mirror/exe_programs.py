#!/usr/bin/env python3
"""Whole programs through `cleverc exe`: tests/io, the SHA-256 KAT suite, the Fs runtime, the
wasm kernels, and what the command promises: one process, signed output, caches, clean errors."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
HOST = "darwin-arm64" if sys.platform == "darwin" else "linux-arm64" if platform.machine() in ("arm64", "aarch64") else "linux-x86_64"
LINUX = {"linux-arm64": "linux/arm64", "linux-x86_64": "linux/amd64"}
# tests/io programs the front end rejects, with a part of its message
KNOWN = {}
STREAMS = """fun main(io: Io) {
  val (out, err, inp, fs, clock, rng, net, args) = io
  var b = Bytes.zeros(21)
  rng.fill(b)
  for (i in 0u64 until b.len) { out.print("${b[i]} ") }
  val x = rng.nextU64()
  out.println("$x")
  out.println("${clock.now()} ${clock.now()}")
  val e = out.error()
  err.println("error $e")
}
"""
DEPTH = """partial fun deep(n: U64, x: U64): U64 {
  if (n == 0u64) { return x }
  val a = deep(n - 1u64, x +% n)
  a *% a +% n
}
partial fun main(io: Io) {
  var n = 1000u64
  while (n < 1000000000u64) {
    if (deep(n, 1u64) != 0u64) { io.out.println("$n") }
    n = n * 2u64
  }
}
"""
KAT = "examples/verified-silicon"


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, timeout=120, **kw)


def need(ok, *what):
    if not ok:
        raise AssertionError(" ".join(str(w)[-600:] for w in what))


class Suite:
    def __init__(self, o):
        self.cc, self.work, self.docker = o.compiler.resolve(), o.work.resolve(), o.docker
        shutil.rmtree(self.work, ignore_errors=True)
        self.work.mkdir(parents=True)

    def build(self, src, name, *flags, ok=True, prefix=(), env=None):
        out = self.work / name
        p = run([*prefix, self.cc, "exe", src, "-o", out.relative_to(ROOT), "--toolchain", ".", *flags], cwd=ROOT, env=env)
        need((p.returncode == 0) == ok, src, flags, "exit", p.returncode, p.stderr.decode())
        return out if ok else p.stderr.decode()

    def command(self, exe, target, cwd=None):
        if target == "wasm32":
            return ["node", HERE / "wasm_host.mjs", exe]
        if target in LINUX and target != HOST:
            at = f"/work/{(cwd or self.work).relative_to(self.work)}"
            return ["docker", "run", "--rm", "-i", "--platform", LINUX[target], "-v", f"{self.work}:/work", "-w", at,
                    "alpine", f"/work/{exe.name}"]
        return [exe]

    def io(self, target, level):
        """tests/io programs: standard output and standard error as written by hand"""
        n = 0
        for given in sorted((ROOT / "tests/io").glob("*.in")):
            if given.stem in KNOWN:
                p = self.build(f"tests/io/{given.stem}.clvr", "known", level, "--platform", target, ok=False)
                need(KNOWN[given.stem] in p, given.stem, p)
                continue
            exe = self.build(f"tests/io/{given.stem}.clvr", f"{given.stem}-{target}{level}", level, "--platform", target)
            p = run(self.command(exe, target), stdin=given.open("rb"))
            need(p.stdout == given.with_suffix(".out").read_bytes(), given.stem, "stdout", p.stdout, p.stderr)
            need(p.stderr == given.with_suffix(".err").read_bytes(), given.stem, "stderr", p.stderr)
            n += 1
        return f"{n} programs, {len(KNOWN)} known front-end gaps"

    def kat(self, target, level):
        """examples/verified-silicon/kat.py on the native program"""
        exe = self.build(f"{KAT}/sha256.clvr", f"sha256-{target}{level}", level, "--platform", target)
        if target != HOST:
            tool = self.work / f"kat-{target}{level}.sh"
            tool.write_text("#!/bin/sh\nexec " + " ".join(f"'{c}'" for c in self.command(exe, target)) + ' "$@"\n')
            tool.chmod(0o755)
            exe = tool
        p = run([sys.executable, ROOT / KAT / "kat.py", exe], cwd=ROOT)
        text = p.stdout.decode()
        got = [tuple(map(int, m)) for m in re.findall(r"(\d+)/(\d+)", text)]
        need(p.returncode == 0 and sum(b for _, b in got) == 489 and all(a == b for a, b in got), text, p.stderr.decode())
        return f"{sum(a for a, _ in got)}/489"

    def files(self, target, level):
        """fs_smoke.clvr prints what the reference compiler's program prints"""
        name = f"fs-{target}{level}"
        exe = self.build((HERE / "fs_smoke.clvr").relative_to(ROOT), name, level, "--platform", target)
        top = self.work / f"{name}.dir"
        root = top / "root"
        (root / "sub").mkdir(parents=True)
        (top / "other").mkdir()
        (top / "secret").write_text("outside")
        (top / "other/b.txt").write_text("other")
        (root / "a.txt").write_text("alpha\n")
        (root / "a.txt").chmod(0o640)
        (root / "sub/b.txt").write_text("bravo")
        for link, to in dict(linkdir="../other", dangling="nowhere", loop="loop").items():
            (root / link).symlink_to(to)
        (root / "link.txt").symlink_to("a.txt")
        (root / "up.txt").symlink_to("../secret")
        p = run(self.command(exe, target, root), cwd=root)
        want = (HERE / "fs_smoke.out").read_text().splitlines()
        if target in LINUX:
            # a symbolic link has no permissions of its own there: lstat says 0777, macOS 0755
            want = [re.sub(r"^kind 3 mode 493 ", "kind 3 mode 511 ", x) for x in want]
        got = p.stdout.decode().splitlines()
        for i, (a, b) in enumerate(zip(want, got)):
            need(a == b, f"line {i + 1}: expected {a!r}, got {b!r}")
        need(p.returncode == 0 and len(got) == len(want), "exit", p.returncode, len(got), "lines", p.stderr)
        need(sorted(x.name for x in top.iterdir()) == ["other", "root", "secret"], "a file outside the view")
        need((top / "secret").read_text() == "outside" and len(list((top / "other").iterdir())) == 1, "outside changed")
        return f"{len(got)} lines"

    def streams(self, target, level):
        """the clock and randomness oracles, and output that cannot be written"""
        src = self.work / f"streams-{target}{level}.clvr"
        src.write_text(STREAMS)
        exe = self.build(src.relative_to(ROOT), src.stem, level, "--platform", target)
        p = run(self.command(exe, target)) if target != HOST else run([exe], env={"CLEVER_SEED": "77", "CLEVER_CLOCK": "1000"})
        if target != HOST:
            need(p.returncode == 0 and len(p.stdout.split()) == 24, "free run", p.stdout, p.stderr)
            shell = ["docker", "run", "--rm", "--platform", LINUX[target], "-v", f"{self.work}:/work", "-e", "CLEVER_SEED=77",
                     "-e", "CLEVER_CLOCK=1000", "alpine", "sh", "-c"]
            p = run([*shell, f"/work/{exe.name}"])
            full = run([*shell, f"/work/{exe.name} > /dev/full"])
            need(full.returncode == 1 and full.stderr == b"error 28\nerror: cannot write standard output: no space left on device\n",
                 "full", full.returncode, full.stderr)
        else:
            if target in LINUX:
                full = run(["/bin/sh", "-c", f"'{exe}' > /dev/full"])
                need(full.returncode == 1 and full.stderr == b"error 28\nerror: cannot write standard output: no space left on device\n",
                     "full", full.returncode, full.stderr)
            closed = run(["/bin/sh", "-c", f"'{exe}' >&-"])
            need(closed.returncode == 1 and closed.stderr == b"error 9\nerror: cannot write standard output: bad file descriptor\n",
                 "closed", closed.returncode, closed.stderr)
        # SplitMix64 of the seed, computed here
        m = 2**64 - 1

        def mix(n):
            z = (77 + (n + 1) * 0x9E3779B97F4A7C15) & m
            z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9 & m
            z = (z ^ z >> 27) * 0x94D049BB133111EB & m
            return z ^ z >> 31

        want = [*b"".join(mix(n).to_bytes(8, "little") for n in range(3))[:21], mix(3), 1000, 1001]
        need([int(x) for x in p.stdout.split()] == want and p.stderr == b"error 0\n", "oracles", p.stdout, p.stderr)
        return "seed, clock and write errors"

    def depth(self, target, level):
        """recursion uses the real stack and then traps"""
        src = self.work / f"depth-{target}{level}.clvr"
        src.write_text(DEPTH)
        exe = self.build(src.relative_to(ROOT), src.stem, level, "--platform", target)
        p = run(self.command(exe, target))
        *lines, last = p.stdout.decode().splitlines()
        need(p.returncode == 3 and last == "trap: stack overflow" and len(lines) >= 5, p.returncode, p.stdout, p.stderr)
        return f"{lines[-1]} calls deep"

    def kernels(self, target, level):
        """wasm_kernels.clvr against JavaScript and node:crypto"""
        out = self.build((HERE / "wasm_kernels.clvr").relative_to(ROOT), f"kernels{level}.wasm", level)
        p = run(["node", HERE / "wasm_kernels.mjs", out])
        need(p.returncode == 0, p.stderr.decode())
        return p.stdout.decode().split(": ")[-1].strip()

    def alone(self):
        """no child process and no tool: fork and exec denied by the system, PATH empty"""
        if sys.platform != "darwin":
            return self.alone_linux()
        deny = "(version 1)(allow default)(deny process-fork)(deny process-exec)(allow process-exec (literal \"%s\"))" % self.cc
        prefix = ["/usr/bin/sandbox-exec", "-p", deny]
        # the rule works: a shell cannot start anything under it
        shell = deny.replace(str(self.cc), "/bin/sh")
        need(run(["/usr/bin/sandbox-exec", "-p", shell, "/bin/sh", "-c", "/bin/echo x; true"]).stdout == b"", "fork is allowed")
        before = {p.name for p in self.work.iterdir()}
        targets = ("darwin-arm64", "linux-arm64", "linux-x86_64", "wasm32")
        for t in targets:
            self.build(f"{KAT}/sha256.clvr", f"alone-{t}", "--platform", t, "--rt-cache",
                       (self.work / f"alone-{t}.rt").relative_to(ROOT), prefix=prefix, env={"PATH": "/nonexistent"})
        new = {p.name for p in self.work.iterdir()} - before
        need(new <= {f"alone-{t}{e}" for t in targets for e in ("", ".rt")}, "other files", new)
        return "4 targets, only the output and the runtime cache are written"

    def alone_linux(self):
        """the same under strace: no execve but the compiler's own, no fork; without strace, with an empty PATH only"""
        strace = shutil.which("strace")
        targets = ("darwin-arm64", "linux-arm64", "linux-x86_64", "wasm32")
        for t in targets:
            log = self.work / f"alone-{t}.strace"
            prefix = [strace, "-f", "-qq", "-e", "trace=execve,execveat,fork,vfork", "-o", log] if strace else []
            self.build(f"{KAT}/sha256.clvr", f"alone-{t}", "--platform", t, "--rt-cache",
                       (self.work / f"alone-{t}.rt").relative_to(ROOT), prefix=prefix, env={"PATH": "/nonexistent"})
            if strace:
                calls = [l for l in log.read_text().splitlines() if "exec" in l or "fork" in l]
                need(len(calls) == 1, "child processes", calls)
        return "4 targets, " + ("no process started" if strace else "with an empty PATH (no strace to watch processes)")

    def signed(self):
        if sys.platform != "darwin":
            return "skipped: signatures are macOS only"
        exe = self.build("tests/io/hello.clvr", "signed")
        p = run(["codesign", "-v", "--strict", exe])
        need(p.returncode == 0, p.stderr.decode())
        return "codesign -v --strict"

    def caches(self):
        """the same bytes without caches, with cold ones and with warm ones; damage is repaired"""
        d = (self.work / "cache").relative_to(ROOT)
        src = f"{KAT}/sha256.clvr"
        flags = ("--cache", d, "--rt-cache", d)
        want = self.build(src, "c0", "--rt-cache", (self.work / "other-rt").relative_to(ROOT)).read_bytes()
        for name in ("c1", "c2"):
            need(self.build(src, name, *flags).read_bytes() == want, name, "differs")
        for p in (ROOT / d).iterdir():
            b = p.read_bytes()
            p.write_bytes(b[: len(b) // 2])
        need(self.build(src, "c3", *flags).read_bytes() == want, "damaged cache")
        return "4 builds, one image"

    def errors(self):
        hello = "tests/io/hello.clvr"
        need("unknown backend" in self.build(hello, "e1", "--backend=elf", ok=False), "backend")
        need("needs --platform wasm32" in self.build(hello, "e2", "--backend=wasm", "--platform", "linux-arm64", ok=False), "wasm")
        need("expected main" in self.build((HERE / "wasm_kernels.clvr").relative_to(ROOT), "e3", ok=False), "main")
        need(self.build(hello, "no/such/dir/e4", ok=False), "directory")
        need("no such file" in self.build("tests/io/none.clvr", "e5", ok=False), "source")
        old = self.work / "kept"
        old.write_text("old")
        bad = self.work / "bad.clvr"
        bad.write_text("fun main(io: Io) { val x: U8 = true }\n")
        need("type mismatch" in self.build(bad.relative_to(ROOT), "kept", ok=False), "diagnostic")
        need(old.read_text() == "old", "a failed build changed the output")
        need(not [p for p in self.work.iterdir() if p.name.startswith("e")], "partial output")
        return "6 failures, no output left"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/exe-programs")
    ap.add_argument("--docker", action="store_true", help="run the Linux programs too")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 3))
    o = ap.parse_args()
    s = Suite(o)
    targets = [HOST] + ([t for t in LINUX if t != HOST] if o.docker else [])
    jobs = [(f.__name__, (f, t, l)) for f in (s.io, s.kat, s.files, s.streams, s.depth) for t in targets for l in ("-O0", "-O1", "-O2", "-O3")]
    jobs += [("io", (s.io, "wasm32", l)) for l in ("-O0", "-O1", "-O2", "-O3")]
    jobs += [("kernels", (s.kernels, "wasm32", l)) for l in ("-O0", "-O1", "-O2", "-O3")]
    jobs += [(f.__name__, (f,)) for f in (s.signed, s.caches)]
    failed = 0

    def one(job):
        name, (f, *args) = job
        try:
            return True, name, args, f(*args)
        except (AssertionError, OSError, subprocess.TimeoutExpired) as e:
            return False, name, args, f"FAIL {e}"

    # these two look at the whole work directory, so they run before the others
    first = [one((f.__name__, (f,))) for f in (s.errors, s.alone)]
    with ThreadPoolExecutor(o.jobs) as pool:
        for ok, name, args, text in [*first, *pool.map(one, jobs)]:
            failed += not ok
            print(name, *args, text)
    print(f"{len(jobs) + 2 - failed} of {len(jobs) + 2} checks pass")
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
