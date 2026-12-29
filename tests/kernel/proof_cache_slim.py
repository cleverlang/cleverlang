#!/usr/bin/env python3
"""The size of the proof cache: compressed certificates, which ones are kept, the default
directory, `clever cache stats` and `gc` (Clever/Proof/Cache.lean, Clever/Cli/Cache.lean).

    CLEVER=.lake/build/bin/clever tests/kernel/proof_cache_slim.py

Everything runs with a temporary HOME: the user's caches are neither read nor written.
"""
import concurrent.futures
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.abspath(os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever")))
T = os.path.realpath(tempfile.mkdtemp(prefix="slim."))
# laws over words (binary certificates), and over data, whose `simp` asks the solver for textual ones
WORDS = os.path.join(ROOT, "examples/goldilocks.clvr")
DATA = os.path.join(ROOT, "tests/kernel/data.clvr")
ALL = {"CLEVER_PROVE_LRAT_MIN_MS": "0", "CLEVER_PROVE_LRAT_MAX_MB": "0"}
MB = 1000000


def clever(args, cwd=T, home="home", **env):
    e = {k: v for k, v in os.environ.items() if not k.startswith(("CLEVER_PRO", "CLEVER_CACHE", "CLEVER_BUILD_CACHE", "XDG_"))}
    e.setdefault("ELAN_HOME", os.path.expanduser("~/.elan"))
    e.update(HOME=os.path.join(T, home), CLEVER_KERNEL_TIMES="1", **env)
    os.makedirs(e["HOME"], exist_ok=True)
    return subprocess.run([CLEVER, *args], cwd=cwd, env=e, capture_output=True, text=True)


class Prove:
    def __init__(self, src, cache, *extra, name=None, **env):
        self.manifest = os.path.join(T, (name or os.path.basename(cache)) + ".json")
        out = [] if "--incremental" in extra else ["-o", self.manifest]
        p = clever(["prove", src, *out, *(["--cache", cache] if cache else []), *extra], **env)
        self.code, self.log = p.returncode, p.stdout + p.stderr
        self.status = {m[2]: m[1] for m in
                       re.finditer(r"^(proven \([^)]*\)|proven|unproven|FAILED) +(\S+)", p.stdout, re.M)}
        self.solved = len(re.findall(r"solver \d+ ms", p.stderr))
        self.reused = p.stderr.count("certificate from the cache")


def read(p):
    with open(p, "rb") as f:
        return f.read()


def write(p, b):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "wb") as f:
        f.write(b)


def files(d, ext):
    return sorted(f for f in os.listdir(d) if f.endswith(ext))


def unframe(b):
    """The certificate in a file's bytes, by another implementation than the compiler's."""
    if b[:4] != b"CLZ1":
        return b
    data = zlib.decompress(b[12:])
    assert struct.unpack("<Q", b[4:12])[0] == len(data)
    return data


def warm(name, to):
    d = os.path.join(T, to)
    shutil.copytree(os.path.join(T, name), d)
    return d


def compressed(words, data):
    bad = []
    sizes = []
    for c in ("words", "data"):
        d = os.path.join(T, c)
        for f in files(d, ".lrat"):
            b = read(os.path.join(d, f))
            raw = unframe(b)
            sizes.append((len(raw), len(b), c))
            if len(raw) > 4096 and b[:4] != b"CLZ1":
                bad.append(f"{c}/{f}: {len(raw)} bytes are not compressed")
    raw, z, _ = max(s for s in sizes if s[2] == "data")
    if raw < MB or raw < 3 * z:
        bad.append(f"the largest certificate of a law over data: {raw} bytes in a file of {z}")
    if any(z > raw for raw, z, _ in sizes):
        bad.append("a file is longer than its certificate")
    r = Prove(WORDS, warm("words", "words1"))
    if r.solved or r.reused != words.reused + words.solved or (r.code, r.status) != (0, words.status):
        bad.append("compressed certificates are not used: " + r.log)
    if read(r.manifest) != read(words.manifest):
        bad.append("the manifest is another one")
    # (an accepted certificate is not written again)
    d = warm("data", "data1")
    before = {f: os.stat(os.path.join(d, f)).st_ino for f in files(d, ".lrat")}
    r = Prove(DATA, d, **ALL)
    if r.status != data.status or before != {f: os.stat(os.path.join(d, f)).st_ino for f in files(d, ".lrat")}:
        bad.append("compressed textual certificates are not used: " + r.log)
    return f"certificates are compressed ({raw} bytes in {z}) and used", bad


def legacy(words, data):
    bad = []
    for c, src, first in (("words", WORDS, words), ("data", DATA, data)):
        d = warm(c, c + "-legacy")
        for f in files(d, ".lrat"):
            p = os.path.join(d, f)
            write(p, unframe(read(p)))
        before = {f: os.stat(os.path.join(d, f)).st_mtime_ns for f in files(d, ".lrat")}
        r = Prove(src, d, **ALL)
        if r.status != first.status or (c == "words" and (r.solved or not r.reused)):
            bad.append(f"{c}: plain certificates are not used: " + r.log)
        if before != {f: os.stat(os.path.join(d, f)).st_mtime_ns for f in files(d, ".lrat")}:
            bad.append(f"{c}: a good plain certificate was replaced")
    return "plain certificates of older compilers are used", bad


def damaged(words, _):
    def flip(b):
        i = len(b) // 2
        return b[:i] + bytes([b[i] ^ 0x55]) + b[i + 1:]
    ways = {
        "cut": lambda b: b[:len(b) // 2],
        "header": lambda b: b[:12],
        "magic": lambda b: b[:4],
        "flip": flip,
        "sum": lambda b: b[:-1] + bytes([b[-1] ^ 1]),
        "short": lambda b: b[:4] + struct.pack("<Q", struct.unpack("<Q", b[4:12])[0] - 1) + b[12:],
        "long": lambda b: b[:4] + struct.pack("<Q", struct.unpack("<Q", b[4:12])[0] + 1) + b[12:],
        "huge": lambda b: b[:4] + b"\xff" * 8 + b[12:],
        "zero": lambda b: b[:4] + bytes(8) + b[12:],
    }

    def one(way):
        d = warm("words", "words-" + way)
        n = 0
        for f in files(d, ".lrat"):
            p = os.path.join(d, f)
            b = read(p)
            if b[:4] == b"CLZ1":
                write(p, ways[way](b))
                n += 1
        r = Prove(WORDS, d, **ALL)
        if n < 2 or r.solved != n or (r.code, r.status) != (0, words.status):
            return [f"{way}: {n} damaged, {r.solved} solved again, exit {r.code}: {r.log}"]
        for f in files(d, ".lrat"):
            unframe(read(os.path.join(d, f)))  # (written anew)
        return []
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        bad = sum(pool.map(one, ways), [])
    return "a damaged frame is a miss", bad


def gated(words, _):
    bad = []

    def certs(name, **env):
        d = os.path.join(T, name)
        r = Prove(WORDS, d, **env)
        if r.status != words.status or read(r.manifest) != read(words.manifest):
            bad.append(f"{name}: other verdicts or another manifest: {r.log}")
        return {f: len(unframe(read(os.path.join(d, f)))) for f in files(d, ".lrat")}
    every = {f: len(unframe(read(os.path.join(T, "words", f)))) for f in files(os.path.join(T, "words"), ".lrat")}
    small = {f for f, n in every.items() if n <= 65536}
    if not small or len(small) == len(every):
        bad.append(f"(needs small and large certificates: {every})")
    if (got := set(certs("quick", CLEVER_PROVE_LRAT_MIN_MS="999999"))) != small:
        bad.append(f"MIN_MS=999999 keeps {got}, expected {small}")
    if (got := set(certs("slow", CLEVER_PROVE_LRAT_MIN_MS="0"))) != set(every):
        bad.append(f"MIN_MS=0 keeps {got}, expected {set(every)}")
    d = os.path.join(T, "data")
    over = {f for f in files(d, ".lrat") if os.path.getsize(os.path.join(d, f)) > 1 << 20}
    r = Prove(DATA, os.path.join(T, "max1"), CLEVER_PROVE_LRAT_MIN_MS="0", CLEVER_PROVE_LRAT_MAX_MB="1")
    got = set(files(os.path.join(T, "max1"), ".lrat"))
    if not over or got != set(files(d, ".lrat")) - over:
        bad.append(f"MAX_MB=1 keeps {got}; over the limit: {over}")
    # a run without the certificate finds it again, one with `--incremental` needs none
    r = Prove(WORDS, os.path.join(T, "quick"), name="quick1", CLEVER_PROVE_LRAT_MIN_MS="999999")
    if r.solved != len(every) - len(small) or r.status != words.status:
        bad.append("a certificate that was not kept: " + r.log)
    d = os.path.join(T, "inc")
    Prove(WORDS, d, "--incremental", CLEVER_PROVE_LRAT_MIN_MS="999999")
    r = Prove(WORDS, d, "--incremental")
    if r.solved or r.status != words.status or not files(d, ".json"):
        bad.append("--incremental does not take the verdicts: " + r.log)
    return "quick and very large certificates are not kept, verdicts are", bad


def default_dir(words, _):
    bad = []
    cwd = os.path.join(T, "project")
    os.makedirs(cwd)

    def look(what, home, there, **env):
        r = Prove(WORDS, None, name="default-" + home, cwd=cwd, home=home, **env)
        if r.status != words.status or not (os.path.isdir(there) and files(there, ".lrat")):
            bad.append(f"{what}: nothing in {there}: {r.log}")
        if os.path.exists(os.path.join(cwd, "out")):
            bad.append(f"{what}: wrote out/ in the project")
    look("HOME", "home1", os.path.join(T, "home1/.clever/cache/proofs"))
    look("CLEVER_CACHE", "home2", os.path.join(T, "cc/proofs"), CLEVER_CACHE=os.path.join(T, "cc"))
    if os.path.exists(os.path.join(T, "home2/.clever/cache")):
        bad.append("CLEVER_CACHE: HOME is written too")
    # the shared directory is a second one: it does not become the licensing one
    look("CLEVER_PROVE_CACHE", "home3", os.path.join(T, "home3/.clever/cache/proofs"),
         CLEVER_PROVE_CACHE=os.path.join(T, "shared"))
    if not files(os.path.join(T, "shared"), ".lrat"):
        bad.append("CLEVER_PROVE_CACHE is not written")
    return "the default directory is one of the user's", bad


def gc(_, __):
    bad = []
    home = os.path.join(T, "homegc")
    main, cwd = os.path.join(home, ".clever/cache/proofs"), os.path.join(T, "gc")
    local, shared = os.path.join(cwd, "out/proof-cache"), os.path.join(T, "gcshared")
    keep = []
    for i, d in enumerate((main, local, shared)):
        for ext in (".json", ".proof", ".reads", ".contract", ".none"):
            # (verdicts older than every certificate)
            p = os.path.join(d, f"{i}verdict{ext}")
            write(p, b"x" * 10)
            os.utime(p, (1000, 1000))
            keep.append(p)
    lrat, start = {}, int(time.time())
    for name, d, n, age in (("old", main, 1, 5000), ("oldbig", local, 3, 5000), ("mid", local, 2, 4000), ("new", main, 2, 10)):
        p = lrat[name] = os.path.join(d, f"bv{name}.lrat")
        write(p, b"a" * (n * MB))
        os.utime(p, (start - age, start - age))
    write(os.path.join(shared, "bvtheirs.lrat"), b"a" * MB)
    keep.append(os.path.join(shared, "bvtheirs.lrat"))
    stale, live = os.path.join(main, ".tmp-1-2-3"), os.path.join(main, ".tmp-4-5-6")
    write(stale, b"x")
    os.utime(stale, (1000, 1000))
    write(live, b"x")
    keep.append(live)

    def run(*args):
        r = clever(["cache", *args], cwd=cwd, home="homegc", CLEVER_PROVE_CACHE=shared)
        if r.returncode != 0:
            bad.append(f"cache {args}: exit {r.returncode}: {r.stdout}{r.stderr}")
        return r.stdout

    def left(want, what):
        got = {n for n, p in lrat.items() if os.path.exists(p)}
        if got != set(want):
            bad.append(f"{what}: left {got}, expected {want}")
        if lost := [p for p in keep if not os.path.exists(p)]:
            bad.append(f"{what}: removed {lost}")
    s = run("stats")
    if re.findall(r"^  \.lrat .* ([\d.]+) MB  SAT", s, re.M) != ["1.0", "3.0", "5.0"] or \
            any(d not in s for d in (main, "out/proof-cache", shared)) or \
            not re.search(r"^proofs +9\.0 MB", s, re.M) or "(8.0 MB in proof caches)" not in s:
        bad.append("stats: " + s)
    run("gc", "--max-mb", "0")
    left(lrat, "a budget of the other caches")
    run("gc", "--proof-max-mb", "0", "--dry-run")
    left(lrat, "--dry-run")
    # of two of one age the larger first; then by age
    run("gc", "--proof-max-mb", "6")
    left({"old", "mid", "new"}, "6 MB")
    run("gc", "--proof-max-mb", "3")
    left({"new"}, "3 MB")
    run("gc", "--proof-max-mb", "0")
    left((), "0 MB")
    if os.path.exists(stale):
        bad.append("a temporary file somebody left is still there")
    for args in (["--proof-max-mb"], ["--proof-max-mb", "x"]):
        if clever(["cache", "gc", *args], cwd=cwd, home="homegc").returncode != 2:
            bad.append(f"gc {args} is not refused")
    # a real cache afterwards
    cwd2 = os.path.join(T, "gc2")
    os.makedirs(cwd2)
    d = os.path.join(T, "homegc2/.clever/cache/proofs")
    shutil.copytree(os.path.join(T, "data"), d)
    before = {f for f in os.listdir(d) if not f.endswith(".lrat")}
    clever(["cache", "gc", "--proof-max-mb", "0"], cwd=cwd2, home="homegc2")
    if set(os.listdir(d)) != before or not files(d, ".proof") or not files(d, ".json"):
        bad.append(f"a real cache: {before} became {os.listdir(d)}")
    return "stats and gc: certificates go, oldest first; verdicts, proofs and shared files stay", bad


def main():
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        a = pool.submit(Prove, WORDS, os.path.join(T, "words"), **ALL)
        # (`--incremental` stores the kernel's verdicts too)
        b = pool.submit(Prove, DATA, os.path.join(T, "data"), "--incremental", **ALL)
        words, data = a.result(), b.result()
        if words.code != 0 or set(words.status.values()) != {"proven (clever kernel)"} or not data.status:
            print(f"FAIL the programs themselves\n{words.log}{data.log}")
            return 1
        jobs = [pool.submit(f, words, data) for f in (compressed, legacy, damaged, gated, default_dir, gc)]
        fails = 0
        for j in jobs:
            what, bad = j.result()
            fails += bool(bad)
            print(f"FAIL {what}\n  " + "\n  ".join(bad) if bad else f"ok   {what}", flush=True)
    print(f"proof_cache_slim: {len(jobs) - fails} of {len(jobs)} cases ok")
    return 1 if fails else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    finally:
        shutil.rmtree(T, ignore_errors=True)
