#!/usr/bin/env python3
"""Threads of the in-process runtime (lib/cleverc/rt/flow_threads.clvr, lib/nat/rt/natrt.clvr):
exe_multicore.py COMPILER [--self CLEVERC_NAT] [--no-linux] [--work DIR], from the repository root.
--self names a cleverc that COMPILER built with `exe -O2 --backend=nat`; without it, it is built
here. Time limits are the only way a lost wakeup shows, so everything has one."""
import argparse, concurrent.futures as cf, hashlib, os, pathlib, platform, shutil, subprocess, sys, time
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--self", dest="nat")
ap.add_argument("--no-linux", action="store_true")
ap.add_argument("--work", default=f"lib/cleverc/out/multicore-{os.getpid()}")
opts = ap.parse_args()
C = os.path.abspath(opts.compiler)
# cleverc takes paths below the current directory, so they stay relative
W = pathlib.Path(opts.work)
HOST = "darwin-arm64" if sys.platform == "darwin" else "linux-arm64" if platform.machine() in ("arm64", "aarch64") else "linux-x86_64"
CPUS = os.cpu_count() or 1
passed, failed = 0, []

def check(name, ok, note=""):
    global passed
    if ok: passed += 1
    else: failed.append(name)
    print(("ok   " if ok else "FAIL ") + name + (f"  {note}" if note else ""), flush=True)

HEAD = "  val (out, err, inp, fs, clock, rng, net, args) = io\n"
WORK = """fun work(x: U64, n: U64): U64 {
  var h = x
  for (i in 0u64 until n) { h = (h ^ (h >> 7)) *% 0x100000001b3u64 +% i }
  h
}
"""
SPEED = "20000000u64"
PROGRAMS = {
"cpus": "fun main(io: Io): U8 {\n" + HEAD + """  out.println("cpus ${args.cpus()}".utf8)
  if (args.cpus() >= 2) 0u8 else 1u8
}
""",
# 48 equal pieces, by a range and by tasks
"par": WORK + "fun main(io: Io): U8 {\n" + HEAD + f"""  var xs = Buf<U64>.zeros(48)
  par for (i, x in xs.elements()) {{ x = work(i, {SPEED}) }}
  var s = 0u64
  for (x in xs) {{ s = s +% x }}
  out.println("$s".utf8)
  0u8
}}
""",
"spawn": WORK + f"""suspend fun some(k: U64, total: &Atomic<U64>) {{
  for (i in 0u64 until 4u64) {{ total.fetchAdd(work(k * 4 + i, {SPEED})) }}
}}
suspend fun main(io: Io): U8 {{
{HEAD}  val total = Atomic<U64>(0u64)
  scope {{
""" + "".join(f"    spawn {{ some({k}u64, total) }}\n" for k in range(12)) + """  }
  out.println("${total.load()}".utf8)
  0u8
}
""",
# 12 tasks make, share, change and drop buffers of every size, and pass some to each other
"heap": """fun churn(k: U64, given: Buf<U8>): U64 {
  var sum = 0u64
  var keep = Buf<Buf<U8>>()
  for (i in 0u64 until 16u64) { keep.push(given.share()) }
  for (r in 0u64 until 30000u64) {
    val n = (r *% 2654435761u64 >> 7) % (if (r % 64 == 0) 70000u64 else 900u64) + 1
    var b = Buf<U8>.zeros(n)
    val v = (r +% k).truncU8()
    b[n - 1] = v
    val other = b.share()
    b[0] = 7u8
    b[n - 1] = 9u8
    if (n > 1 && (other[n - 1] != v || other[0] != 0u8)) { return 0u64 }
    sum = sum +% other[n - 1].toU64() +% b.len
    var g = given.share()
    g[r % 100] = v
    if (given[r % 100] != 5u8) { return 0u64 }
    keep[r % 16] = if (r % 3 == 0) g else other
  }
  for (b in keep) { sum = sum +% b.len }
  sum
}
suspend fun some(k: U64, given: Buf<U8>, total: &Atomic<U64>, ch: Channel<Buf<U8>>) {
  total.fetchAdd(churn(k, given))
  for (i in 0u64 until 200u64) {
    var b = Buf<U8>.zeros(100u64 + i * 13)
    b[i % 100] = 1u8
    ch.send(b)
    val c = ch.receive()
    var s = 0u64
    for (x in c) { s = s + x.toU64() }
    total.fetchAdd(s *% 1000000007u64)
  }
}
suspend fun main(io: Io): U8 {
""" + HEAD + """  val total = Atomic<U64>(0u64)
  val ch = Channel<Buf<U8>>(16u64)
  var given = Buf<U8>.zeros(100)
  for (i in 0u64 until 100u64) { given[i] = 5u8 }
""" + "".join(f"  val g{k} = given.share()\n" for k in range(12)) + """  scope {
""" + "".join(f"    spawn {{ some({k}u64, g{k}, total, ch) }}\n" for k in range(12)) + """  }
  out.println("${total.load()}".utf8)
  0u8
}
""",
"sync": """locked class Counter(var total: U64, var calls: U64, var log: Buf<U8>) {
  fun add(v: U64) {
    total = total + v
    calls = calls + 1
    if (calls % 100 == 0) { log.push(1u8) }
  }
  fun sum(): U64 = total
  fun count(): U64 = calls
  fun logged(): U64 = log.len
}
suspend fun some(k: U64, m: &Locked<Counter>, a: &Atomic<U64>, big: &Atomic<U64>, ch: Channel<U64>, back: Channel<U64>) {
  for (i in 0u64 until 20000u64) {
    m.add(i + k)
    a.fetchAdd(i)
    var seen = big.load()
    while (seen < i * 12 + k) {
      if (big.compareAndSwap(seen, i * 12 + k)) { break }
      seen = big.load()
    }
  }
  for (i in 0u64 until 2000u64) { ch.send(i + 1) }
}
suspend fun drain(ch: Channel<U64>, n: U64): U64 {
  var s = 0u64
  for (i in 0u64 until n) { s = s + ch.receive() }
  s
}
suspend fun main(io: Io): U8 {
""" + HEAD + """  val m = Counter(0u64, 0u64, Buf<U8>()).share()
  val a = Atomic<U64>(0u64)
  val big = Atomic<U64>(0u64)
  val ch = Channel<U64>(3u64)
  val back = Channel<U64>(1u64)
  val got = scope {
""" + "".join(f"    spawn {{ some({k}u64, m, a, big, ch, back) }}\n" for k in range(12)) + """    val x = spawn { drain(ch, 12000u64) }
    val y = spawn { drain(ch, 12000u64) }
    x.await() + y.await()
  }
  out.println("${m.sum()} ${m.count()} ${m.logged()} ${a.load()} ${big.load()} $got".utf8)
  0u8
}
""",
# files from many tasks at once
"files": """fun put(fs: &mut Fs, name: &Bytes, text: &Bytes): Bool {
  val h = fs.open(name, 1)
  if (h == 0) { return false }
  val n = fs.write(h, text)
  fs.close(h) == 0 && n == text.len
}
suspend fun some(own: Fs, k: U64, total: &Atomic<U64>) {
  var fs = own
  var buf = Bytes.zeros(9000)
  for (r in 0u64 until 300u64) {
    var name = Bytes()
    name.push(102u8)
    name.push((97u64 + k).truncU8())
    name.push((97u64 + r % 5).truncU8())
    var text = Bytes.zeros(1000u64 + r * 17)
    text[r] = (k + 1).truncU8()
    if (!put(fs, name, text)) { return }
    val h = fs.open(name, 0)
    val n = fs.read(h, buf)
    if (fs.close(h) != 0 || n != text.len || buf[r] != (k + 1).truncU8()) { return }
    val seen = fs.withMappedFile(name) { b -> if (b == text) 1u64 else 0u64 }
    if (seen is FileMapping.Done) { total.fetchAdd(seen.value) }
    val d = fs.scanOpen(0, b"sub")
    if (d >= 0x1000000000000000u64 || fs.scanRead(d, buf) == 0 || fs.scanClose(d) != 0) { return }
  }
}
suspend fun main(io: Io): U8 {
""" + HEAD + """  val total = Atomic<U64>(0u64)
  val r0 = fs
""" + "".join(f"  val (f{k}, r{k + 1}) = r{k}.split()\n" for k in range(8)) + """  scope {
""" + "".join(f"    spawn {{ some(f{k}, {k}u64, total) }}\n" for k in range(8)) + """  }
  out.println("${total.load()}".utf8)
  0u8
}
""",
# failures away from the main thread
"trap_par": """fun main(io: Io): U8 {
""" + HEAD + """  var xs = Buf<U64>.zeros(20000)
  val n = xs.len
  par for (i, x in xs.elements()) {
    var h = i
    for (j in 0u64 until 3000u64) { h = (h ^ (h >> 7)) *% 0x100000001b3u64 +% j }
    if (i >= 15000) { x = 100u64 / (n - 20000u64) } else { x = h }
  }
  out.println("${xs[3]}".utf8)
  0u8
}
""",
"trap_spawn": """suspend fun bad(ch: Channel<U64>, d: U64) {
  val x = ch.receive()
  ch.send(x / d)
}
suspend fun main(io: Io): U8 {
""" + HEAD + """  val ch = Channel<U64>(1u64)
  scope {
    spawn { bad(ch, args.len()) }
    spawn { ch.send(5u64) }
    clock.sleepMs(60000u64)
  }
  0u8
}
""",
"deep": """fun depth(n: U64, b: &Bytes): U64 decreases (n) = if (n == 0) b.len else depth(n - 1, b) ^ (n *% 31)
suspend fun some(n: U64, total: &Atomic<U64>) {
  val b = Bytes.zeros(3)
  total.fetchAdd(depth(n, b))
}
suspend fun main(io: Io): U8 {
""" + HEAD + """  val total = Atomic<U64>(0u64)
  val n = if (args.len() == 0) 60000u64 else 4000000000u64
  scope {
    spawn { some(n, total) }
    spawn { some(n, total) }
    spawn { some(n, total) }
    spawn { some(n, total) }
  }
  out.println("${total.load()}".utf8)
  0u8
}
""",
"deadlock": """suspend fun main(io: Io): U8 {
  val ch = Channel<U64>(1u64)
  scope {
    spawn { ch.receive() }
    spawn { ch.receive() }
  }
  0u8
}
""",
# many short runs of tasks: the end of each must wake the main thread
"plain": 'fun main(io: Io): U8 {\n' + HEAD + '  out.println(b"plain")\n  0u8\n}\n',
}

def build(name, target=HOST, level="-O2", compiler=C):
    out = W / f"{name}-{target}{level}"
    r = subprocess.run([compiler, "exe", str(W / f"{name}.clvr"), "-o", str(out), level, "--platform", target],
                       capture_output=True, text=True, timeout=60)
    return out, (r.stdout + r.stderr).strip() if r.returncode else None

def run(path, *args, threads=None, limit=20):
    env = {k: v for k, v in os.environ.items() if k != "CLEVER_THREADS"}
    if threads: env["CLEVER_THREADS"] = str(threads)
    t = time.time()
    try:
        r = subprocess.run([os.path.abspath(path), *args], capture_output=True, text=True, env=env, timeout=limit, cwd=W)
        return r.returncode, r.stdout + r.stderr, time.time() - t
    except subprocess.TimeoutExpired: return "timeout", "", limit

def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()[:16]

def fast(path, threads, times=2):
    best = None
    for _ in range(times):
        r = run(path, threads=threads, limit=60)
        if best is None or r[2] < best[2]: best = r
    return best

def host():
    names = list(PROGRAMS)
    exes = {}
    with cf.ThreadPoolExecutor(4) as ex:
        for (n, l), (p, e) in zip([(n, l) for n in names for l in ("-O2", "--dev")],
                                  ex.map(lambda x: build(x[0], level=x[1]), [(n, l) for n in names for l in ("-O2", "--dev")])):
            exes[n, l] = p
            if e: check(f"build {n} {l}", False, e[:300])
    if failed: return
    r = run(exes["cpus", "-O2"])
    check("clever_cpu_count() >= 2", r[0] == 0, r[1].strip())

    # the first start of a new image is slow (its signature), so it is not timed
    want = min(3.0, CPUS / 2)
    for n in ("par", "spawn"):
        run(exes[n, "-O2"], limit=60)
        one, all_ = fast(exes[n, "-O2"], 1, 1), fast(exes[n, "-O2"], 8 if CPUS >= 8 else CPUS, 3)
        check(f"{n}: speedup with 8 threads > {want:.1f}", one[0] == all_[0] == 0 and one[2] > want * all_[2],
              f"{one[2]:.2f} s / {all_[2]:.2f} s = {one[2] / all_[2]:.1f}")
        check(f"{n}: the same result", one[1] == all_[1] != "", one[1].strip())

    for n in ("heap", "sync"):
        for l in ("-O2", "--dev"):
            jobs = [1, 2, 4, 12, 12, 12, 12, 12, None, None]
            with cf.ThreadPoolExecutor(3) as ex: rs = list(ex.map(lambda t: run(exes[n, l], threads=t), jobs))
            check(f"{n} {l}: {len(jobs)} runs, 1 to {CPUS} threads", all(r[0] == 0 for r in rs) and len({r[1] for r in rs}) == 1,
                  " | ".join(sorted({f"{r[0]} {r[1].strip()}" for r in rs}))[:200])
    k, calls = 12, 240000
    each = 20000 * 19999 // 2
    r = run(exes["sync", "-O2"], threads=12)
    sync = f"{k * each + 20000 * 66} {calls} {calls // 100} {k * each} {19999 * 12 + 11} {k * 2000 * 2001 // 2}\n"
    check("sync: Locked, Atomic and Channel lose nothing", r[1] == sync, r[1].strip())

    # file names are below the current directory
    (W / "sub").mkdir(exist_ok=True)
    (W / "sub" / "one").write_text("1")
    for l in ("-O2", "--dev"):
        rs = [run(exes["files", l], threads=t) for t in (1, 4, 12, None)]
        check(f"files {l}: 8 tasks write, read, map and list", all(r[:2] == (0, "2400\n") for r in rs), str({r[:2] for r in rs}))

    for n, args, text in (("trap_par", [], "trap: division by zero"), ("trap_spawn", [], "trap: division by zero"),
                          ("deep", ["x"], "trap: "), ("deadlock", [], "trap: deadlock")):
        for l in ("-O2", "--dev"):
            rs = [run(exes[n, l], *args, threads=t, limit=10) for t in (1, 2, 12, 12, 12, None)]
            check(f"{n} {l}: status 3, one message, no hang",
                  all(r[0] == 3 and r[1].startswith(text) and r[1].count("trap:") == 1 for r in rs), str({r[:2] for r in rs}))
    r = run(exes["deep", "-O2"], threads=12)
    check("deep: 60000 calls fit on a worker's stack", r[0] == 0, r[1].strip())

    if HOST == "darwin-arm64":
        for n in ("spawn", "plain"):
            r = subprocess.run(["codesign", "-v", "--strict", str(exes[n, "-O2"])], capture_output=True, text=True)
            check(f"codesign --strict {n}", r.returncode == 0, r.stderr.strip())
        r = subprocess.run(["otool", "-l", str(exes["spawn", "-O2"])], capture_output=True, text=True)
        check("imports are bound by LC_DYLD_CHAINED_FIXUPS", "LC_DYLD_CHAINED_FIXUPS" in r.stdout)

def linux():
    docker = shutil.which("docker")
    try: up = docker and subprocess.run([docker, "info"], capture_output=True, timeout=10).returncode == 0
    except subprocess.TimeoutExpired: up = False
    if not up: print("skip linux: Docker is not running"); return
    img = "alpine:3.22"
    if subprocess.run([docker, "image", "inspect", img], capture_output=True).returncode:
        print(f"skip linux: no local image {img}"); return
    sh = W / "linux.sh"
    sh.write_text('cd /w; for p in cpus heap sync trap_par trap_spawn deep deadlock; do for t in 2 12; do\n'
                  'o=$(CLEVER_THREADS=$t timeout 40 ./$p-$1-O2 2>&1); echo "$p $? $o"; done; done\n')
    names = "cpus heap sync trap_par trap_spawn deep deadlock".split()
    with cf.ThreadPoolExecutor(4) as ex:
        for (n, t), (p, e) in zip([(n, t) for n in names for t in ("linux-arm64", "linux-x86_64")],
                                  ex.map(lambda x: build(*x), [(n, t) for n in names for t in ("linux-arm64", "linux-x86_64")])):
            if e: check(f"build {n} {t}", False, e[:300])
    def one(t):
        # static programs: an image of either architecture runs both where the kernel emulates one
        r = subprocess.run([docker, "run", "--rm", "-v", f"{W.resolve()}:/w", img, "sh", "/w/linux.sh", t], capture_output=True, text=True, timeout=300)
        return t, r.stdout + r.stderr
    with cf.ThreadPoolExecutor(2) as ex: outs = list(ex.map(one, ("linux-arm64", "linux-x86_64")))
    lines = {t: o.splitlines() for t, o in outs}
    for t, ls in lines.items():
        if any("Exec format error" in l or " 126 " in l for l in ls): print(f"skip {t}: this Docker cannot run it"); continue
        for n in names:
            mine = [l[len(n) + 1:] for l in ls if l.startswith(n + " ")]
            code = "3" if n.startswith("trap") or n == "deadlock" else "0"
            ok = len(mine) == 2 and len(set(mine)) == 1 and mine[0].split(" ")[0] == code
            check(f"{t}: {n}", ok, " | ".join(sorted(set(mine)))[:160])

def selfhost():
    nat = opts.nat and os.path.abspath(opts.nat)
    if not nat:
        nat = str(W / "cleverc-nat")
        r = subprocess.run([C, "exe", "lib/cleverc/src/main.clvr", "-o", nat, "-O2", "--backend=nat"], capture_output=True, text=True, timeout=300)
        check("COMPILER builds cleverc-nat with the Nat backend", r.returncode == 0, (r.stdout + r.stderr).strip()[-200:])
        if r.returncode: return
    def comp(c, level, jobs, out, src="lib/nat/src/main.clvr", limit=60):
        t = time.time()
        try: r = subprocess.run([c, "exe", src, "-o", str(out), level, "--jobs", str(jobs)], capture_output=True, text=True, timeout=limit)
        except subprocess.TimeoutExpired: return "timeout", limit
        return r.returncode, time.time() - t
    comp(nat, "--dev", 12, W / "warm")
    for level in ("--dev", "-O2"):
        best, sums = {1: 1e9, 12: 1e9}, set()
        want = min(3.0, CPUS / 3)
        # the best of 3 rounds, or of up to 8 while other programs keep the machine busy
        for i in range(8):
            for jobs in (1, 12):
                r = comp(nat, level, jobs, W / f"n{level}-{jobs}")
                best[jobs] = min(best[jobs], r[1])
                sums.add((str(r[0]), sha(W / f"n{level}-{jobs}")))
            if i >= 2 and best[1] > want * best[12]: break
        r = comp(C, level, 12, W / f"c{level}")
        sums.add((str(r[0]), sha(W / f"c{level}")))
        check(f"cleverc-nat {level}: 12 jobs are {want:.1f} times as fast", best[1] > want * best[12], f"{best[1] * 1000:.0f} ms / {best[12] * 1000:.0f} ms = {best[1] / best[12]:.1f}")
        check(f"cleverc-nat {level}: 1 job, 12 jobs and COMPILER write the same bytes", len(sums) == 1 and list(sums)[0][0] == "0", str(sums))
    # a wakeup that gets lost once in 25 runs is found here
    def small(i): return comp(nat, "-O2", 2 + i % 11, W / f"s{i % 6}", W / "sync.clvr", 20)
    with cf.ThreadPoolExecutor(6) as ex: rs = list(ex.map(small, range(240)))
    check("240 short compilations end", all(r[0] == 0 for r in rs), str({r[0] for r in rs}))

W.mkdir(parents=True, exist_ok=True)
for n, text in PROGRAMS.items(): (W / f"{n}.clvr").write_text(text)
try:
    host()
    if not failed: selfhost()
    if not opts.no_linux: linux()
finally:
    if not failed: shutil.rmtree(W, ignore_errors=True)
print(f"{passed} passed, {len(failed)} failed" + (": " + ", ".join(failed) + f" (see {W})" if failed else ""))
sys.exit(1 if failed else 0)
