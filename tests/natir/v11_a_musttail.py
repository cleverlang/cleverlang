"""Run from the checkout with python3 tests/natir/v11_a_musttail.py COMPILER."""
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

cc = Path(sys.argv[1]).resolve()
source = """
@musttail
partial fun walk(n: U64, a: U64, b: U64): U64 {
  var pair = [0u64, 0u64]
  pair[n & 1] = a
  if (n == 0) { return pair[0] + pair[1] }
  return walk(n-1, b, a)
}
@musttail
partial fun left(n: U64, a: U64, b: U64): U64 =
  if (n == 0) a else right(n-1,b,a)
@musttail
partial fun right(n: U64, a: U64, b: U64): U64 =
  if (n == 0) b else left(n-1,b,a)
@musttail
partial fun one(n: U64): U64 {
  if (n == 0) { return 1 }
  return if (n == 1) two(n-1) else three(n-1)
}
@musttail
partial fun two(n: U64): U64 = if (n == 0) 2u64 else one(n-1)
@musttail
partial fun three(n: U64): U64 = if (n == 0) 3u64 else two(n-1)
partial fun ordinary(n: U64): U64 = if (n == 0) 0u64 else ordinary(n-1)+%n
partial fun main(io: Io): U8 {
  val n = io.args.len() + 200000u64
  io.out.printU64(walk(n+1, 13, 27))
  io.out.printU64(left(n, 41, 53))
  io.out.printU64(one(n))
  io.out.printU64(ordinary(10))
  0
}
"""
bad = [
    ("@musttail\npartial fun bad(n: U64): U64 = if (n == 0) n else bad(n-1)+%1", "bad(8)", "not a tail call"),
    ("""@musttail
partial fun bad(n: U64, a: &Array<U64,2>): U64 {
  val local = [n, n]
  if (n == 0) { return a[0] }
  return bad(n-1,local)
}""", "bad(8,[0u64,1u64])", "frame"),
]


def small_stack():
    resource.setrlimit(resource.RLIMIT_STACK, (512 * 1024, resource.getrlimit(resource.RLIMIT_STACK)[1]))


Path("out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir="out") as tmp:
    root = Path(tmp).resolve().relative_to(Path.cwd())
    src, app = root / "test.clvr", root / "app"
    cmd = [cc, "exe", src, "--toolchain", ".", "--backend=nat", "--rt-cache", root / "rt", "-o", app]
    src.write_text(source)
    for opt in ["-O0", "--dev", "-O2", "-O3"]:
        subprocess.run(cmd + [opt], check=True)
        out = subprocess.check_output([app], preexec_fn=small_stack, timeout=10)
        assert out.split() == [b"27", b"41", b"2", b"55"], (opt, out)
        print(opt, out.split())
    for target in ["linux-arm64", "linux-x86_64"]:
        subprocess.run(cmd + ["-O2", "--platform", target], check=True)
    for value in [2, 7]:
        src.write_text(source.replace("0) 2u64", f"0) {value}u64"))
        subprocess.run(cmd + ["-O2", "--cache", root / "cache"], check=True)
        assert subprocess.check_output([app], preexec_fn=small_stack).split()[2] == str(value).encode()
    for fn, call, reason in bad:
        src.write_text(fn + "\npartial fun main(io: Io) { io.out.printU64(" + call + ") }\n")
        r = subprocess.run(cmd + ["-O3"], capture_output=True, text=True)
        assert r.returncode == 1 and reason in r.stderr and "@musttail" in r.stderr, r
        print(reason, "rejected")
