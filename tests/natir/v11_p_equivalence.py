"""Compare two compilers on Unicode errors, scopes, COW and bounds proofs.

Run from the repository root with paths to the base and candidate compilers.
"""
from pathlib import Path
import subprocess
import sys
import tempfile


def run(cc, *args):
    p = subprocess.run([cc, *args, "--toolchain", ".", "--cache", "", "--jobs", "1"],
                       capture_output=True)
    return p.returncode, p.stdout, p.stderr


def compare(compilers, work):
    declarations = "".join(f"  val name{i} = {i}u64\n" for i in range(160))
    prefix = "partial fun many(a: U64): U64 {\n" + declarations
    errors = [
        '/* 雪 /* 💧 */ */ fun f() = "é😀" + ☃',
        'fun f() = "🪐é${1+2}\\q"',
        'fun f() = "雪${µ}🙂${}"',
        'fun f() = x"01🦀"',
        '/* α\n β */ fun f() = "ok" + λ + 𝄞',
        prefix + '  name16x\n}',
        prefix + '  val name0 = 3u64\n  name0\n}',
    ]
    src = work / "case.clvr"
    for case in errors:
        src.write_text(case + "\n")
        a, b = [run(cc, "natir", src, "-o", work / "bad.natir") for cc in compilers]
        assert a[0] == 1 and a == b, (case[-80:], a, b)
    src.write_text(prefix + """
  var x = a
  if (x > 3) { val name12 = x; x = name12 + name14 }
  x + name12
}
partial fun main(io: Io): U8 {
  var xs = Buf<U64>.zeros(64)
  for (i in 0u64 until xs.len) { xs[i] = many(i) }
  val saved = xs.share()
  var k = 0u64
  while (k < xs.len) {
    if (k % 2 == 0) { xs[k] += 1 }
    k += 1
  }
  io.out.println("雪😀 ${saved[6]} ${xs[6]} ${xs[io.args.len()]}")
  0u8
}
""")
    for level in ["--dev", "-O2", "-O3"]:
        images = []
        for i, cc in enumerate(compilers):
            exe = work / f"image{i}"
            result = run(cc, "exe", src, "--backend=nat", "-o", exe, level,
                         "--rt-cache", work / f"rt{i}{level}")
            assert result[0] == 0, result
            images.append(exe.read_bytes())
            assert subprocess.check_output([exe]) == "雪😀 32 33 13\n".encode()
            trap = subprocess.run([exe, *(["0"] * 64)], capture_output=True)
            assert trap.returncode == 3, trap
        assert images[0] == images[1], level
    print(f"{len(errors)} identical diagnostics, 3 identical images, normal and trapping paths passed")


if __name__ == "__main__":
    assert len(sys.argv) == 3
    Path("out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="out") as directory:
        compare(sys.argv[1:], Path(directory).resolve().relative_to(Path.cwd()))
