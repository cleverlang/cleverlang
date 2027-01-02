"""Run from the repository root with paths to the baseline and candidate cleverc."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def check_signature(image):
    at = 32
    for _ in range(struct.unpack_from("<I", image, 16)[0]):
        cmd, size = struct.unpack_from("<II", image, at)
        if cmd == 0x1D:
            signature = struct.unpack_from("<I", image, at + 8)[0]
            directory = signature + struct.unpack_from(">I", image, signature + 16)[0]
            assert struct.unpack_from(">I", image, directory)[0] == 0xFADE0C02
            off, _, _, count, limit = struct.unpack_from(">5I", image, directory + 16)
            assert image[directory + 36:directory + 38] == bytes([32, 2])
            page = 1 << image[directory + 39]
            assert limit == signature and count == (limit + page - 1) // page
            assert count >= 32
            for i in range(count):
                expected = hashlib.sha256(image[i * page:min((i + 1) * page, limit)])
                pos = directory + off + 32 * i
                assert image[pos:pos + 32] == expected.digest(), i
            return
        at += size
    raise AssertionError("missing LC_CODE_SIGNATURE")


def source():
    # Cross the parallel projection, lowering and signing thresholds. Keep the
    # callees live and give each worker multiple functions with different CFGs.
    funcs = []
    calls = []
    for i in range(480):
        funcs.append(f"""partial fun step{i}(xs: &mut Buf<U64>, n: U64) {{
  var s = n +% {i}u64
  for (j in 0u64 until {i % 8 + 1}u64) {{
    if (j % 3 == 0) {{ s = s +% xs[j] }} else {{ s = s ^ (n +% j) }}
    xs[j] = xs[j] +% (s *% {i + 1}u64)
  }}
  if (s == n) {{ xs[0] = s }}
}}
""")
        calls.append(f"  step{i}(xs, xs[0])\n")
    return "".join(funcs) + """
partial fun again(xs: &mut Buf<U64>, n: U64) {
  if (n != 0) { again(xs,n-1); xs[0] += 1 }
}
partial fun main(io: Io): U8 {
  var xs = Buf<U64>.zeros(16)
  par for (i, part in xs.chunks(2)) { part[0] = i }
  val padding = b"PAD"
  xs[1] = padding[io.args.len()].toU64()
  again(xs,3)
  val saved = xs.share()
""" + "".join(calls) + """
  io.out.println("雪 ${saved[0]} ${xs[0]} ${xs[io.args.len()]}")
  0u8
}
"""


def run(work, base, candidate):
    src = work / "case.clvr"
    # Ensure even the 16 KiB page format reaches the parallel signing path.
    src.write_text(source().replace("PAD", "a" * (32 * 16384)))
    exe = work / "image"
    for mode in ("--dev", "-O2", "-O3"):
        images = []
        results = []
        for cc, jobs in ((base, 1), (candidate, 1), (candidate, 18)):
            subprocess.run([cc, "exe", src, "--toolchain", ".", "--backend=nat", mode,
                            "--jobs", str(jobs), "--cache", "", "--rt-cache",
                            work / f"rt{mode}{len(images)}", "-o", exe], check=True)
            images.append(exe.read_bytes())
            check_signature(images[-1])
            output = subprocess.check_output([exe])
            assert output.startswith("雪 3 ".encode())
            trap = subprocess.run([exe] + ["arg"] * 16, capture_output=True)
            assert trap.returncode == 3, trap
            results.append((output, trap.stdout, trap.stderr))
        assert results[0] == results[1] == results[2], results
        assert images[1] == images[2], mode
        if mode != "--dev":
            assert images[0] == images[1], mode
        print(mode, "passed")

    # A heap allocation two edges from the loop must still be rejected
    # even if the vast majority of functions have no parallel code.
    src.write_text(source().replace("part[0] = i", "part[0] = indirect(i)") + """
partial fun indirect(n: U64): U64 = alloc(n)
partial fun alloc(n: U64): U64 {
  val v = Buf<U64>.zeros(n+1)
  v[n]
}
""")
    errors = []
    for cc in (base, candidate):
        p = subprocess.run([cc, "exe", src, "--toolchain", ".", "--backend=nat",
                            "-O2", "--jobs", "18", "--cache", "", "-o", exe],
                           capture_output=True)
        assert p.returncode == 1, p
        errors.append(p.stderr)
    assert errors[0] == errors[1] and b"may not allocate" in errors[0], errors
    print("parallel heap diagnostic passed")

    # Non-page inputs including both padding cases, with a nonzero offset.
    (work / "clever.toml").write_text("""[package]
name = "padding"
[deps]
weave = { path = "../../lib/weave" }
isa = { path = "../../lib/isa" }
ssa = { path = "../../lib/ssa" }
nat = { path = "../../lib/nat/src" }
""")
    src.write_text("""package padding
import nat.sha256IntoWith
import nat.shaTable
partial fun main(io: Io): U8 {
  var bs = Bytes.zeros(136)
  for (i in 0u64 until bs.len) { bs[i] = i.truncU8() }
  val table = shaTable()
  var hashes = Bytes()
  for (n in 0u64 until 130u64) { sha256IntoWith(bs,5,n,hashes,table) }
  for (i in 0u64 until hashes.len) { io.out.println("${hashes[i].toU64()}") }
  0u8
}
""")
    subprocess.run([candidate, "exe", src, "--backend=nat", "-O2", "--jobs", "18",
                    "--toolchain", ".", "--cache", "", "--rt-cache", work / "sha-rt",
                    "-o", exe], check=True)
    actual = bytes(map(int, subprocess.check_output([exe]).split()))
    expected = b"".join(hashlib.sha256(bytes(range(5, n + 5))).digest() for n in range(130))
    assert actual == expected
    print("130 SHA-256 lengths passed")


if __name__ == "__main__":
    Path("out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="out") as directory:
        run(Path(directory).resolve().relative_to(Path.cwd()), *sys.argv[1:])
