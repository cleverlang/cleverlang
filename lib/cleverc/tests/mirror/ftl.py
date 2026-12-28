"""Exercise incremental builds and run the same executable via LLVM and NatIR.

Run from lib/cleverc. The project root must be an ancestor of out/ and the
toolchain. Set NAT_CORE if lib/nat/out/nat-core lives elsewhere.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--ref", type=Path, required=True, help="Clever 0.5 root")
    parser.add_argument("--nat", type=Path, default=Path("../nat/bin/clever-nat"))
    args = parser.parse_args()
    root = Path(os.path.commonpath([Path.cwd(), args.ref.resolve()]))
    Path("out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="out") as tmp:
        work = Path(tmp).resolve()
        ref = work / "ref"
        shutil.copytree(args.ref / "Clever/Prelude", ref / "Clever/Prelude")
        cache = work / "cache"

        def compile_file(cmd, src, *flags, toolchain=args.ref, fail=False):
            out = work / "program"
            run = subprocess.run([
                args.compiler.resolve(), cmd, src.resolve().relative_to(root),
                "-o", out.relative_to(root), "--toolchain",
                toolchain.resolve().relative_to(root), "--time", *flags,
            ], cwd=root, capture_output=True, text=True)
            assert run.returncode == int(fail), run.stderr
            if fail:
                return run.stderr
            phases = dict(re.findall(r"\[time\] (\S+) (\S+) ms", run.stderr))
            assert set(phases) == set(
                "load preludes parse+resolve elab core_passes lower flow_opt "
                "flow_linear sched legalize emit".split()
            )
            if ("--dev" in flags or "-O1" in flags) and "--require-noabort" not in flags:
                assert float(phases["flow_linear"]) == float(phases["sched"]) == 0
            if cmd == "both":
                return (out.with_suffix(".flow").read_bytes(),
                        out.with_suffix(".ll").read_bytes()), run.stderr
            return out

        src = work / "expr.clvr"
        case = args.ref / "tests/cases/adt_rec_expr.clvr"
        original = case.read_text()
        src.write_text(original)
        use = ["--cache", cache.relative_to(root)]
        cold, log = compile_file("both", src, "-O2", *use, toolchain=ref)
        assert "hits=0 " in log and "stored=0" not in log
        warm, log = compile_file("both", src, "-O3", *use, toolchain=ref)
        assert warm == cold and "hits=0 " not in log and "stored=0" in log
        assert compile_file("both", src, "--standalone-opt", "--jobs", "1")[0] == cold
        for flag, alias in [("--dev", "-O1"), ("-O0", "--no-opt")]:
            assert compile_file("both", src, flag, *use)[0] == compile_file("both", src, alias)[0]
        print("PASS tiers, worker determinism, phase timers and warm hits", flush=True)

        # lookup is recursive and is copied into eval. Reversing the SCC order
        # incorrectly keeps the old inlined literal in the cached caller.
        edited = original.replace("Env.Nil -> 0u64", "Env.Nil -> 1u64")
        assert edited != original
        src.write_text(edited)
        actual, log = compile_file("both", src, "-O2", *use, toolchain=ref)
        assert "hits=0 " not in log and "stored=0" not in log
        assert actual != cold and actual == compile_file("both", src, "-O2")[0]
        for p in cache.glob("*.bin"):
            p.write_bytes(b"bad")
        for p in cache.glob("*.img"):
            p.write_bytes(b"bad")
        assert compile_file("both", src, "-O2", *use, toolchain=ref)[0] == actual
        hw = ref / "Clever/Prelude/hw.clvr"
        before = set(cache.glob("*-hw-*.img"))
        hw.write_text(hw.read_text() + "\n// changed\n")
        assert compile_file("both", src, "-O2", *use, toolchain=ref)[0] == actual
        assert set(cache.glob("*-hw-*.img")) - before
        print("PASS transitive invalidation, corrupt entries and prelude changes", flush=True)

        src.write_text("@noabort\nexport fun bad(x: U64): U64 = x + 1\n")
        for flag in ["--dev", "-O2"]:
            err = compile_file("flow", src, flag, "--require-noabort", *use, fail=True)
            assert "FAILED" in err, err
        for case in ["buf_make_unique", "preserve_none_vm"]:
            source = args.ref / "tests/cases" / (case + ".clvr")
            strict = ["--require-noabort", *use]
            full, _ = compile_file("both", source, "-O2", *strict)
            dev, stats = compile_file("both", source, "--dev", *strict)
            assert dev == full and "stored=0" in stats, (case, stats)
        print("PASS @noabort proofs and overflow rejection", flush=True)

        # Give the exported library a small native caller. This checks
        # public names and the ABI separately from main(io: Io) lowering.
        lib = args.ref / "tests/cases/arith_checked.clvr"
        ir = compile_file("natir", lib, "--dev")
        with ir.open("a") as stream:
            stream.write("""fun @main(): i64 mayalias {
b0:
  %0 = call i64 @constFold
  %1 = const i64 #20
  %2 = call i64 @add64 %0, %1
  ret %2
}
""")
        # Use a fresh file for each native image, including ad-hoc signed
        # Darwin binaries. Never overwrite a previously executed image.
        for opt in ["-O0", "-O2"]:
            binary = work / f"library{opt}"
            subprocess.run([args.nat, "compile-ir", ir, "-o", binary, opt], check=True)
            assert subprocess.run([binary], timeout=30).returncode == 42
        print("PASS NatIR library exports and native calls", flush=True)

        src.write_text("""partial fun fac(n: U64): U64 = if (n == 0) 1u64 else n * fac(n-1)
fun lanes(x: U32): U32 {
  val v = Vec<U32, 4>(x, 2u32, 3u32, 4u32) +% Vec<U32, 4>.splat(x)
  v.lane(0) +% v.lane(1)
}
partial fun main(io: Io): U8 {
  var a = Buf<U64>()
  for (i in 0u64 until 9) { a.push(fac(i)) }
  var s = 0u64
  for (i in 0u64 until a.len) { s += a[i] }
  io.out.printU64(s)
  io.out.printU64(lanes(s.truncU32()).toU64())
  0
}
""")
        cases = ["hello", "moves", "ledger", "print_string", "read_some"]
        for f in [src, *(args.ref / "tests/io" / (name + ".clvr") for name in cases)]:
            sample = f.with_suffix(".in")
            data = sample.read_bytes() if sample.is_file() else b""
            if f.stem == "read_some":
                data = b"prefix"
            stem = compile_file("bundle", f, "-O0")
            exe = work / f"llvm-{f.stem}"
            subprocess.run(["sh", "scripts/link-llvm.sh", "-O2",
                            stem.with_suffix(".ll"), exe], check=True)
            expected = subprocess.run([exe], input=data, capture_output=True, timeout=30)
            assert expected.returncode == (3 if f.stem == "read_some" else 0), f
            for mode in ["-O0", "--dev", "-O2", "-O3"]:
                binary = work / f"exe-{f.stem}{mode}"
                subprocess.run([
                    args.compiler.resolve(), "exe", f.resolve().relative_to(root), "-o", binary.relative_to(root),
                    "--toolchain", args.ref.resolve().relative_to(root), "--rt-cache", cache.relative_to(root), mode,
                ], cwd=root, check=True)
                actual = subprocess.run([binary], input=data, capture_output=True, timeout=30)
                assert actual.returncode == expected.returncode, (f, mode, actual.returncode, actual.stderr)
                assert (actual.stdout, actual.stderr) == (expected.stdout, expected.stderr)
                print("PASS LLVM vs exe", f.name, mode, flush=True)
            for mode in ["-O0", "--dev", "-O2"]:
                if f.stem == "read_some":
                    # it asks for write errors, which clever-nat's own runtime does not keep
                    log = compile_file("natir", f, mode, fail=True)
                    assert "unsupported call clever_io_out_error" in log
                    continue
                ir = compile_file("natir", f, mode)
                binary = work / f"native-{f.stem}{mode}"
                subprocess.run([args.nat, "compile-ir", ir, "-o", binary, "-O2"], check=True)
                actual = subprocess.run([binary], input=data, capture_output=True, timeout=30)
                assert actual.returncode == expected.returncode, (f, mode, actual.returncode, actual.stdout, actual.stderr)
                assert (actual.stdout, actual.stderr) == (expected.stdout, expected.stderr)
                print("PASS LLVM vs NatIR", f.name, mode, flush=True)


if __name__ == "__main__":
    main()
