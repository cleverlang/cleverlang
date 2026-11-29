#!/usr/bin/env python3
"""Reproduce the checked diagnostic SSA dumps using existing sibling checkouts."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "fixtures"


def section(source, start, end):
    return source[source.index(start):source.index(end, source.index(start))]


def quarter_round_source(cleverlang):
    source = (cleverlang / "lib/crypto/chacha20poly1305.clvr").read_text()
    kernel = section(source, "private inline fun qrs2(", "// Keystream blocks 0 and 1")
    # The diagnostic frontend needs the result annotation on the closing parameter line.
    return kernel.replace("Secret<U32>", "U32").replace(")\n  :", "):") + "fun main() {}\n"


def portable_sha_source(cleverlang):
    source = (cleverlang / "lib/crypto/sha256.clvr").read_text()
    constants = section(source, "private const K:", "// First 32 bits of the fractional parts of the square roots")
    helpers = section(source, "private inline fun ch(", "  ensures result.0 == d +% specT1")
    body = section(source, "  val t1 = h +% bigSigma1(e)", "// ---- the hardware path")
    # The extractor omits the round's source-level contract/proof and erases Secret wrappers.
    return (constants + helpers + "{\n" + body + "fun main() {}\n").replace(
        "Secret<U32>", "U32"
    ).replace("Secret<U8>", "U8")


def extract_functions(path, names):
    """Keep the requested standalone function bodies in their source order."""
    text = path.read_text()
    chunks = []
    for name in names:
        pattern = rf"^(?:(?:inline|private|export|partial) )*fun {re.escape(name)}\("
        match = re.search(pattern, text, re.MULTILINE)
        if match is None:
            raise SystemExit(f"{path}: could not find {name}")
        chunks.append(text[match.start():].split("\n\n", 1)[0])
    return "\n\n".join(chunks) + "\n\nfun main() {}\n"


def run_compiler(command):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, check=True)
    if result.stderr:
        raise SystemExit(f"{command}: {result.stderr.decode()}")
    return result.stdout


def dump_function(driver, source, name, flags):
    command = [driver, "ir", source, "--opt", "--verify", *flags]
    stdout = run_compiler(command)
    pattern = rb"^fun @" + re.escape(name.encode()) + rb"\([^\n]*\n.*?^}\n"
    matches = re.findall(pattern, stdout, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise SystemExit(f"expected one definition of {name} in output from {command}")
    return matches[0]


def dump_arm64(driver, source, name, flags):
    image = source.with_suffix(".arm64")
    load_map = run_compiler([
        driver, "build", source, "-o", image, "--map", "--target", "a64", "--verify", *flags
    ]).decode()
    symbols = sorted(
        (int(address, 16), symbol)
        for address, symbol in re.findall(r"^([0-9a-f]+) (\S+)$", load_map, re.MULTILINE)
    )
    matches = [i for i, (_, symbol) in enumerate(symbols[:-1]) if symbol == name]
    if len(matches) != 1:
        raise SystemExit(f"cannot find function extent for {name}")
    i = matches[0]
    start, stop = symbols[i][0], symbols[i + 1][0]
    asm = subprocess.check_output([
        "xcrun", "llvm-objdump", "--disassemble",
        f"--start-address={start:#x}", f"--stop-address={stop:#x}", image
    ], text=True)
    rows = re.findall(r"^([0-9a-f]+): ([0-9a-f]{8})[ \t]+(.+)$", asm, re.MULTILINE)
    if [int(address, 16) for address, _, _ in rows] != list(range(start, stop, 4)):
        raise SystemExit(f"incomplete ARM64 instruction range for {name}")
    if not rows or rows[-1][2].strip() != "ret":
        raise SystemExit(f"expected a leaf RET at the end of {name}")
    return "".join(
        f"{address}: {encoding} {' '.join(instruction.split())}\n"
        for address, encoding, instruction in rows
    ).encode()


def write_or_compare(path, contents, write, failures):
    if write:
        path.write_bytes(contents)
    elif not path.is_file() or path.read_bytes() != contents:
        failures.append(path.name)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clever-nat", type=Path, default=ROOT.parent / "clever-nat")
    parser.add_argument("--cleverlang", type=Path, default=ROOT.parent / "cleverlang")
    for app in ("clever-sqlite", "clever-sat", "clever-redis"):
        parser.add_argument(f"--{app}", type=Path, default=ROOT.parent / app)
    parser.add_argument("--write", action="store_true", help="refresh checked-in dump fixtures")
    options = parser.parse_args()
    nat = options.clever_nat.resolve()
    lang = options.cleverlang.resolve()
    driver = nat / "bin/clever-nat"
    core = Path(os.environ.get("NAT_CORE", nat / "out/nat-core")).resolve()
    runtime = Path(os.environ.get("NAT_RT", nat / "rt/natrt.clvr")).resolve()
    os.environ.update(NAT_CORE=str(core), NAT_RT=str(runtime))
    print(f"nat-core SHA-256 {sha256(core)}")
    print(f"natrt.clvr SHA-256 {sha256(runtime)}")

    failures = []
    with TemporaryDirectory(dir=ROOT) as temp:
        chacha = Path(temp) / "qrs2.clvr"
        chacha.write_text(quarter_round_source(lang))
        sha = Path(temp) / "sha256.clvr"
        sha.write_text(portable_sha_source(lang))
        unit = Path(temp)
        serial = unit / "serial.clvr"
        serial.write_text(extract_functions(options.clever_sqlite / "src/core/serial.clvr",
                                            ["stLen", "maskN"]))
        varint = unit / "varint.clvr"
        varint.write_text(extract_functions(options.clever_sqlite / "src/core/varint.clvr",
                                            ["varintLen", "vstep"]))
        sat = unit / "sat.clvr"
        sat.write_text(extract_functions(options.clever_sat / "sat/base.clvr", ["heapLeft", "binId"]))
        redis = unit / "redis.clvr"
        redis.write_text(extract_functions(options.clever_redis / "src/core/glob.clvr", ["lower"]))
        o0 = ["-O0"]

        def only(mask, level="-O1"):
            return [level, "--passes", str(mask)]

        control = FIXTURES / "control.clvr"
        cases = [
            ("chacha-quarter-round", chacha, "qrs2", ["-O0"], ["-O1", "--passes", "7"]),
            ("sha256-benchmark", nat / "bench/kernels/sha256.clvr",
             "compress", ["-O0"], ["-O1", "--passes", "2"]),
            ("sha256-portable", sha, "compress", ["-O2", "--passes", "64"],
             ["-O2", "--passes", "66"]),
            ("arithmetic", FIXTURES / "arithmetic.clvr", "mix", ["-O0"], ["-O1", "--passes", "7"]),
            ("signed-branch", FIXTURES / "arithmetic.clvr", "signedShift",
             ["-O0"], ["-O1", "--passes", "7"]),
            ("dominator-cse", control, "domCse", o0, only(4)),
            ("constant-branch", control, "constantBranch", o0, only(9)),
            ("jump-threading", control, "threaded", o0, only(8)),
            ("scalar-licm", control, "invariantLoop", only(0, "-O2"), only(16, "-O2")),
            ("sqlite-serial-length", serial, "stLen", o0, only(9)),
            ("sqlite-mask", serial, "maskN", o0, only(7)),
            ("sqlite-varint-length", varint, "varintLen", o0, only(8)),
            ("sqlite-varint-step", varint, "vstep", o0, only(9)),
            ("sat-heap-left", sat, "heapLeft", o0, only(2)),
            ("sat-proof-id", sat, "binId", o0, only(2)),
            ("redis-ascii-lower", redis, "lower", o0, only(8)),
        ]
        for fixture, source, name, baseline, optimized in cases:
            pre = dump_function(driver, source, name, baseline)
            post = dump_function(driver, source, name, optimized)
            if pre == post:
                raise SystemExit(f"{fixture}: the two dumps are identical")
            for stage, contents in [("pre", pre), ("post", post)]:
                path = FIXTURES / f"{fixture}.{stage}.ssa"
                write_or_compare(path, contents, options.write, failures)
            print(f"{fixture} {len(pre.splitlines())} → {len(post.splitlines())} lines")

        leaves = [
            ("chacha-quarter-round", chacha, "qrs2", "private inline fun"),
            ("arithmetic", FIXTURES / "arithmetic.clvr", "mix", "fun"),
        ]
        for fixture, source, name, prefix in leaves:
            exported = unit / f"{name}-exported.clvr"
            exported.write_text(source.read_text().replace(
                f"{prefix} {name}(", f"export fun {name}(", 1
            ))
            flags = only(7)
            ssa = dump_function(driver, exported, name, flags)
            if ssa != (FIXTURES / f"{fixture}.post.ssa").read_bytes():
                raise SystemExit(f"{name}: native build source changed the checked SSA")
            asm = dump_arm64(driver, exported, name, flags)
            write_or_compare(FIXTURES / f"{fixture}.arm64", asm, options.write, failures)
            print(f"{fixture} ARM64 {len(asm.splitlines())} instructions")

    if failures:
        raise SystemExit(f"fixture mismatch: {', '.join(failures)}")


if __name__ == "__main__":
    main()
