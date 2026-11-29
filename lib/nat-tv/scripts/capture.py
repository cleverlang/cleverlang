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


def dump_function(driver, source, name, flags):
    command = [driver, "ir", source, "--opt", "--verify", *flags]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, check=True)
    if result.stderr:
        raise SystemExit(f"{command}: {result.stderr.decode()}")
    pattern = rb"^fun @" + re.escape(name.encode()) + rb"\([^\n]*\n.*?^}\n"
    matches = re.findall(pattern, result.stdout, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise SystemExit(f"expected one definition of {name} in output from {command}")
    return matches[0]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clever-nat", type=Path, default=ROOT.parent / "clever-nat")
    parser.add_argument("--cleverlang", type=Path, default=ROOT.parent / "cleverlang")
    parser.add_argument("--write", action="store_true", help="refresh checked-in dump fixtures")
    options = parser.parse_args()
    nat = options.clever_nat.resolve()
    lang = options.cleverlang.resolve()
    driver = nat / "bin/clever-nat"
    core = Path(os.environ.get("NAT_CORE", nat / "out/nat-core")).resolve()
    runtime = Path(os.environ.get("NAT_RT", nat / "rt/natrt.clvr")).resolve()
    print(f"nat-core SHA-256 {sha256(core)}")
    print(f"natrt.clvr SHA-256 {sha256(runtime)}")

    failures = []
    with TemporaryDirectory(dir=ROOT) as temp:
        chacha = Path(temp) / "qrs2.clvr"
        chacha.write_text(quarter_round_source(lang))
        sha = Path(temp) / "sha256.clvr"
        sha.write_text(portable_sha_source(lang))
        cases = [
            ("chacha-quarter-round", chacha, "qrs2", ["-O0"], ["-O1", "--passes", "7"]),
            ("sha256-benchmark", nat / "bench/kernels/sha256.clvr",
             "compress", ["-O0"], ["-O1", "--passes", "2"]),
            ("sha256-portable", sha, "compress", ["-O2", "--passes", "64"],
             ["-O2", "--passes", "66"]),
            ("arithmetic", FIXTURES / "arithmetic.clvr", "mix", ["-O0"], ["-O1", "--passes", "7"]),
            ("signed-branch", FIXTURES / "arithmetic.clvr", "signedShift",
             ["-O0"], ["-O1", "--passes", "7"]),
        ]
        for fixture, source, name, baseline, optimized in cases:
            pre = dump_function(driver, source, name, baseline)
            post = dump_function(driver, source, name, optimized)
            if pre == post:
                raise SystemExit(f"{fixture}: the two dumps are identical")
            for stage, contents in [("pre", pre), ("post", post)]:
                path = FIXTURES / f"{fixture}.{stage}.ssa"
                if options.write:
                    path.write_bytes(contents)
                elif not path.is_file() or path.read_bytes() != contents:
                    failures.append(path.name)
            print(f"{fixture} {len(pre.splitlines())} → {len(post.splitlines())} lines")

    if failures:
        raise SystemExit(f"fixture mismatch: {', '.join(failures)}")


if __name__ == "__main__":
    main()
