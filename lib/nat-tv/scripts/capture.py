#!/usr/bin/env python3
"""Reproduce the checked SSA and Mach-O / ELF64 byte fixtures from sibling checkouts."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import struct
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


def sha_sigma_source(cleverlang):
    source = (cleverlang / "lib/crypto/sha256.clvr").read_text()
    kernel = section(source, "private inline fun smallSigma1(", "\n")
    return kernel.replace("Secret<U32>", "U32") + "\n\nfun main() {}\n"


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


def build_native(driver, source, name, flags, target):
    image = source.with_suffix(f".{target}")
    load_map = run_compiler([
        driver, "build", source, "-o", image, "--map", "--target", target, "--verify", *flags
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
    return image, start, stop


def text_range(path, start, stop):
    """Copy a VM address range from __TEXT,__text of a thin ARM64 Mach-O image."""
    image = path.read_bytes()
    if len(image) < 32:
        raise SystemExit(f"{path}: truncated Mach-O header")
    magic, cpu, _, file_type, ncmds, commands_size, _, _ = struct.unpack_from("<8I", image)
    if (magic, cpu, file_type) != (0xFEEDFACF, 0x0100000C, 2):
        raise SystemExit(f"{path}: expected a little-endian ARM64 Mach-O executable")
    if stop <= start or (start | stop) & 3:
        raise SystemExit(f"{path}: invalid function address range")

    offset = 32
    commands_end = offset + commands_size
    if commands_end > len(image):
        raise SystemExit(f"{path}: truncated load command table")
    sections = []
    for _ in range(ncmds):
        if offset + 8 > commands_end:
            raise SystemExit(f"{path}: truncated load command header")
        command, size = struct.unpack_from("<II", image, offset)
        end = offset + size
        if size < 8 or end > commands_end:
            raise SystemExit(f"{path}: invalid load command size")
        if command == 0x19:  # LC_SEGMENT_64
            if size < 72:
                raise SystemExit(f"{path}: truncated segment command")
            segment, _, _, file_offset, file_size, _, _, nsects, _ = struct.unpack_from(
                "<16sQQQQiiII", image, offset + 8
            )
            if size != 72 + nsects * 80:
                raise SystemExit(f"{path}: invalid section table size")
            if segment.rstrip(b"\0") == b"__TEXT":
                for section_offset in range(offset + 72, end, 80):
                    name, segname, addr, length, section_file_offset = struct.unpack_from(
                        "<16s16sQQI", image, section_offset
                    )
                    if (segname.rstrip(b"\0"), name.rstrip(b"\0")) == (b"__TEXT", b"__text"):
                        if not (file_offset <= section_file_offset and
                                section_file_offset + length <= file_offset + file_size <= len(image)):
                            raise SystemExit(f"{path}: __text is outside its file-backed segment")
                        sections.append((addr, length, section_file_offset))
        offset = end
    if offset != commands_end or len(sections) != 1:
        raise SystemExit(f"{path}: expected one __TEXT,__text section and a complete command table")
    addr, length, file_offset = sections[0]
    if not addr <= start < stop <= addr + length:
        raise SystemExit(f"{path}: function is outside __text")
    return image[file_offset + start - addr : file_offset + stop - addr]


def elf_text_range(path, start, stop):
    """Copy section-relative offsets from the compiler's x64 map out of ELF64 .text."""
    image = path.read_bytes()
    if len(image) < 64 or image[:7] != b"\x7fELF\x02\x01\x01":
        raise SystemExit(f"{path}: expected a little-endian ELF64 image")
    header = struct.unpack_from("<HHIQQQIHHHHHH", image, 16)
    file_type, cpu, version, _, _, offset, _, _, _, _, entry_size, count, string_index = header
    if (file_type, cpu, version) != (2, 62, 1) or entry_size != 64:
        raise SystemExit(f"{path}: expected an x86-64 ELF executable")
    if offset < 64 or offset + count * entry_size > len(image) or string_index >= count:
        raise SystemExit(f"{path}: invalid ELF section table")

    def header_at(i):
        return struct.unpack_from("<IIQQQQIIQQ", image, offset + i * entry_size)

    strings = header_at(string_index)
    string_offset, string_size = strings[4:6]
    if strings[1] != 3 or string_offset + string_size > len(image):
        raise SystemExit(f"{path}: invalid ELF section string table")
    names = image[string_offset:string_offset + string_size]
    sections = []
    for i in range(count):
        name_offset, kind, flags, _, file_offset, length, *_ = header_at(i)
        end = names.find(b"\0", name_offset)
        if end == -1:
            raise SystemExit(f"{path}: invalid ELF section name")
        if names[name_offset:end] == b".text" and kind == 1 and flags & 4:
            sections.append((file_offset, length))
    if len(sections) != 1:
        raise SystemExit(f"{path}: expected exactly one executable .text section")
    file_offset, length = sections[0]
    if not 0 <= start < stop <= length or file_offset + length > len(image):
        raise SystemExit(f"{path}: function is outside .text")
    return image[file_offset + start:file_offset + stop]


def dump_arm64_disassembly(image, start, stop, name, code):
    asm = subprocess.check_output([
        "xcrun", "llvm-objdump", "--disassemble",
        f"--start-address={start:#x}", f"--stop-address={stop:#x}", image
    ], text=True)
    rows = re.findall(r"^([0-9a-f]+): ([0-9a-f]{8})[ \t]+(.+)$", asm, re.MULTILINE)
    if [int(address, 16) for address, _, _ in rows] != list(range(start, stop, 4)):
        raise SystemExit(f"incomplete ARM64 instruction range for {name}")
    encoded = b"".join(int(word, 16).to_bytes(4, "little") for _, word, _ in rows)
    if encoded != code:
        raise SystemExit(f"{name}: disassembler words disagree with the Mach-O bytes")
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
    parser.add_argument("--include-disassembly", action="store_true",
                        help="also compare the Wave 2 LLVM disassembly fixtures")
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
        sigma = unit / "sha-sigma.clvr"
        sigma.write_text(sha_sigma_source(lang))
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
            ("sha256-small-sigma1", sigma, "smallSigma1", o0, only(7)),
            ("dominator-cse", control, "domCse", o0, only(4)),
            ("constant-branch", control, "constantBranch", o0, only(9)),
            ("jump-threading", control, "threaded", o0, only(8)),
            ("scalar-licm", control, "invariantLoop", only(0, "-O2"), only(16, "-O2")),
            ("counted-loop", FIXTURES / "unbounded.clvr", "countedLoop",
             only(0, "-O2"), only(16, "-O2")),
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
            ("sha256-small-sigma1", sigma, "smallSigma1", "private inline fun"),
        ]
        controls = [
            ("scalar-licm", control, "invariantLoop", "fun", only(16, "-O2")),
            ("counted-loop", FIXTURES / "unbounded.clvr", "countedLoop", "fun", only(16, "-O2")),
            ("redis-ascii-lower", redis, "lower", "inline fun", only(8)),
        ]
        targets = [(*leaf, only(7), True) for leaf in leaves]
        targets += [(*case, False) for case in controls]
        for fixture, source, name, prefix, flags, dual in targets:
            exported = unit / f"{name}-exported.clvr"
            exported.write_text(source.read_text().replace(
                f"{prefix} {name}(", f"export fun {name}(", 1
            ))
            before = (FIXTURES / f"{fixture}.pre.ssa").read_bytes()
            after = (FIXTURES / f"{fixture}.post.ssa").read_bytes()
            for target in (["a64", "x64"] if dual else ["a64"]):
                target_flag = ["--target", target]
                if dump_function(driver, exported, name, [*o0, *target_flag]) != before:
                    raise SystemExit(f"{name} {target}: -O0 differs from the checked source SSA")
                if dump_function(driver, exported, name, [*flags, *target_flag]) != after:
                    raise SystemExit(f"{name} {target}: optimized dump differs from checked SSA")
                image, start, stop = build_native(driver, exported, name, flags, target)
                code = (text_range if target == "a64" else elf_text_range)(image, start, stop)
                arch = "arm64" if target == "a64" else "x64"
                path = FIXTURES / f"{fixture}.{arch}.bin"
                write_or_compare(path, code, options.write, failures)
                print(f"{fixture} {arch} {len(code)} bytes SHA-256 {hashlib.sha256(code).hexdigest()}")
                if (options.include_disassembly and target == "a64" and
                    fixture in {"chacha-quarter-round", "arithmetic"}):
                    asm = dump_arm64_disassembly(image, start, stop, name, code)
                    write_or_compare(FIXTURES / f"{fixture}.arm64", asm, options.write, failures)

    if failures:
        raise SystemExit(f"fixture mismatch: {', '.join(failures)}")


if __name__ == "__main__":
    main()
