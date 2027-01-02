#!/usr/bin/env python3
"""Run positive and corrupted final-byte twins under a 512 KiB stack.

Usage: python3 tests/natir/v11_b_weave.py path/to/cleverc
"""
from pathlib import Path
import os
import resource
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def small_stack():
    resource.setrlimit(resource.RLIMIT_STACK, (512 * 1024, resource.getrlimit(resource.RLIMIT_STACK)[1]))


def twins():
    # A64 sub/add sp,sp,#65,lsl #12. Clearing the shift unbalances SP.
    yield "shifted frame", 0, "ff0741d1 ff074191 c0035fd6", 6, 0x01
    # Save rbx at distance 262160, cross a block, restore. The twin reads
    # from the same low 16 bits of the piece index, 256 KiB higher.
    yield "large spill", 1, "4881ec10000400 48891c24 31db eb00 488b9c2400000000 4881c410000400 c3", 21, 4
    # Only rdi is an argument at this landing. rcx has no incoming value.
    yield "landing", 1, "53 55 4889fb 4889fd 5d 5b c3", 7, 0xcd
    # A loop may target PC zero, never the middle of the first instruction.
    yield "entry edge", 1, "4885ff 75fb c3", 4, 0xfc
    # Both possible slots are defined. A different reload is still unbounded.
    setup = "48897c24f0 48897c24f8 48837c24f801 7716 488d0510000000 "
    jump = "486334b0 4801c6 40ffe6 c3 ffffffff ffffffff"
    yield "index spill", 1, setup + "488b7424f8 " + jump, 27, 0xf0
    yield "index base", 1, setup + "488b7424f8 " + jump, 23, 0x49
    # Register compare, then overwrite that very register with a reload.
    same = "48897c24f0 48897c24f8 4883ff01 7716 488d0510000000 488b7c24f8 "
    yield "same register spill", 1, same + "48633cb8 4801c7 40ffe7 c3 ffffffff ffffffff", 25, 0xf0
    # CMP rdi,1 / JA / LEA / MOV rsi,rdi. Reject a different source.
    yield "index copy", 1, "4883ff01 7714 488d050e000000 4889fe " + jump, 15, 0xce
    yield "table entry", 1, "4883ff01 7714 488d050e000000 4889fe " + jump, 27, 0x00
    # Use the same unrelocated object and IR for both images.
    yield "indirect target", 1, "53 40ffd7 5b c3", 3, 0xd6
    yield "missing indirect call", 1, "53 40ffd7 5b c3", 2, 0x89


SOURCE = """
import nat.*
import weave.*

partial fun twin(code: &Bytes, target: U64, indirect: Bool, at: U64, changed: U8): U8 {
  var m = natNewModule(target,3)
  var pars = Buf<U32>()
  pars.push(T_I64.toU32())
  val f = m.newFn(b"twin",T_VOID,pars)
  m.fDefined[f.toU64()] = 1
  val b = m.newBlock(f)
  if (indirect) {
    val r = m.emit(b,O_PARAM,T_I64,NONE,NONE,0)
    m.emit(b,O_CALLI,T_I64,r,NONE,0)
  }
  m.emit(b,O_RET,T_VOID,NONE,NONE,0)
  var o = newObj()
  o.fnOff.push(0)
  o.text.append(code)
  var image = Bytes()
  image.append(code)
  var errs = Bytes()
  if (!nwFinal(m,o,image,0,o.text,errs)) { return 1 }
  image[at] = changed
  if (nwFinal(m,o,image,0,o.text,errs)) { return 2 }
  0
}

partial fun main(io: Io): U8 {
  var code = Bytes()
"""


def main(cc):
    source = SOURCE
    cases = list(twins())
    for i, (name, target, data, at, changed) in enumerate(cases, 1):
        blob = bytes.fromhex(data)
        assert blob[at] != changed
        source += "  code.clear()\n" + "".join(f"  code.push({x})\n" for x in blob)
        indirect = str("indirect" in name).lower()
        source += f"  val r{i} = twin(code,{target},{indirect},{at},{changed})\n"
        source += f"  if (r{i} != 0) {{ return {2*i}u8 + r{i} }}\n"
    with tempfile.TemporaryDirectory(dir=ROOT) as name:
        work = Path(name).relative_to(ROOT)
        (work / "clever.toml").write_text(
            '[package]\nname = "twins"\n[deps]\nnat = { path = "../lib/nat/src" }\n'
            'weave = { path = "../lib/weave" }\n')
        (work / "main.clvr").write_text(source + "  0\n}\n")
        exe = work / "twins"
        subprocess.run([cc, "exe", work / "main.clvr", "--backend=nat", "-O2",
                        "--toolchain", ".", "--jobs", "6", "-o", exe], check=True)
        rc = subprocess.run([exe], preexec_fn=small_stack).returncode
        if 3 <= rc <= 2 * len(cases) + 2:
            case = cases[(rc - 3) // 2][0]
            sys.exit(f"{case}: " + ("valid image rejected" if rc % 2 else "corruption accepted"))
        if rc:
            sys.exit(f"test executable exited {rc}")
    print(f"{len(cases)} valid images accepted, {len(cases)} corrupted twins rejected")


if __name__ == "__main__":
    compiler = Path(sys.argv[1]).resolve()
    os.chdir(ROOT)
    main(compiler)
