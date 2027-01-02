"""A64 secret branch selection and negative final-image twins. Run with cleverc as argv[1]."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]

SOURCE = r"""
import nat.*
import weave.*

// A public function occupies index zero. A secret function must materialize
// the truncation since its branch is not allowed to fold it into TBZ.
partial fun branch(mode: U64): Bool {
  var m = natNewModule(0,3)
  var pars = Buf<U32>()
  pars.push(T_I64.toU32())
  val first = m.newFn(b"public",T_I64,pars)
  val f = m.newFn(b"secret",T_I64,pars)
  m.fDefined[f.toU64()] = 1
  m.fFlags[f.toU64()] = FF_SECRET | FF_SCRUB
  val b = m.newBlock(f)
  val yes = m.newBlock(f)
  val no = m.newBlock(f)
  val x = m.emit(b,O_PARAM,T_I64,NONE,NONE,0)
  val c = m.emit(b,O_TRUNC,T_I1,x,NONE,0)
  m.cbr(b,c,yes,no)
  val one = m.konst(yes,T_I64,1)
  m.emit(yes,O_RET,T_VOID,one,NONE,0)
  val zero = m.konst(no,T_I64,0)
  m.emit(no,O_RET,T_VOID,zero,NONE,0)
  m.fn_flags[f.toU64()] = m.fnFlags(f)
  m.regs[R_FORCELS] = mode
  var o = newObj()
  o.fnOff.push(0xFFFFFFFFFFFFFFFFu64)
  o.fnOff.push(0)
  var clk = NoClock(0u8)
  var pt = Buf<U64>.zeros(PT_COUNT)
  var errs = Bytes()
  if (!backendA64(m,f,o,errs,clk,pt) || !scrubSizes(m,o)) { return false }
  nwFinal(m,o,o.text,0,o.text,errs)
}

partial fun main(io: Io): U8 {
  var m = natNewModule(0,3)
  var pars = Buf<U32>()
  pars.push(T_I64.toU32())
  val f = m.newFn(b"twin",T_VOID,pars)
  m.fDefined[0] = 1
  m.fFlags[0] = FF_SECRET | FF_SCRUB
  val b = m.newBlock(f)
  m.emit(b,O_RET,T_VOID,NONE,NONE,0)
  var o = newObj()
  o.fnOff.push(0)
  o.w32(0xD10043FFu32) // sub sp, sp, #16
  o.w32(0xF90003E0u32) // str x0, [sp]
  o.w32(0xF94003E1u32) // ldr x1, [sp]
  o.w32(0x910043FFu32) // add sp, sp, #16
  val wipe = o.text.len
  emitEntryExit(m,o,0,0,0)
  o.w32(0xD65F03C0u32)
  if (!scrubSizes(m,o)) { return 1 }
  var errs = Bytes()
  if (!nwFinal(m,o,o.text,0,o.text,errs)) { return 2 }
  // Keep the independent linked fixup and IR unchanged for all corruptions.
  var image = o.text.share()
  image[wipe+8] = 0 // stp x0, xzr instead of stp xzr, xzr
  if (nwFinal(m,o,image,0,o.text,errs)) { return 3 }
  image = o.text.share()
  image[wipe+20] = 2 // clear x2 instead of x0
  if (nwFinal(m,o,image,0,o.text,errs)) { return 4 }
  image = o.text.share()
  image[5] = 7 // str x0, [sp,#8] leaves the reload at [sp] undefined
  errs.clear()
  if (nwFinal(m,o,image,0,o.text,errs) || errs != b"twin class=6 pc=8 loc=16\n") { return 5 }
  if (!branch(RA_AUTO)) { return 6 }
  if (!branch(RA_LINEAR)) { return 7 }
  0
}
"""


def main(cc):
    with tempfile.TemporaryDirectory(dir=ROOT) as name:
        work = Path(name).relative_to(ROOT)
        (ROOT / work / "clever.toml").write_text(
            '[package]\nname = "secret_test"\n[deps]\nnat = { path = "../lib/nat/src" }\n'
            'weave = { path = "../lib/weave" }\n')
        (ROOT / work / "main.clvr").write_text(SOURCE)
        exe = work / "secret_test"
        subprocess.run([cc, "exe", work / "main.clvr", "--backend=nat", "-O2", "--toolchain",
                        ".", "--jobs", "6", "-o", exe], cwd=ROOT, check=True)
        subprocess.run([exe], cwd=ROOT, check=True)
    print("A64 secret branches passed both allocators, stack/register wipe and spill twins rejected")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
