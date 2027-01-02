"""Exercise production Linear and COW primitives inside a temporary cleverc test."""
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE = r"""
package cleverc

import self.flow.*
import self.base.*

partial fun checkKills(): Bool {
  var k = mfCowEmpty()
  var other = mfCowEmpty()
  for (i in 0u64 until 96u64) {
    var key = mfCowKey(lnum(i))
    key.push(b"child")
    key.push(b"leaf")
    k.add(key.share())
    k.add(key)
    if (i % 2 == 0) { other.add(mfCowKey(lnum(i))) }
  }
  k.union(other)
  var count = 0u64
  for (j in 0u64 until k.keys.len) { if (k.active(j)) { count += 1 } }
  if (count != 96) { return false }
  for (i in 0u64 until 96u64) {
    var key = mfCowKey(lnum(i))
    if (!k.hits(key)) { return false }
    key.push(b"child")
    if (!k.hits(key)) { return false }
    key.push(b"sibling")
    if (k.hits(key) != (i % 2 == 0)) { return false }
  }
  !k.hits(mfCowKey(b"absent"))
}
partial fun checkRows(): Bool {
  val x = mfLinAtom(0)
  val y = mfLinAtom(1)
  val z = mfLinAtom(10000)
  var rows = Buf<MfLFact>()
  rows.push(mfLFactLt(x,y))
  rows.push(mfLFactLe(y,x))
  if (mfLinDirect(rows).status != 2) { return false }
  rows.truncate(1)
  rows.push(mfLFactLe(y,z))
  rows.push(mfLFactLe(z,x))
  val lim = MfLinLimits(64,4096)
  for (i in 0u64 until 16u64) {
    rows.push(mfLFactLe(mfLinOfU64(i),x))
    rows.push(mfLFactLe(x,mfLinOfU64(i+16)))
  }
  if (mfLinRefute(rows,lim).status != 2) { return false }
  if (mfLinCertify(rows,mfLinSearch(rows,lim,false)).status != 2) { return false }
  rows.clear()
  rows.push(mfLFactLe(mfLinOfU64(3),x))
  rows.push(mfLFactLt(x,y))
  rows.push(mfLFactLe(y,mfLinOfU64(4)))
  if (!mfLinWitness(rows) || mfLinRefute(rows,lim).status != 0) { return false }
  rows.push(mfLFactLe(y,mfLinOfU64(3)))
  !mfLinWitness(rows) && mfLinRefute(rows,lim).status == 2
}
partial fun main(io: Io): U8 {
  if (!checkKills()) { return 1 }
  if (!checkRows()) { return 2 }
  io.out.println(b"prefix kills and checked linear rows passed")
  0u8
}
"""

if __name__ == "__main__":
    parent = Path("lib/cleverc/out")
    parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        work = Path(tmp).resolve().relative_to(Path.cwd())
        src = work / "main.clvr"
        src.write_text(SOURCE)
        exe = work / "internal"
        subprocess.run([sys.argv[1], "exe", src, "-o", exe, "--backend=nat", "-O2",
                        "--toolchain", ".", "--cache", "", "--rt-cache", work / "rt",
                        "--jobs", "4"], check=True)
        subprocess.run([exe], check=True)
