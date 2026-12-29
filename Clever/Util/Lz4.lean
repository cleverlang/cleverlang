/-!
# Clever.Util.Lz4 — LZ4 blocks, and those Huffman coded, in Lean

`compressBlock` and `decompressBlock?` are the LZ4 block format (any LZ4 decoder reads what the
first writes, and the second reads what any encoder wrote). LZ4 finds repeats and codes nothing: a
Flow cache entry is short varints between short repeats, of which it leaves 57 % (`lz4 -12` 53 %).
A Huffman code over the bytes of the block brings that to 45 %, for some 20 µs an entry.

`pack` puts the smaller of the two in a container the caches can tell from the bytes it stands for:

    "CLZ4"   length of the original, 4 bytes LE   kind, 1 byte   body   checksum, 8 bytes LE

* kind 0: the body is an LZ4 block;
* kind 1: the length of the LZ4 block (4 bytes LE), which bytes occur in it (32 bytes, a bit each),
  the length of each one's code (4 bits each), then the canonical codes, first bit highest.

Bytes that do not shrink by a tenth are kept as they are. The checksum (FNV-1a, 64 bits, of all
before it) is there because a damaged literal decodes to other bytes of the same length: `unpack?`
says `none` instead.
-/

namespace Clever.Util.Lz4

/-! ## The block format -/

@[inline] private def u32 (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) |||
    ((b.get! (i + 2)).toUInt32 <<< 16) ||| ((b.get! (i + 3)).toUInt32 <<< 24)

/-- Bits of the match finder's table index. -/
private def hashBits : Nat := 12

@[inline] private def slot (x : UInt32) : Nat := ((x * 2654435761) >>> 20).toNat

/-- The bytes of a length's rest (what did not fit its four bits of the token). -/
private partial def pushLen (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 255 then out.push n.toUInt8 else pushLen (out.push 255) (n - 255)

/-- The token, its literals `src[from, from + lits)`, and the extension of their length. `m` is the
token's low half. -/
@[inline] private def pushLits (src out : ByteArray) (start lits m : Nat) : ByteArray :=
  let out := out.push ((min lits 15) * 16 + m).toUInt8
  let out := if lits < 15 then out else pushLen out (lits - 15)
  src.copySlice start out out.size lits false

/-- How far `src` says the same from `a` and from `b` on, `b` staying below `stop`. -/
private partial def same (src : ByteArray) (a b stop : Nat) : Nat :=
  if b < stop && src.get! a == src.get! b then same src (a + 1) (b + 1) stop else b

/-- `table`: one more than the last place seen with each hash. `anchor`: the first byte not yet
written. The format wants the last match to start 12 bytes before the end, and to stop 5 before. -/
private partial def go (src : ByteArray) (table : Array Nat) (i anchor misses : Nat)
    (out : ByteArray) : ByteArray :=
  if i + 12 > src.size then pushLits src out anchor (src.size - anchor) 0 else
  let x := u32 src i
  let h := slot x
  let c := table[h]!
  let table := table.set! h (i + 1)
  if c != 0 && i + 1 - c < 65536 && u32 src (c - 1) == x then
    let stop := same src (c + 3) (i + 4) (src.size - 5)
    let len := stop - i - 4
    let off := i + 1 - c
    let out := pushLits src out anchor (i - anchor) (min len 15)
    let out := (out.push (off % 256).toUInt8).push (off / 256).toUInt8
    let out := if len < 15 then out else pushLen out (len - 15)
    go src table stop stop 0 out
  else
    -- (longer steps where nothing repeats)
    go src table (i + 1 + misses / 64) anchor (misses + 1) out

/-- `src` as one LZ4 block. -/
def compressBlock (src : ByteArray) : ByteArray :=
  go src (Array.replicate (2 ^ hashBits) 0) 0 0 0 (ByteArray.emptyWithCapacity (src.size / 2 + 16))

/-- A length whose four bits were all ones: the sum, and where the next byte is. -/
private partial def readLen (b : ByteArray) (stop i n : Nat) : Option (Nat × Nat) :=
  if i ≥ stop then none else
  let c := (b.get! i).toNat
  if c == 255 then readLen b stop (i + 1) (n + 255) else some (n + c, i + 1)

private partial def copyBytes (out : ByteArray) (k n : Nat) : ByteArray :=
  if n == 0 then out else copyBytes (out.push (out.get! k)) (k + 1) (n - 1)

private partial def back (b : ByteArray) (stop size i : Nat) (out : ByteArray) : Option ByteArray := do
  if i ≥ stop then none else
  let token := (b.get! i).toNat
  let (lits, i) ← if token / 16 < 15 then some (token / 16, i + 1) else readLen b stop (i + 1) 15
  if i + lits > stop || out.size + lits > size then none else
  let out := b.copySlice i out out.size lits false
  let i := i + lits
  -- the last sequence is literals alone
  if i == stop then (if out.size == size then some out else none) else
  if i + 2 > stop then none else
  let off := (b.get! i).toNat + 256 * (b.get! (i + 1)).toNat
  let (len, i) ← if token % 16 < 15 then some (token % 16, i + 2) else readLen b stop (i + 2) 15
  let len := len + 4
  if off == 0 || off > out.size || out.size + len > size then none else
  let k := out.size - off
  if len ≥ 32 && off ≥ len then back b stop size i (out ++ out.extract k (k + len))
  else back b stop size i (copyBytes out k len)

/-- The `size` bytes that the LZ4 block `b[start, stop)` stands for; `none` if it is not one. -/
def decompressBlock? (b : ByteArray) (size : Nat) (start : Nat := 0) (stop : Nat := b.size) :
    Option ByteArray :=
  -- (a block's byte says 255 at most: a damaged length does not get to ask for memory)
  if stop > b.size || size > 255 * (stop - start) then none else
  back b stop size start (ByteArray.emptyWithCapacity size)

private def pushLE (out : ByteArray) (bytes : Nat) (x : UInt64) : ByteArray :=
  bytes.fold (fun k _ out => out.push (x >>> (8 * k).toUInt64).toUInt8) out

private def getLE (b : ByteArray) (i bytes : Nat) : UInt64 :=
  bytes.fold (fun k _ x => x ||| ((b.get! (i + k)).toUInt64 <<< (8 * k).toUInt64)) 0

/-! ## Huffman codes -/

/-- No code is longer (the decoder's table has `2 ^ maxBits` places). -/
private def maxBits : Nat := 11

private partial def count (b : ByteArray) (i : Nat) (fs : Array Nat) : Array Nat :=
  if i ≥ b.size then fs else count b (i + 1) (fs.modify (b.get! i).toNat (· + 1))

/-- The length of the Huffman code of each of the 256 bytes, 0 for one that does not occur. Where a
code would be too long, the counts are brought closer together. -/
private partial def lengths (fs : Array Nat) : Array Nat := Id.run do
  let leaves := (fs.zipIdx.filter (·.1 != 0)).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let n := leaves.size
  let mut out := Array.replicate 256 0
  if n == 1 then return out.set! leaves[0]!.2 1
  -- the leaves, then the inner nodes: each kind is made in the order of its weights, so the
  -- lightest node is at the head of one or the other
  let mut weight := leaves.map (·.1)
  let mut parent := Array.replicate (2 * n) 0
  let mut leaf := 0
  let mut inner := n
  for new in [n : 2 * n - 1] do
    let mut w := 0
    for _ in [0:2] do
      let light := leaf < n && (inner ≥ new || weight[leaf]! ≤ weight[inner]!)
      let k := if light then leaf else inner
      if light then leaf := leaf + 1 else inner := inner + 1
      w := w + weight[k]!
      parent := parent.set! k new
    weight := weight.push w
  let mut depth := Array.replicate (2 * n) 0
  for r in [1 : 2 * n - 1] do
    let k := 2 * n - 2 - r
    depth := depth.set! k (depth[parent[k]!]! + 1)
  if (depth.extract 0 n).any (· > maxBits) then
    return lengths (fs.map fun f => if f == 0 then 0 else f / 2 + 1)
  for ((_, s), k) in leaves.zipIdx do out := out.set! s depth[k]!
  return out

/-- The bytes with a code, shorter codes first, and the code of each. `none`: there are not that
many codes of these lengths. -/
private def codes (lens : Array Nat) : Option (Array (Nat × Nat × Nat)) := Id.run do
  let mut out := Array.mkEmpty 256
  let mut code := 0
  for l in [1 : maxBits + 1] do
    code := code * 2
    for s in [0:256] do
      if lens[s]! == l then
        out := out.push (s, l, code)
        code := code + 1
    if code > 2 ^ l then return none
  return some out

private partial def encode (b : ByteArray) (table : Array Nat) (i : Nat) (acc : UInt64) (bits : Nat)
    (out : ByteArray) : ByteArray :=
  if bits ≥ 8 then encode b table i acc (bits - 8) (out.push (acc >>> (bits - 8).toUInt64).toUInt8)
  else if i ≥ b.size then
    if bits == 0 then out else out.push (acc <<< (8 - bits).toUInt64).toUInt8
  else
    let e := table[(b.get! i).toNat]!
    encode b table (i + 1) ((acc <<< (e % 16).toUInt64) ||| (e / 16).toUInt64) (bits + e % 16) out

/-- `b` (not empty) as the body of kind 1. -/
private def huffman (b : ByteArray) : ByteArray := Id.run do
  let lens := lengths (count b 0 (Array.replicate 256 0))
  let mut out := pushLE .empty 4 b.size.toUInt64
  for k in [0:32] do
    out := out.push ((List.range 8).foldl (fun x j => if lens[8 * k + j]! == 0 then x else x ||| (1 <<< j.toUInt8)) (0 : UInt8))
  let used := lens.filter (· != 0)
  for k in [0 : (used.size + 1) / 2] do
    out := out.push (used[2 * k]! * 16 + (used[2 * k + 1]?).getD 0).toUInt8
  let mut table := Array.replicate 256 0
  for (s, l, c) in (codes lens).getD #[] do table := table.set! s (c * 16 + l)
  return encode b table 0 0 0 out

private partial def decode (b : ByteArray) (table : Array Nat) (stop left i : Nat) (acc : UInt64)
    (bits : Nat) (out : ByteArray) : Option ByteArray :=
  if left == 0 then some out
  else if bits < maxBits && i < stop then
    decode b table stop left (i + 1) ((acc <<< 8) ||| (b.get! i).toUInt64) (bits + 8) out
  else
    -- (at the end, zeros stand for the bits that are not there; no code may use them)
    let x := if bits ≥ maxBits then acc >>> (bits - maxBits).toUInt64 else acc <<< (maxBits - bits).toUInt64
    let e := table[(x &&& 2047).toNat]!
    let l := e % 16
    if l == 0 || l > bits then none
    else decode b table stop (left - 1) i acc (bits - l) (out.push (e / 16).toUInt8)

/-- What `huffman` made `b[start, stop)` of. -/
private def unhuffman? (b : ByteArray) (start stop : Nat) : Option ByteArray := Id.run do
  if start + 36 > stop then return none
  let size := (getLE b start 4).toNat
  let mut lens := Array.replicate 256 0
  let mut at_ := 2 * (start + 36)
  for s in [0:256] do
    if (b.get! (start + 4 + s / 8) >>> (s % 8).toUInt8) &&& 1 == 1 then
      if at_ / 2 ≥ stop then return none
      let x := (b.get! (at_ / 2)).toNat
      let l := if at_ % 2 == 0 then x / 16 else x % 16
      if l == 0 || l > maxBits then return none
      lens := lens.set! s l
      at_ := at_ + 1
  let first := (at_ + 1) / 2
  -- (a code is a bit at least)
  if size > 8 * (stop - first) then return none
  let some cs := codes lens | return none
  let mut table := Array.mkEmpty (2 ^ maxBits)
  for (s, l, _) in cs do
    for _ in [0 : 2 ^ (maxBits - l)] do table := table.push (s * 16 + l)
  for _ in [table.size : 2 ^ maxBits] do table := table.push 0
  return decode b table stop size first 0 0 (ByteArray.emptyWithCapacity size)

/-! ## The container -/

/-- "CLZ4" -/
def magic : ByteArray := ⟨#[0x43, 0x4C, 0x5A, 0x34]⟩

def isPacked (b : ByteArray) : Bool :=
  b.size ≥ 4 && b.get! 0 == 0x43 && b.get! 1 == 0x4C && b.get! 2 == 0x5A && b.get! 3 == 0x34

private partial def fnv (b : ByteArray) (stop i : Nat) (h : UInt64) : UInt64 :=
  if i ≥ stop then h else fnv b stop (i + 1) ((h ^^^ (b.get! i).toUInt64) * 0x100000001b3)

/-- The checksum of the first `stop` bytes. -/
private def sum (b : ByteArray) (stop : Nat) : UInt64 := fnv b stop 0 0xcbf29ce484222325

/-- What a packed `b` stands for; `none` if `b` is not packed or damaged. -/
def unpack? (b : ByteArray) : Option ByteArray := do
  if !isPacked b || b.size < 18 then none else
  let stop := b.size - 8
  if getLE b stop 8 != sum b stop then none else
  let size := (getLE b 4 4).toNat
  match b.get! 8 with
  | 0 => decompressBlock? b size 9 stop
  | 1 => decompressBlock? (← unhuffman? b 9 stop) size
  | _ => none

/-- `b` packed, or `b` itself where that saves less than a tenth. What is packed was unpacked again
and compared. -/
def pack (b : ByteArray) : ByteArray :=
  -- (bytes that look packed have to be, whatever it costs)
  if b.size ≥ 2 ^ 32 || (b.size < 32 && !isPacked b) then b else
  let block := compressBlock b
  let coded := huffman block
  let head := pushLE magic 4 b.size.toUInt64
  let p := if coded.size < block.size then head.push 1 ++ coded else head.push 0 ++ block
  let p := pushLE p 8 (sum p p.size)
  if (p.size * 10 < b.size * 9 || isPacked b) && (unpack? p).any (· == b) then p else b

/-! ## Checks -/

private def noise (n : Nat) (seed : UInt64) (mask : UInt8) : ByteArray :=
  (n.fold (fun _ _ (out, x) =>
    let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); let x := x ^^^ (x <<< 17)
    (out.push ((x >>> 32).toUInt8 &&& mask), x)) (ByteArray.empty, seed)).1

private def cyclic (n period : Nat) : ByteArray :=
  n.fold (fun k _ out => out.push (k % period).toUInt8) .empty

private def blockTrips (b : ByteArray) : Bool := (decompressBlock? (compressBlock b) b.size).any (· == b)

private def codeTrips (b : ByteArray) : Bool :=
  let c := huffman b
  (unhuffman? c 0 c.size).any (· == b)

private def trips (b : ByteArray) : Bool :=
  let p := pack b
  if isPacked p then (unpack? p).any (· == b) else p == b

-- every short length, where the ends of the format are; long literals, long and overlapping matches
#guard (List.range 80).all fun n =>
  [cyclic n 1, cyclic n 3, cyclic n 251, noise n 7 255, noise n 9 1].all fun b => blockTrips b && trips b
#guard [cyclic 5000 1, cyclic 5000 2, cyclic 5000 7, cyclic 5000 256, noise 5000 1 255, noise 5000 2 3,
  noise 700 3 255 ++ cyclic 900 5 ++ noise 700 3 255 ++ noise 300 4 1].all fun b => blockTrips b && trips b
-- a repeat out of the reach of an offset
#guard blockTrips (noise 300 5 255 ++ cyclic 66000 1 ++ noise 300 5 255)
#guard (pack (cyclic 5000 7)).size < 100
#guard pack (noise 5000 1 255) == noise 5000 1 255
-- bytes that look packed come back as they were
#guard let b := magic ++ noise 40 6 255; isPacked (pack b) && unpack? (pack b) == some b
-- codes of one byte, of two, of all of them, and of counts whose code would be too long
#guard [cyclic 9 1, cyclic 9 2, cyclic 3000 256, noise 3000 1 255, noise 3000 1 7].all codeTrips
#guard codeTrips ((List.range 18).foldl (fun b k => (List.range (2 ^ k / 8 + 1)).foldl (fun b _ => b.push k.toUInt8) b) .empty)
#guard (pack (noise 3000 1 15)).get! 8 == 1
-- damage, at every byte and by every cut, is `none`
#guard [cyclic 90 7 ++ noise 30 8 255 ++ cyclic 90 7, noise 400 8 3].all fun b => let p := pack b
  isPacked p && (List.range p.size).all fun k =>
    (unpack? (p.set! k (p.get! k ^^^ 1))).isNone && (unpack? (p.extract 0 k)).isNone
-- and the decoders alone stay inside their bytes, whatever those are
#guard (List.range 100).all fun k =>
  let c := huffman (noise 200 3 7)
  let c := c.set! (k % c.size) (noise 1 (k + 1).toUInt64 255 |>.get! 0)
  (unhuffman? c 0 c.size).all (·.size ≤ 8 * c.size)
#guard (List.range 200).all fun k => (decompressBlock? (noise (k % 40) (k + 1).toUInt64 255) 1000).all (·.size == 1000)

end Clever.Util.Lz4
