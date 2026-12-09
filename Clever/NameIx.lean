import Std.Data.HashMap

/-!
# Clever.NameIx — name lookups in long lists, as compiled

`Program.findFunc?` (Core) and `Module.findFunc?` (Flow) are `List.find?` by name: that is
what the proofs reason about. The passes call them at every call site, so on a program of
`n` functions a pass costs `O(n)` per call, quadratic in all (16,000 functions: 10% of
`clever c --no-opt`). As compiled (`implemented_by`), a list looked in often enough gets an
index (the first element of each name) the same way `RecordEnv.find?` does: one cache per
thread slot, keyed by the list's address. The cache keeps the list, so it cannot be freed and
its address reused while cached: the same address is the same (immutable) list.
-/

namespace Clever.NameIx

/-- What the cache keeps about one list. -/
structure Cached (α : Type) where
  xs   : List α
  /-- Lookups so far. -/
  uses : Nat := 0
  /-- The first element of each name, built after `ixAfter` lookups. -/
  ix   : Option (Std.HashMap String α) := none

/-- Lookups of one list before its index is built. -/
def ixAfter : Nat := 32

/-- Lists a thread slot keeps (most recently used first). -/
def slotSize : Nat := 4

/-- Fewer than `k` elements? -/
def shorter {α : Type} : List α → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: xs, k + 1 => shorter xs k

/-- `List.find? (name · == n) xs`, through the index of `xs` in the calling thread's slot of
`slots` once `xs` has been looked in `ixAfter` times. -/
unsafe def findImpl {α : Type} (slots : Array (IO.Ref (Array (Cached α)))) (name : α → String)
    (xs : List α) (n : String) : Option α :=
  if shorter xs 16 then xs.find? (name · == n) else
  unsafeBaseIO do
    let some ref := slots[((← IO.getTID) % 64).toNat]? | return xs.find? (name · == n)
    -- taken out of the reference while it is changed, so its maps are updated in place
    let arr ← ref.swap #[]
    let i? := arr.findIdx? fun c => ptrAddrUnsafe c.xs == ptrAddrUnsafe xs
    let c : Cached α := match i? with
      | some i => arr[i]?.getD { xs }
      | none => { xs }
    let uses := c.uses + 1
    let ix := match c.ix with
      | some ix => some ix
      | none => if uses ≥ ixAfter then
          some (xs.foldl (fun h x => if h.contains (name x) then h else h.insert (name x) x) {})
        else none
    let r := match ix with
      | some ix => ix.get? n
      | none => xs.find? (name · == n)
    let rest := match i? with
      | some i => arr.eraseIdxIfInBounds i
      | none => arr
    ref.set ((#[{ c with uses, ix }] ++ rest).extract 0 slotSize)
    return r

end Clever.NameIx
