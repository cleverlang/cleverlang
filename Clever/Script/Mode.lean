import Clever.Syntax.Token

/-!
# Clever.Script.Mode — what Elab needs to know in script mode (SPEC-v3 §7.1)

A `.clvs` script elaborates with two relaxations, both recorded in the position index so
that `clever promote` can write them out:

* an unsuffixed integer literal with no expected type is a `U64` (index entry `litU64`), and
  an unsuffixed float literal an `F64` (`litF64`);
* a by-value read of a heap variable (a move, SPEC-v3 §2.3) that would leave the variable
  used again later becomes `x.share()` (index entry `share`). "Used again later" is decided
  on the script's tokens: the name occurs again after the read, or the read is inside a
  loop that the variable was declared before (the next iteration reads it again). This
  shares at least wherever Clever would report "used after move"; a share where none was
  needed (a later use on another branch) only costs a reference count, since heap values
  are copy-on-write. Heap values are never affine in this stage (capabilities are not heap
  values), so the rule that affine values are never shared holds trivially.

Owner: `script`.
-/

namespace Clever.Script

structure Info where
  /-- Every identifier token of the script, with its position. -/
  uses : Array (String × Pos) := #[]
  /-- The token range `[start, stop)` of each loop (`for`/`while` and its body). -/
  loops : Array (Pos × Pos) := #[]
  deriving Inhabited

/-- Is the variable `n` (declared at `decl`) read again after a read at `p`? -/
def Info.usedLater (si : Info) (n : String) (decl p : Pos) : Bool :=
  si.uses.any (fun (m, q) => m == n && Pos.lt p q) ||
  si.loops.any (fun (a, b) => Pos.lt decl a && !Pos.lt p a && Pos.lt p b)

end Clever.Script
