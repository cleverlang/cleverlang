import NatIR.Flow

namespace NatIR

/-- Fast block matching for general scalar CFGs, with a path-sensitive replay fallback. -/
def validate (pre post : Function) : Bool :=
  validateBlocks pre post || validateFlow pre post

end NatIR
