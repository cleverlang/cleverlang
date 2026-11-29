import NatIR.Fixture
import ARM64.Validation

namespace NatIR.Arm64

/-- Embed the file's bytes as a Lean literal. Instruction decoding runs in the kernel. -/
macro "arm64_bytes " relative:str : term => `(byte_fixture $relative)

end NatIR.Arm64
