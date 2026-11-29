import NatIR.Fixture

namespace NatIR.RealPasses

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def arithmeticPre := natir_dump "../fixtures/arithmetic.pre.ssa"
def arithmeticPost := natir_dump "../fixtures/arithmetic.post.ssa"

def signedBranchPre := natir_dump "../fixtures/signed-branch.pre.ssa"
def signedBranchPost := natir_dump "../fixtures/signed-branch.post.ssa"

def chachaPre := natir_dump "../fixtures/chacha-quarter-round.pre.ssa"
def chachaPost := natir_dump "../fixtures/chacha-quarter-round.post.ssa"

def sha256BenchmarkPre := natir_dump "../fixtures/sha256-benchmark.pre.ssa"
def sha256BenchmarkPost := natir_dump "../fixtures/sha256-benchmark.post.ssa"

def sha256PortablePre := natir_dump "../fixtures/sha256-portable.pre.ssa"
def sha256PortablePost := natir_dump "../fixtures/sha256-portable.post.ssa"

theorem arithmetic : SemEquiv arithmeticPre arithmeticPost :=
  validate_sound (by decide +kernel)

theorem signed_branch : SemEquiv signedBranchPre signedBranchPost :=
  validate_sound (by decide +kernel)

theorem chacha_quarter_round : SemEquiv chachaPre chachaPost :=
  validate_sound (by decide +kernel)

theorem sha256_benchmark_compression : SemEquiv sha256BenchmarkPre sha256BenchmarkPost :=
  validate_sound (by decide +kernel)

theorem sha256_portable_compression : SemEquiv sha256PortablePre sha256PortablePost :=
  validate_sound (by decide +kernel)

end NatIR.RealPasses
