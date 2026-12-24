import NatIR.Arm64Fixture
import ARM64.Fixture
import ARM64.ControlValidation
import X64.Validator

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

def dominatorCsePre := natir_dump "../fixtures/dominator-cse.pre.ssa"
def dominatorCsePost := natir_dump "../fixtures/dominator-cse.post.ssa"

theorem dominator_cse : SemEquiv dominatorCsePre dominatorCsePost :=
  validate_sound (by decide +kernel)

def constantBranchPre := natir_dump "../fixtures/constant-branch.pre.ssa"
def constantBranchPost := natir_dump "../fixtures/constant-branch.post.ssa"

theorem constant_branch : SemEquiv constantBranchPre constantBranchPost :=
  validate_sound (by decide +kernel)

def jumpThreadingPre := natir_dump "../fixtures/jump-threading.pre.ssa"
def jumpThreadingPost := natir_dump "../fixtures/jump-threading.post.ssa"

theorem jump_threading : SemEquiv jumpThreadingPre jumpThreadingPost :=
  validate_sound (by decide +kernel)

def scalarLicmPre := natir_dump "../fixtures/scalar-licm.pre.ssa"
def scalarLicmPost := natir_dump "../fixtures/scalar-licm.post.ssa"

theorem scalar_licm : SemEquiv scalarLicmPre scalarLicmPost :=
  validate_sound (by decide +kernel)

def sqliteSerialLengthPre := natir_dump "../fixtures/sqlite-serial-length.pre.ssa"
def sqliteSerialLengthPost := natir_dump "../fixtures/sqlite-serial-length.post.ssa"

theorem sqlite_serial_length : SemEquiv sqliteSerialLengthPre sqliteSerialLengthPost :=
  validate_sound (by decide +kernel)

def sqliteMaskPre := natir_dump "../fixtures/sqlite-mask.pre.ssa"
def sqliteMaskPost := natir_dump "../fixtures/sqlite-mask.post.ssa"

theorem sqlite_mask : SemEquiv sqliteMaskPre sqliteMaskPost :=
  validate_sound (by decide +kernel)

def sqliteVarintLengthPre := natir_dump "../fixtures/sqlite-varint-length.pre.ssa"
def sqliteVarintLengthPost := natir_dump "../fixtures/sqlite-varint-length.post.ssa"

theorem sqlite_varint_length : SemEquiv sqliteVarintLengthPre sqliteVarintLengthPost :=
  validate_sound (by decide +kernel)

def sqliteVarintStepPre := natir_dump "../fixtures/sqlite-varint-step.pre.ssa"
def sqliteVarintStepPost := natir_dump "../fixtures/sqlite-varint-step.post.ssa"

theorem sqlite_varint_step : SemEquiv sqliteVarintStepPre sqliteVarintStepPost :=
  validate_sound (by decide +kernel)

def satHeapLeftPre := natir_dump "../fixtures/sat-heap-left.pre.ssa"
def satHeapLeftPost := natir_dump "../fixtures/sat-heap-left.post.ssa"

theorem sat_heap_left : SemEquiv satHeapLeftPre satHeapLeftPost :=
  validate_sound (by decide +kernel)

def satProofIdPre := natir_dump "../fixtures/sat-proof-id.pre.ssa"
def satProofIdPost := natir_dump "../fixtures/sat-proof-id.post.ssa"

theorem sat_proof_id : SemEquiv satProofIdPre satProofIdPost :=
  validate_sound (by decide +kernel)

def redisAsciiLowerPre := natir_dump "../fixtures/redis-ascii-lower.pre.ssa"
def redisAsciiLowerPost := natir_dump "../fixtures/redis-ascii-lower.post.ssa"

theorem redis_ascii_lower : SemEquiv redisAsciiLowerPre redisAsciiLowerPost :=
  validate_sound (by decide +kernel)

example : validateFlow dominatorCsePre dominatorCsePost = true := by decide +kernel
example : validateFlow constantBranchPre constantBranchPost = true := by decide +kernel
example : validateFlow jumpThreadingPre jumpThreadingPost = true := by decide +kernel
example : validateFlow scalarLicmPre scalarLicmPost = true := by decide +kernel

def arithmeticArm64 := arm64_dump "../fixtures/arithmetic.arm64"
def chachaArm64 := arm64_dump "../fixtures/chacha-quarter-round.arm64"

theorem arithmetic_arm64 : Arm64.LoweringEquiv arithmeticPost arithmeticArm64 :=
  Arm64.validate_arm64_sound (by decide +kernel)

theorem chacha_quarter_round_arm64 : Arm64.LoweringEquiv chachaPost chachaArm64 :=
  Arm64.validate_arm64_sound (by decide +kernel)


def sha256SmallSigma1Pre := natir_dump "../fixtures/sha256-small-sigma1.pre.ssa"
def sha256SmallSigma1Post := natir_dump "../fixtures/sha256-small-sigma1.post.ssa"

theorem sha256_small_sigma1 : SemEquiv sha256SmallSigma1Pre sha256SmallSigma1Post :=
  validate_sound (by decide +kernel)

def arithmeticBytes := arm64_bytes "../fixtures/arithmetic.arm64.bin"
def chachaBytes := arm64_bytes "../fixtures/chacha-quarter-round.arm64.bin"
def sha256SmallSigma1Bytes := arm64_bytes "../fixtures/sha256-small-sigma1.arm64.bin"

theorem arithmetic_to_arm64_bytes : Arm64.TranslationEquiv arithmeticPre arithmeticBytes :=
  Arm64.natir_pre_to_arm64_bytes_sound (post := arithmeticPost)
    (by decide +kernel) (by decide +kernel)

theorem chacha_quarter_round_to_arm64_bytes : Arm64.TranslationEquiv chachaPre chachaBytes :=
  Arm64.natir_pre_to_arm64_bytes_sound (post := chachaPost)
    (by decide +kernel) (by decide +kernel)

theorem sha256_small_sigma1_to_arm64_bytes :
    Arm64.TranslationEquiv sha256SmallSigma1Pre sha256SmallSigma1Bytes :=
  Arm64.natir_pre_to_arm64_bytes_sound (post := sha256SmallSigma1Post)
    (by decide +kernel) (by decide +kernel)


def arithmeticX64Bytes := byte_fixture "../fixtures/arithmetic.x64.bin"
def chachaX64Bytes := byte_fixture "../fixtures/chacha-quarter-round.x64.bin"
def sha256SmallSigma1X64Bytes := byte_fixture "../fixtures/sha256-small-sigma1.x64.bin"

theorem arithmetic_to_x64_bytes : X64.TranslationEquiv arithmeticPre arithmeticX64Bytes :=
  X64.natir_pre_to_x64_bytes_sound (post := arithmeticPost)
    (by decide +kernel) (by decide +kernel)

theorem chacha_quarter_round_to_x64_bytes : X64.TranslationEquiv chachaPre chachaX64Bytes :=
  X64.natir_pre_to_x64_bytes_sound (post := chachaPost)
    (by decide +kernel) (by decide +kernel)

theorem sha256_small_sigma1_to_x64_bytes :
    X64.TranslationEquiv sha256SmallSigma1Pre sha256SmallSigma1X64Bytes :=
  X64.natir_pre_to_x64_bytes_sound (post := sha256SmallSigma1Post)
    (by decide +kernel) (by decide +kernel)

theorem arithmetic_dual_arch :
    Arm64.TranslationEquiv arithmeticPre arithmeticBytes ∧
    X64.TranslationEquiv arithmeticPre arithmeticX64Bytes :=
  ⟨arithmetic_to_arm64_bytes, arithmetic_to_x64_bytes⟩

theorem chacha_quarter_round_dual_arch :
    Arm64.TranslationEquiv chachaPre chachaBytes ∧
    X64.TranslationEquiv chachaPre chachaX64Bytes :=
  ⟨chacha_quarter_round_to_arm64_bytes, chacha_quarter_round_to_x64_bytes⟩

theorem sha256_small_sigma1_dual_arch :
    Arm64.TranslationEquiv sha256SmallSigma1Pre sha256SmallSigma1Bytes ∧
    X64.TranslationEquiv sha256SmallSigma1Pre sha256SmallSigma1X64Bytes :=
  ⟨sha256_small_sigma1_to_arm64_bytes, sha256_small_sigma1_to_x64_bytes⟩

def scalarLicmArm64Bytes := byte_fixture "../fixtures/scalar-licm.arm64.bin"
def redisAsciiLowerArm64Bytes := byte_fixture "../fixtures/redis-ascii-lower.arm64.bin"

theorem scalar_licm_to_arm64_bytes :
    Arm64.ControlTranslationEquiv scalarLicmPre scalarLicmArm64Bytes :=
  Arm64.natir_pre_to_arm64_control_bytes_sound (post := scalarLicmPost)
    (by decide +kernel) (by decide +kernel)

theorem redis_ascii_lower_to_arm64_bytes :
    Arm64.ControlTranslationEquiv redisAsciiLowerPre redisAsciiLowerArm64Bytes :=
  Arm64.natir_pre_to_arm64_control_bytes_sound (post := redisAsciiLowerPost)
    (by decide +kernel) (by decide +kernel)

end NatIR.RealPasses
