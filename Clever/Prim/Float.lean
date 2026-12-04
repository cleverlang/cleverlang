import Clever.Prim.Base
import Clever.Prim.SoftFloat

/-!
# Clever.Prim.Float — the float primitives (SPEC-v3 §5.7)

Owner: `gpu`. In Flow an `F32` is a `bv 32` and an `F64` a `bv 64` holding the IEEE 754 bit
pattern; every float operation is one of these primitives, so no other stage looks inside
a float. The reference semantics (`eval`) is `Clever/Prim/SoftFloat.lean`: exact results
rounded once to nearest even, subnormals kept, NaN results canonical. The C printer uses
the C operators on `float`/`double` (correctly rounded by IEEE 754, no contraction: each
operation is its own statement and the prelude turns `FP_CONTRACT` off), the wasm C dialect
the same except `fma`, which wasm lacks and which is computed in integers
(`clv_fma32`/`clv_fma64` below). NaN payloads are never observable: `toBits` and every
rendering canonicalise.

The primitives have no surface names: Elab (`Clever/Core/Elab.lean`) types the float
operators and methods itself and never asks this family, so no user name is reserved.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand BinOp)
open Clever.Prim

/-- IEEE comparisons. -/
inductive FCmp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, Inhabited, DecidableEq

def FCmp.name : FCmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

def FCmp.cOp : FCmp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The float primitives. `w` is `w32` (`F32`) or `w64` (`F64`). -/
inductive FloatPrim where
  | add (w : W) | sub (w : W) | mul (w : W) | div (w : W)
  | sqrt (w : W) | rsqrt (w : W)
  /-- `fma(a, b, c) = a * b + c`, rounded once. -/
  | fma (w : W)
  /-- Sign flip and sign clear: bit operations, exact also on NaN. -/
  | neg (w : W) | abs (w : W)
  | cmp (op : FCmp) (w : W)
  /-- `F32 ↔ F64` (`src ≠ dst`). -/
  | cvt (src dst : W)
  /-- An integer of width `src` (signed or not, `src ≤ 64`) to the float `dst`, rounded. -/
  | ofInt (signed : Bool) (src dst : W)
  /-- Truncation toward zero of the float `src` to an integer of width `dst`; `0` when it
  does not fit (or NaN, ±∞). Lower guards it with `toIntOk` and traps `overflow`. -/
  | toInt (signed : Bool) (src dst : W)
  /-- Does the float `src` truncate to an integer of width `dst`? -/
  | toIntOk (signed : Bool) (src dst : W)
  /-- `x.toBits()`: the bits, NaN canonicalised. -/
  | toBits (w : W)
  /-- `F32.fromBits(b)`: the identity on bits. -/
  | fromBits (w : W)
  /-- `x.fast()` / `y.exact()`: the identity on bits between `F32` and `FastF32`. -/
  | relabel (w : W)
  /-- The operation `p` on `FastF32` (SPEC-v3 §5.7): the same as `p` on every CPU target
  (IEEE; contraction would be allowed, none is done), approximate on Metal (native fast
  math: flushing, `fast::divide`, `fast::sqrt`). -/
  | fast (p : FloatPrim)
  deriving Repr, BEq, Inhabited

namespace FloatPrim

def names : List String := []

def fmtOf (w : W) : SoftFloat.Fmt := if w == .w32 then SoftFloat.f32 else SoftFloat.f64

def tag (w : W) : String := s!"f{w.bits}"

/-- The exact operation behind a `fast` one. -/
def exact : FloatPrim → FloatPrim
  | .fast p => p.exact
  | p => p

def name : FloatPrim → String
  | .fast p => s!"fast.{p.name}"
  | .relabel w => s!"{tag w}.relabel"
  | .add w => s!"{tag w}.add" | .sub w => s!"{tag w}.sub" | .mul w => s!"{tag w}.mul"
  | .div w => s!"{tag w}.div" | .sqrt w => s!"{tag w}.sqrt" | .rsqrt w => s!"{tag w}.rsqrt" | .fma w => s!"{tag w}.fma"
  | .neg w => s!"{tag w}.neg" | .abs w => s!"{tag w}.abs"
  | .cmp op w => s!"{tag w}.{op.name}"
  | .cvt s d => s!"{tag s}.to{tag d}"
  | .ofInt sg s d => s!"{tag d}.from{if sg then "i" else "u"}{s.bits}"
  | .toInt sg s d => s!"{tag s}.trunc{if sg then "i" else "u"}{d.bits}"
  | .toIntOk sg s d => s!"{tag s}.fits{if sg then "i" else "u"}{d.bits}"
  | .toBits w => s!"{tag w}.toBits" | .fromBits w => s!"{tag w}.fromBits"

/-- Elab never asks this family (see the module doc). -/
def typeOf (_name : String) (_form : Form) (_args : List ArgInfo) :
    Option (Except String (Typing FloatPrim)) := none

def flowSig : FloatPrim → Sig
  | .add w | .sub w | .mul w | .div w => ⟨[.bv w, .bv w], [.bv w]⟩
  | .sqrt w | .rsqrt w | .neg w | .abs w | .toBits w | .fromBits w | .relabel w => ⟨[.bv w], [.bv w]⟩
  | .fast p => p.flowSig
  | .fma w => ⟨[.bv w, .bv w, .bv w], [.bv w]⟩
  | .cmp _ w => ⟨[.bv w, .bv w], [.bv .w1]⟩
  | .cvt s d => ⟨[.bv s], [.bv d]⟩
  | .ofInt _ s d => ⟨[.bv s], [.bv d]⟩
  | .toInt _ s d => ⟨[.bv s], [.bv d]⟩
  | .toIntOk _ s _ => ⟨[.bv s], [.bv .w1]⟩

private def b (c : Bool) : PVal := .bv .w1 (if c then 1 else 0)

/-- **Reference semantics** (`Clever/Prim/SoftFloat.lean`). -/
def eval : FloatPrim → List PVal → List PVal
  | .add w, [.bv _ x, .bv _ y] => [.bv w (SoftFloat.add (fmtOf w) x y)]
  | .sub w, [.bv _ x, .bv _ y] => [.bv w (SoftFloat.sub (fmtOf w) x y)]
  | .mul w, [.bv _ x, .bv _ y] => [.bv w (SoftFloat.mul (fmtOf w) x y)]
  | .div w, [.bv _ x, .bv _ y] => [.bv w (SoftFloat.div (fmtOf w) x y)]
  | .sqrt w, [.bv _ x] => [.bv w (SoftFloat.sqrt (fmtOf w) x)]
  | .rsqrt w, [.bv _ x] =>
    let f := fmtOf w
    [.bv w (SoftFloat.div f (SoftFloat.ofInt f false 1) (SoftFloat.sqrt f x))]
  | .fma w, [.bv _ x, .bv _ y, .bv _ z] => [.bv w (SoftFloat.fma (fmtOf w) x y z)]
  | .neg w, [.bv _ x] => [.bv w (SoftFloat.neg (fmtOf w) x)]
  | .abs w, [.bv _ x] => [.bv w (SoftFloat.abs (fmtOf w) x)]
  | .cmp op w, [.bv _ x, .bv _ y] =>
    let f := fmtOf w
    [b (match op with
      | .eq => SoftFloat.eq f x y | .ne => SoftFloat.ne f x y | .lt => SoftFloat.lt f x y
      | .le => SoftFloat.le f x y | .gt => SoftFloat.gt f x y | .ge => SoftFloat.ge f x y)]
  | .cvt s d, [.bv _ x] => [.bv d (SoftFloat.cvt (fmtOf s) (fmtOf d) x)]
  | .ofInt sg s d, [.bv _ x] =>
    let i := if sg then s.sval x else (x : Int)
    [.bv d (SoftFloat.ofInt (fmtOf d) (i < 0) i.natAbs)]
  | .toInt sg s d, [.bv _ x] => [.bv d (SoftFloat.toInt (fmtOf s) sg d.bits x)]
  | .toIntOk sg s d, [.bv _ x] => [b (SoftFloat.toIntOk (fmtOf s) sg d.bits x)]
  | .toBits w, [.bv _ x] => [.bv w (SoftFloat.canon (fmtOf w) x)]
  | .fromBits w, [.bv _ x] => [.bv w x]
  | .relabel w, [.bv _ x] => [.bv w x]
  | .fast p, xs => eval p xs
  | _, _ => []

/-- The signature of the `w32` limb form (Legalize `keepFloat`): every operand and result a
`bv 32`, a 64-bit one two of them (lo, hi). -/
def limbSig (p : FloatPrim) : Sig :=
  let l (ts : List VTy) : List VTy := ts.flatMap fun t => if t == .bv .w64 then [.bv .w32, .bv .w32] else [.bv .w32]
  ⟨l p.flowSig.params, l p.flowSig.results⟩

/-- `eval` also on the `w32` limb form (Legalize `keepFloat`): a 64-bit operand arrives as
two `bv 32` limbs (lo, hi), which are joined first. The results are not split (a `bv 32`
operand list does not say whether the results are wanted as limbs); a caller with more
destinations than results splits them with `splitLimbs`. -/
def evalAny (p : FloatPrim) (args : List PVal) : List PVal :=
  let rec join : List VTy → List PVal → Option (List PVal)
    | [], [] => some []
    | .bv .w64 :: ts, .bv .w32 lo :: .bv _ hi :: rest => (join ts rest).map (.bv .w64 (lo + hi * 2 ^ 32) :: ·)
    | .bv w :: ts, .bv _ x :: rest => (join ts rest).map (.bv w x :: ·)
    | _, _ => none
  match join p.flowSig.params args with
  | some js => p.eval js
  | none => []

/-- Results in the `w32` limb form: every 64-bit value as (lo, hi). -/
def splitLimbs (rs : List PVal) : List PVal :=
  rs.flatMap fun
    | .bv .w64 n => [.bv .w32 (n % 2 ^ 32), .bv .w32 (n / 2 ^ 32)]
    | v => [v]

/-! ## C -/

private def cF (w : W) : String := if w == .w32 then "float" else "double"
private def uT (w : W) : String := s!"uint{w.bits}_t"
private def iT (w : W) : String := s!"int{w.bits}_t"
private def fIn (w : W) (a : String) : String := s!"clv_f{w.bits}({a})"
private def fOut (w : W) (e : String) : String := s!"clv_b{w.bits}({e})"
private def sgn (w : W) : String := if w == .w32 then "0x80000000u" else "0x8000000000000000ull"
private def magMask (w : W) : String := if w == .w32 then "0x7fffffffu" else "0x7fffffffffffffffull"
private def infBits (w : W) : String := if w == .w32 then "0x7f800000u" else "0x7ff0000000000000ull"
private def qnanBits (w : W) : String := if w == .w32 then "0x7fc00000u" else "0x7ff8000000000000ull"

/-- Precision (significand bits) of the float format of width `w`. -/
def prec (w : W) : Nat := if w == .w32 then 24 else 53

/-- The C range test of truncating the float `x` (format `src`) to an integer of width `d`:
`lo < x < hi`, with bounds exact in the format (for a lower bound `-2^(n-1) - 1` that the
format cannot hold, `x >= -2^(n-1)`, which is the same set of floats). -/
def rangeC (sg : Bool) (src d : W) (x : String) : String :=
  let suf := if src == .w32 then "f" else ""
  let lit (i : Int) : String := s!"{i}.0{suf}"
  let n := d.bits
  if !sg then s!"({x} > {lit (-1)} && {x} < {lit (2 ^ n)})"
  else
    let lo : String := if n ≤ prec src then s!"{x} > {lit (-(2 ^ (n - 1) : Int) - 1)}"
      else s!"{x} >= {lit (-(2 ^ (n - 1) : Int))}"
    s!"({lo} && {x} < {lit (2 ^ (n - 1))})"

/-- The width of the C float that argument `i` of `p` is read as (`fIn`), if it is read as
one. The C backend may hold such an argument in a `float`/`double` local (`emitC`'s
`fltArgs`). -/
def cFloatArg : FloatPrim → Nat → Option W
  | .add w, i | .sub w, i | .mul w, i | .div w, i | .cmp _ w, i => if i < 2 then some w else none
  | .sqrt w, 0 | .rsqrt w, 0 => some w
  | .cvt s _, 0 | .toInt _ s _, 0 | .toIntOk _ s _, 0 => some s
  | .fast p, i => cFloatArg p i
  | _, _ => none

/-- The width of the C float `p`'s result is computed as (`fOut`), if it is one. The C
backend may write such a result into a `float`/`double` local (`emitC`'s `fltDst`). -/
def cFloatResult : FloatPrim → Option W
  | .add w | .sub w | .mul w | .div w | .sqrt w | .rsqrt w => some w
  | .cvt _ t | .ofInt _ _ t => some t
  | .fast p => cFloatResult p
  | _ => none

/-- The C statements of `p`. An argument flagged in `fltArgs` is already a C float of the
width `cFloatArg` gives (no `clv_f32`/`clv_f64` around it), and with `fltDst` the result is
stored as a C float (no `clv_b32`/`clv_b64`): the C backend keeps a float that is only ever
used as one in a `float`/`double` local (`Backend/C.lean`, `floatLocals`). Flags on slots
that `cFloatArg`/`cFloatResult` do not name are ignored. -/
def emitC (p : FloatPrim) (wasm : Bool) (dsts args : List String) (fltDst : Bool := false)
    (fltArgs : List Bool := []) : Except String (List String) :=
  let fi (k : Nat) (w : W) (a : String) : String :=
    if fltArgs.getD k false && cFloatArg p k == some w then a else fIn w a
  let fo (w : W) (e : String) : String :=
    if fltDst && cFloatResult p == some w then e else fOut w e
  match p, dsts, args with
  | .add w, [d], [a, c] => .ok [s!"{d} = {fo w s!"{fi 0 w a} + {fi 1 w c}"};"]
  | .sub w, [d], [a, c] => .ok [s!"{d} = {fo w s!"{fi 0 w a} - {fi 1 w c}"};"]
  | .mul w, [d], [a, c] => .ok [s!"{d} = {fo w s!"{fi 0 w a} * {fi 1 w c}"};"]
  | .div w, [d], [a, c] => .ok [s!"{d} = {fo w s!"{fi 0 w a} / {fi 1 w c}"};"]
  | .sqrt w, [d], [a] =>
    let fn := if w == .w32 then "__builtin_sqrtf" else "__builtin_sqrt"
    .ok [s!"{d} = {fo w s!"{fn}({fi 0 w a})"};"]
  | .rsqrt w, [d], [a] =>
    let fn := if w == .w32 then "__builtin_sqrtf" else "__builtin_sqrt"
    let one := if w == .w32 then "1.0f" else "1.0"
    .ok [s!"{d} = {fo w s!"({one} / {fn}({fi 0 w a}))"};"]
  | .fma w, [d], [a, c, e] =>
    -- wasm has no fused multiply-add: the integer algorithm of the prelude; natively the
    -- hardware instruction where the target has one
    if wasm then .ok [s!"{d} = clv_fma{w.bits}({a}, {c}, {e});"]
    else .ok [s!"{d} = clv_fmah{w.bits}({a}, {c}, {e});"]
  | .neg w, [d], [a] => .ok [s!"{d} = ({uT w})({a}) ^ {sgn w};"]
  | .abs w, [d], [a] => .ok [s!"{d} = ({uT w})({a}) & {magMask w};"]
  | .cmp op w, [d], [a, c] => .ok [s!"{d} = {fi 0 w a} {op.cOp} {fi 1 w c};"]
  | .cvt s t, [d], [a] => .ok [s!"{d} = {fo t s!"({cF t}){fi 0 s a}"};"]
  | .ofInt sg s t, [d], [a] =>
    let it := if sg then iT s else uT s
    .ok [s!"{d} = {fo t s!"({cF t})({it})({a})"};"]
  | .toInt sg s t, [d], [a] =>
    let it := if sg then iT t else uT t
    .ok [s!"\{ {cF s} clv_x = {fi 0 s a}; {d} = {rangeC sg s t "clv_x"} ? ({uT t})({it})clv_x : 0; }"]
  | .toIntOk sg s t, [d], [a] =>
    .ok [s!"\{ {cF s} clv_x = {fi 0 s a}; {d} = {rangeC sg s t "clv_x"}; }"]
  | .toBits w, [d], [a] =>
    .ok [s!"{d} = ((({uT w})({a})) & {magMask w}) > {infBits w} ? {qnanBits w} : ({uT w})({a});"]
  | .fromBits _, [d], [a] | .relabel _, [d], [a] => .ok [s!"{d} = {a};"]
  | .fast p, ds, as => emitC p wasm ds as fltDst fltArgs
  | _, _, _ => .error s!"C backend: primitive {p.name}: wrong number of operands"

/-- The integer fused multiply-add of the wasm C dialect (and of native targets without an
FMA instruction): the exact product of the two significands in 128 bits, the addend aligned
to it with a sticky bit, one rounding to nearest even. Special values follow IEEE 754; a NaN
result is the canonical quiet NaN. One generic routine serves both widths. The 128-bit
integers are pairs of `uint64_t` (`clv_u2`), not `__int128`, whose shifts and products are
compiler-rt calls that the wasm link does not have. -/
def fmaSoftC : List String := [
  "typedef struct { uint64_t hi, lo; } clv_u2;",
  "static inline __attribute__((unused)) clv_u2 clv_u2_shl(clv_u2 x, int s) {",
  "  clv_u2 r; if (s == 0) return x;",
  "  if (s >= 128) { r.hi = 0; r.lo = 0; } else if (s >= 64) { r.hi = x.lo << (s - 64); r.lo = 0; }",
  "  else { r.hi = (x.hi << s) | (x.lo >> (64 - s)); r.lo = x.lo << s; } return r; }",
  "static inline __attribute__((unused)) clv_u2 clv_u2_shr(clv_u2 x, int s) {",
  "  clv_u2 r; if (s == 0) return x;",
  "  if (s >= 128) { r.hi = 0; r.lo = 0; } else if (s >= 64) { r.lo = x.hi >> (s - 64); r.hi = 0; }",
  "  else { r.lo = (x.lo >> s) | (x.hi << (64 - s)); r.hi = x.hi >> s; } return r; }",
  "/* the low s bits of x (0 <= s < 128) */",
  "static inline __attribute__((unused)) clv_u2 clv_u2_low(clv_u2 x, int s) {",
  "  if (s >= 64) { if (s < 128) x.hi &= (s == 64 ? 0 : (~(uint64_t)0 >> (128 - s))); }",
  "  else { x.hi = 0; x.lo &= s == 0 ? 0 : (~(uint64_t)0 >> (64 - s)); } return x; }",
  "static inline __attribute__((unused)) clv_u2 clv_u2_add(clv_u2 a, clv_u2 b) {",
  "  clv_u2 r; r.lo = a.lo + b.lo; r.hi = a.hi + b.hi + (r.lo < a.lo); return r; }",
  "static inline __attribute__((unused)) clv_u2 clv_u2_sub(clv_u2 a, clv_u2 b) {",
  "  clv_u2 r; r.lo = a.lo - b.lo; r.hi = a.hi - b.hi - (a.lo < b.lo); return r; }",
  "static inline __attribute__((unused)) int clv_u2_cmp(clv_u2 a, clv_u2 b) {",
  "  return a.hi != b.hi ? (a.hi < b.hi ? -1 : 1) : (a.lo != b.lo ? (a.lo < b.lo ? -1 : 1) : 0); }",
  "static inline __attribute__((unused)) int clv_u2_zero(clv_u2 a) { return (a.hi | a.lo) == 0; }",
  "static inline __attribute__((unused)) int clv_u2_clz(clv_u2 a) {",
  "  return a.hi ? __builtin_clzll(a.hi) : (a.lo ? 64 + __builtin_clzll(a.lo) : 128); }",
  "static inline __attribute__((unused)) clv_u2 clv_u2_of(uint64_t x) { clv_u2 r; r.hi = 0; r.lo = x; return r; }",
  "static inline __attribute__((unused)) clv_u2 clv_u2_mul(uint64_t a, uint64_t b) {",
  "  uint64_t a0 = a & 0xffffffffu, a1 = a >> 32, b0 = b & 0xffffffffu, b1 = b >> 32;",
  "  uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;",
  "  uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffu) + (p10 & 0xffffffffu);",
  "  clv_u2 r; r.lo = (mid << 32) | (p00 & 0xffffffffu);",
  "  r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32); return r; }",
  "/* round sign * m * 2^e (m < 2^127, a sticky bit already folded into bit 0) to the format */",
  "static inline __attribute__((unused)) uint64_t clv_fround(int neg, clv_u2 m, int e, int mb, int eb) {",
  "  int bias = (1 << (eb - 1)) - 1, emin = 1 - bias;",
  "  uint64_t sg = neg ? (uint64_t)1 << (eb + mb) : 0;",
  "  if (clv_u2_zero(m)) return sg;",
  "  int top = e + 127 - clv_u2_clz(m);",
  "  int q = top - mb; if (q < emin - mb) q = emin - mb;",
  "  uint64_t k;",
  "  if (q <= e) { k = clv_u2_shl(m, e - q).lo; }",
  "  else {",
  "    int s = q - e;",
  "    clv_u2 r, half;",
  "    if (s > 128) { k = 0; r = clv_u2_of(1); half = clv_u2_of(2); }",
  "    else if (s == 128) { k = 0; r = m; half = clv_u2_shl(clv_u2_of(1), 127); }",
  "    else { k = clv_u2_shr(m, s).lo; r = clv_u2_low(m, s); half = clv_u2_shl(clv_u2_of(1), s - 1); }",
  "    int c = clv_u2_cmp(r, half);",
  "    if (c > 0 || (c == 0 && (k & 1))) k += 1;",
  "    if (k == ((uint64_t)1 << (mb + 1))) { k >>= 1; q += 1; }",
  "  }",
  "  if (k < ((uint64_t)1 << mb)) return sg | k;",
  "  int be = q + mb + bias;",
  "  if (be >= (1 << eb) - 1) return sg | ((uint64_t)((1 << eb) - 1) << mb);",
  "  return sg | ((uint64_t)be << mb) | (k - ((uint64_t)1 << mb));",
  "}",
  "static inline __attribute__((unused)) uint64_t clv_fma_bits(uint64_t a, uint64_t b, uint64_t c, int mb, int eb) {",
  "  uint64_t emask = ((uint64_t)1 << eb) - 1, fmask = ((uint64_t)1 << mb) - 1;",
  "  uint64_t qnan = (emask << mb) | ((uint64_t)1 << (mb - 1));",
  "  int bias = (int)(emask >> 1);",
  "  int na = (int)((a >> (eb + mb)) & 1), nb = (int)((b >> (eb + mb)) & 1), nc = (int)((c >> (eb + mb)) & 1);",
  "  uint64_t ea = (a >> mb) & emask, eb_ = (b >> mb) & emask, ec = (c >> mb) & emask;",
  "  uint64_t fa = a & fmask, fb = b & fmask, fc = c & fmask;",
  "  int np = na ^ nb;",
  "  if ((ea == emask && fa) || (eb_ == emask && fb) || (ec == emask && fc)) return qnan;",
  "  int za = ea == 0 && fa == 0, zb = eb_ == 0 && fb == 0;",
  "  if ((ea == emask && zb) || (eb_ == emask && za)) return qnan;",
  "  if (ea == emask || eb_ == emask) {",
  "    if (ec == emask && nc != np) return qnan;",
  "    return ((uint64_t)np << (eb + mb)) | (emask << mb);",
  "  }",
  "  if (ec == emask) return c;",
  "  /* finite: value = m * 2^e */",
  "  uint64_t ma = ea ? fa | ((uint64_t)1 << mb) : fa, mbv = eb_ ? fb | ((uint64_t)1 << mb) : fb;",
  "  uint64_t mc = ec ? fc | ((uint64_t)1 << mb) : fc;",
  "  int xa = (ea ? (int)ea : 1) - bias - mb, xb = (eb_ ? (int)eb_ : 1) - bias - mb;",
  "  int xc = (ec ? (int)ec : 1) - bias - mb;",
  "  clv_u2 p = clv_u2_mul(ma, mbv); int ep = xa + xb;",
  "  if (clv_u2_zero(p) && mc == 0) return (uint64_t)(np && nc) << (eb + mb);",
  "  if (clv_u2_zero(p)) return clv_fround(nc, clv_u2_of(mc), xc, mb, eb);",
  "  if (mc == 0) return clv_fround(np, p, ep, mb, eb);",
  "  /* align: both with their top bit at bit 125 */",
  "  clv_u2 P = p, C = clv_u2_of(mc); int eP = ep, eC = xc;",
  "  { int sh = clv_u2_clz(P) - 2; P = clv_u2_shl(P, sh); eP -= sh; }",
  "  { int sh = clv_u2_clz(C) - 2; C = clv_u2_shl(C, sh); eC -= sh; }",
  "  int neg1 = np, neg2 = nc;",
  "  if (eC > eP || (eC == eP && clv_u2_cmp(C, P) > 0)) {",
  "    clv_u2 t = P; P = C; C = t; int u = eP; eP = eC; eC = u; u = neg1; neg1 = neg2; neg2 = u; }",
  "  int d = eP - eC; int sticky = 0;",
  "  if (d > 0) {",
  "    if (d >= 126) { sticky = !clv_u2_zero(C); C = clv_u2_of(0); }",
  "    else { sticky = !clv_u2_zero(clv_u2_low(C, d)); C = clv_u2_shr(C, d); }",
  "  }",
  "  /* one guard position below: work at e - 1 so the sticky bit cannot reach the kept bits */",
  "  P = clv_u2_shl(P, 1); C = clv_u2_shl(C, 1); eP -= 1;",
  "  clv_u2 s;",
  "  if (neg1 == neg2) s = clv_u2_add(clv_u2_add(P, C), clv_u2_of((uint64_t)sticky));",
  "  else s = clv_u2_sub(clv_u2_sub(P, C), clv_u2_of((uint64_t)sticky));",
  "  if (clv_u2_zero(s)) return 0;",
  "  if (sticky) s.lo |= 1;",
  "  return clv_fround(neg1, s, eP, mb, eb);",
  "}",
  "static inline __attribute__((unused)) uint32_t clv_fma32(uint32_t a, uint32_t b, uint32_t c) { return (uint32_t)clv_fma_bits(a, b, c, 23, 8); }",
  "static inline __attribute__((unused)) uint64_t clv_fma64(uint64_t a, uint64_t b, uint64_t c) { return clv_fma_bits(a, b, c, 52, 11); }"]

def cPrelude (wasm : Bool) (used : List FloatPrim) : List String :=
  if used.isEmpty then [] else
  let base := [
    "#pragma STDC FP_CONTRACT OFF",
    "static inline __attribute__((unused)) float clv_f32(uint32_t b) { float f; __builtin_memcpy(&f, &b, 4); return f; }",
    "static inline __attribute__((unused)) uint32_t clv_b32(float f) { uint32_t b; __builtin_memcpy(&b, &f, 4); return b; }",
    "static inline __attribute__((unused)) double clv_f64(uint64_t b) { double f; __builtin_memcpy(&f, &b, 8); return f; }",
    "static inline __attribute__((unused)) uint64_t clv_b64(double f) { uint64_t b; __builtin_memcpy(&b, &f, 8); return b; }"]
  let anyFma := used.any (·.exact matches .fma _)
  let soft := if anyFma then fmaSoftC else []
  let hard := if anyFma && !wasm then [
    "#if defined(__aarch64__) || defined(__FMA__)",
    "static inline __attribute__((unused)) uint32_t clv_fmah32(uint32_t a, uint32_t b, uint32_t c) { return clv_b32(__builtin_fmaf(clv_f32(a), clv_f32(b), clv_f32(c))); }",
    "static inline __attribute__((unused)) uint64_t clv_fmah64(uint64_t a, uint64_t b, uint64_t c) { return clv_b64(__builtin_fma(clv_f64(a), clv_f64(b), clv_f64(c))); }",
    "#else",
    "#define clv_fmah32 clv_fma32",
    "#define clv_fmah64 clv_fma64",
    "#endif"] else []
  base ++ soft ++ hard

/-! ## Lean model -/

def emitLean (p : FloatPrim) (args : List String) : String :=
  match p, args with
  | .add w, [a, c] => s!"(Flt.add{w.bits} {a} {c})"
  | .sub w, [a, c] => s!"(Flt.sub{w.bits} {a} {c})"
  | .mul w, [a, c] => s!"(Flt.mul{w.bits} {a} {c})"
  | .div w, [a, c] => s!"(Flt.div{w.bits} {a} {c})"
  | .sqrt w, [a] => s!"(Flt.sqrt{w.bits} {a})"
  | .rsqrt w, [a] => s!"(Flt.rsqrt{w.bits} {a})"
  | .fma w, [a, c, e] => s!"(Flt.fma{w.bits} {a} {c} {e})"
  | .neg w, [a] => s!"(Flt.neg{w.bits} {a})"
  | .abs w, [a] => s!"(Flt.abs{w.bits} {a})"
  | .cmp op w, [a, c] => s!"(Flt.{op.name}{w.bits} {a} {c})"
  | .cvt s d, [a] => s!"(Flt.cvt{s.bits}to{d.bits} {a})"
  | .ofInt true _ d, [a] => s!"(Flt.ofInt{d.bits} ({a}).toBitVec.toInt)"
  | .ofInt false _ d, [a] => s!"(Flt.ofInt{d.bits} (({a}).toNat : Int))"
  | .toInt sg s d, [a] =>
    let n := s!"(Flt.toInt{s.bits} {sg} {d.bits} {a})"
    s!"(UInt{d.bits}.ofNat {n})"
  | .toIntOk sg s d, [a] => s!"(Flt.toIntOk{s.bits} {sg} {d.bits} {a})"
  | .toBits w, [a] => s!"(Flt.toBits{w.bits} {a})"
  | .fromBits w, [a] => s!"(Flt.fromBits{w.bits} {a})"
  | .relabel _, [a] => a
  | .fast p, as => emitLean p as
  | _, _ => "sorry"

/-- The model's float types and operations: `F32`/`F64` wrap their bits; each operation is
the `SoftFloat` definition the interpreter runs (`Clever/Backend/LeanModel.lean` prints
`SoftFloat.lean` itself before these lines). -/
def leanPrelude (used : List FloatPrim) : List String :=
  if used.isEmpty then [] else
  let one (w : W) : List String :=
    let n := w.bits
    let f := if w == .w32 then "Clever.SoftFloat.f32" else "Clever.SoftFloat.f64"
    let u := s!"UInt{n}"
    let un := s!"(fun (x : Nat) => (⟨{u}.ofNat x⟩ : F{n}))"
    [s!"def Flt.add{n} (a b : F{n}) : F{n} := {un} (Clever.SoftFloat.add {f} a.bits.toNat b.bits.toNat)",
     s!"def Flt.sub{n} (a b : F{n}) : F{n} := {un} (Clever.SoftFloat.sub {f} a.bits.toNat b.bits.toNat)",
     s!"def Flt.mul{n} (a b : F{n}) : F{n} := {un} (Clever.SoftFloat.mul {f} a.bits.toNat b.bits.toNat)",
     s!"def Flt.div{n} (a b : F{n}) : F{n} := {un} (Clever.SoftFloat.div {f} a.bits.toNat b.bits.toNat)",
     s!"def Flt.sqrt{n} (a : F{n}) : F{n} := {un} (Clever.SoftFloat.sqrt {f} a.bits.toNat)",
     s!"def Flt.rsqrt{n} (a : F{n}) : F{n} := {un} (Clever.SoftFloat.div {f} (Clever.SoftFloat.ofInt {f} false 1) (Clever.SoftFloat.sqrt {f} a.bits.toNat))",
     s!"def Flt.fma{n} (a b c : F{n}) : F{n} := {un} (Clever.SoftFloat.fma {f} a.bits.toNat b.bits.toNat c.bits.toNat)",
     s!"def Flt.neg{n} (a : F{n}) : F{n} := {un} (Clever.SoftFloat.neg {f} a.bits.toNat)",
     s!"def Flt.abs{n} (a : F{n}) : F{n} := {un} (Clever.SoftFloat.abs {f} a.bits.toNat)",
     s!"def Flt.eq{n} (a b : F{n}) : Bool := Clever.SoftFloat.eq {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.ne{n} (a b : F{n}) : Bool := Clever.SoftFloat.ne {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.lt{n} (a b : F{n}) : Bool := Clever.SoftFloat.lt {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.le{n} (a b : F{n}) : Bool := Clever.SoftFloat.le {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.gt{n} (a b : F{n}) : Bool := Clever.SoftFloat.gt {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.ge{n} (a b : F{n}) : Bool := Clever.SoftFloat.ge {f} a.bits.toNat b.bits.toNat",
     s!"def Flt.ofInt{n} (i : Int) : F{n} := {un} (Clever.SoftFloat.ofInt {f} (decide (i < 0)) i.natAbs)",
     s!"def Flt.toInt{n} (sg : Bool) (bits : Nat) (a : F{n}) : Nat := Clever.SoftFloat.toInt {f} sg bits a.bits.toNat",
     s!"def Flt.toIntOk{n} (sg : Bool) (bits : Nat) (a : F{n}) : Bool := Clever.SoftFloat.toIntOk {f} sg bits a.bits.toNat",
     s!"def Flt.toBits{n} (a : F{n}) : {u} := {u}.ofNat (Clever.SoftFloat.canon {f} a.bits.toNat)",
     s!"def Flt.fromBits{n} (a : {u}) : F{n} := ⟨a⟩"]
  one .w32 ++ one .w64 ++
  ["def Flt.cvt32to64 (a : F32) : F64 := ⟨UInt64.ofNat (Clever.SoftFloat.cvt Clever.SoftFloat.f32 Clever.SoftFloat.f64 a.bits.toNat)⟩",
   "def Flt.cvt64to32 (a : F64) : F32 := ⟨UInt32.ofNat (Clever.SoftFloat.cvt Clever.SoftFloat.f64 Clever.SoftFloat.f32 a.bits.toNat)⟩"]

def expand? (_p : FloatPrim) (_dsts : List LocalId) (_args : List Operand) (_fresh : LocalId) :
    Option Expansion := none

end FloatPrim
end Clever
