/-
Copyright (c) 2026. All rights reserved.

Bit-exact numerical primitives for the resolved m2025a twiddle_stage_2 circuit.
`Word w` has w low bits and one sign bit.  The fixed primitive implements the
source's signed, same-width, Saturate/Truncate Negate.  The floating primitive
is a sign-bit inversion; its correspondence to Xilinx Reinterpret/Negate is
explicitly external to this Lean model.  The caller supplies the normalized component width.
-/
import Std

namespace Casper.TwiddleStage2

/-- Magnitude of the signed minimum for a word with `w+1` bits. -/
def half (w : Nat) : Nat := 2 ^ w

theorem half_pos (w : Nat) : 0 < half w := by
  induction w with
  | zero => decide
  | succ w ih =>
    change 0 < 2 ^ (w + 1)
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

theorem word_modulus (w : Nat) : 2 * half w = 2 ^ (w + 1) := by
  simp [half, Nat.pow_succ, Nat.mul_comm]

/-- A total representation of every bit pattern of a positive-width word. -/
structure Word (w : Nat) where
  negative : Bool
  low : Fin (half w)
  deriving DecidableEq, Repr

/-- Canonical unsigned code, with the sign bit most significant. -/
def pack {w : Nat} (x : Word w) : Nat :=
  if x.negative then half w + x.low.val else x.low.val

theorem pack_lt {w : Nat} (x : Word w) : pack x < 2 * half w := by
  have hlo := x.low.isLt
  have hp := half_pos w
  unfold pack
  split <;> omega

/-- A bounded unsigned code corresponding to the full word. -/
def code {w : Nat} (x : Word w) : Fin (2 * half w) := ⟨pack x, pack_lt x⟩

/-- Decode the sign bit and all lower bits, without a quotient or oracle. -/
def unpack {w : Nat} (x : Fin (2 * half w)) : Word w :=
  if h : x.val < half w then
    ⟨false, ⟨x.val, h⟩⟩
  else
    ⟨true, ⟨x.val - half w, by have hx := x.isLt; omega⟩⟩

theorem pack_unpack {w : Nat} (x : Fin (2 * half w)) :
    pack (unpack x) = x.val := by
  by_cases h : x.val < half w
  · simp [unpack, h, pack]
  · simp [unpack, h, pack] <;> omega

theorem code_unpack {w : Nat} (x : Fin (2 * half w)) : code (unpack x) = x := by
  apply Fin.ext
  exact pack_unpack x

theorem unpack_code {w : Nat} (x : Word w) : unpack (code x) = x := by
  cases x with
  | mk negative low =>
    cases negative with
    | false =>
      have h := low.isLt
      simp [code, pack, unpack, h]
    | true =>
      have h : ¬ half w + low.val < half w := by omega
      simp [code, pack, unpack, h]

theorem code_injective {w : Nat} {x y : Word w} (h : code x = code y) : x = y := by
  have := congrArg (fun q : Fin (2 * half w) => unpack q) h
  simpa only [unpack_code] using this

theorem pack_injective {w : Nat} {x y : Word w} (h : pack x = pack y) : x = y := by
  exact code_injective (Fin.ext h)

/-- Signed two's-complement count; physical value at binary point b is count*2^(-b). -/
def signedValue {w : Nat} (x : Word w) : Int :=
  if x.negative then (x.low.val : Int) - (half w : Int) else (x.low.val : Int)

theorem signedValue_range {w : Nat} (x : Word w) :
    -(half w : Int) ≤ signedValue x ∧ signedValue x < (half w : Int) := by
  have hlo := x.low.isLt
  have hp := half_pos w
  unfold signedValue
  split <;> omega

theorem signedValue_injective {w : Nat} {x y : Word w}
    (h : signedValue x = signedValue y) : x = y := by
  cases x with
  | mk sx lx =>
    cases y with
    | mk sy ly =>
      have hx := lx.isLt
      have hy := ly.isLt
      cases sx <;> cases sy
      · have hl : lx = ly := by
          apply Fin.ext
          simp [signedValue] at h
          omega
        cases hl
        rfl
      · simp [signedValue] at h
        omega
      · simp [signedValue] at h
        omega
      · have hl : lx = ly := by
          apply Fin.ext
          simp [signedValue] at h
          omega
        cases hl
        rfl

/-- Encode any signed integer within the exact word range. -/
def ofSigned {w : Nat} (z : Int)
    (hlo : -(half w : Int) ≤ z) (hhi : z < (half w : Int)) : Word w :=
  if h : z < 0 then
    ⟨true, ⟨(z + (half w : Int)).toNat, by omega⟩⟩
  else
    ⟨false, ⟨z.toNat, by omega⟩⟩

theorem signedValue_ofSigned {w : Nat} (z : Int)
    (hlo : -(half w : Int) ≤ z) (hhi : z < (half w : Int)) :
    signedValue (ofSigned z hlo hhi) = z := by
  unfold ofSigned
  split <;> simp [signedValue] <;> omega

/-- Source primitive: same-width signed negation, saturating only at the minimum. -/
def satNeg {w : Nat} (x : Word w) : Word w :=
  if x.negative then
    if h : x.low.val = 0 then
      ⟨false, ⟨half w - 1, by have hp := half_pos w; omega⟩⟩
    else
      ⟨false, ⟨half w - x.low.val, by have hlo := x.low.isLt; omega⟩⟩
  else
    if h : x.low.val = 0 then x
    else
      ⟨true, ⟨half w - x.low.val, by have hlo := x.low.isLt; omega⟩⟩

/-- Independent scalar arithmetic contract for the fixed primitive. -/
def saturatingNegation (w : Nat) (z : Int) : Int :=
  if z = -(half w : Int) then (half w : Int) - 1 else -z

theorem saturatingNegation_range {w : Nat} (z : Int)
    (hz : -(half w : Int) ≤ z ∧ z < (half w : Int)) :
    -(half w : Int) ≤ saturatingNegation w z ∧
      saturatingNegation w z < (half w : Int) := by
  have hp := half_pos w
  unfold saturatingNegation
  split <;> omega

/-- Independent word-level fixed specification: decode, do integer arithmetic,
then encode the proved in-range result. It does not call `satNeg`. -/
def fixedSpecWord {w : Nat} (x : Word w) : Word w :=
  let h := saturatingNegation_range (signedValue x) (signedValue_range x)
  ofSigned (saturatingNegation w (signedValue x)) h.1 h.2

theorem satNeg_correct {w : Nat} (x : Word w) :
    signedValue (satNeg x) = saturatingNegation w (signedValue x) := by
  cases x with
  | mk negative low =>
    have hlo := low.isLt
    have hp := half_pos w
    cases negative <;> by_cases hz : low.val = 0
    all_goals simp [satNeg, signedValue, saturatingNegation, hz]
    all_goals try split
    all_goals omega

theorem satNeg_word_contract {w : Nat} (x : Word w) : satNeg x = fixedSpecWord x := by
  apply signedValue_injective
  rw [satNeg_correct]
  unfold fixedSpecWord
  rw [signedValue_ofSigned]

theorem satNeg_exact {w : Nat} (x : Word w)
    (h : signedValue x ≠ -(half w : Int)) :
    signedValue (satNeg x) = -signedValue x := by
  rw [satNeg_correct]
  simp [saturatingNegation, h]

theorem satNeg_minimum {w : Nat} (x : Word w)
    (h : signedValue x = -(half w : Int)) :
    signedValue (satNeg x) = (half w : Int) - 1 := by
  rw [satNeg_correct]
  simp [saturatingNegation, h]

/-- Exact error in signed counts: zero normally and minus one at saturation. -/
theorem satNeg_error {w : Nat} (x : Word w) :
    signedValue (satNeg x) + signedValue x =
      if signedValue x = -(half w : Int) then -1 else 0 := by
  rw [satNeg_correct]
  unfold saturatingNegation
  split <;> omega

/-- A binary point is lane-specific metadata; negation leaves it unchanged. -/
structure FixedSample (w : Nat) where
  bits : Word w
  binaryPoint : Int
  deriving DecidableEq, Repr

def fixedNegate {w : Nat} (x : FixedSample w) : FixedSample w :=
  ⟨satNeg x.bits, x.binaryPoint⟩

theorem fixedNegate_contract {w : Nat} (x : FixedSample w) :
    (fixedNegate x).binaryPoint = x.binaryPoint ∧
    signedValue (fixedNegate x).bits = saturatingNegation w (signedValue x.bits) := by
  exact ⟨rfl, satNeg_correct x.bits⟩

/-- Resolved floating Negate changes exactly the sign bit. -/
def floatNeg {w : Nat} (x : Word w) : Word w := ⟨!x.negative, x.low⟩

theorem floatNeg_payload {w : Nat} (x : Word w) : (floatNeg x).low = x.low := rfl

theorem floatNeg_sign {w : Nat} (x : Word w) :
    (floatNeg x).negative = !x.negative := rfl

theorem floatNeg_involutive {w : Nat} (x : Word w) : floatNeg (floatNeg x) = x := by
  cases x with
  | mk negative low => cases negative <;> rfl

theorem floatNeg_code {w : Nat} (x : Word w) :
    pack (floatNeg x) = if x.negative then x.low.val else half w + x.low.val := by
  cases x with
  | mk negative low => cases negative <;> rfl

/-- Independent floating sign reversal on the full unsigned word code. -/
def floatSpecCode {w : Nat} (x : Word w) : Nat :=
  if half w ≤ pack x then pack x - half w else pack x + half w

theorem floatSpecCode_lt {w : Nat} (x : Word w) :
    floatSpecCode x < 2 * half w := by
  have hx := pack_lt x
  have hp := half_pos w
  unfold floatSpecCode
  split <;> omega

/-- Decode the independently computed unsigned specification code. -/
def floatSpecWord {w : Nat} (x : Word w) : Word w :=
  unpack ⟨floatSpecCode x, floatSpecCode_lt x⟩

theorem sign_flip_code_refinement {w : Nat} (x : Word w) :
    pack (floatNeg x) = floatSpecCode x := by
  rw [floatNeg_code]
  cases x with
  | mk negative low =>
    have hlo := low.isLt
    cases negative with
    | false =>
      have h : ¬ half w ≤ low.val := by omega
      simp [floatSpecCode, pack, h, Nat.add_comm]
    | true =>
      have h : half w ≤ half w + low.val := by omega
      simp [floatSpecCode, pack, h]

/-- Exact binary floating classification. A finite entry denotes
`(-1)^negative * significand * 2^exponent`, including signed zero. -/
inductive FloatValue where
  | finite (negative : Bool) (significand : Nat) (exponent : Int)
  | infinity (negative : Bool)
  | nan (negative : Bool) (payload : Nat)
  deriving DecidableEq, Repr

/-- Numerical sign reversal is defined independently on decoded floating values. -/
def FloatValue.negate : FloatValue → FloatValue
  | .finite s m e => .finite (!s) m e
  | .infinity s => .infinity (!s)
  | .nan s p => .nan (!s) p

/-- Decode a sign/exponent/fraction layout. `fractionBits` counts stored bits;
CASPER's conventional `frac_width=24` corresponds to `fractionBits=23`.
For a legal format require `fractionBits < w`; the function remains total outside
that format domain and does not assert vendor legality. -/
def decodeFloat {w : Nat} (fractionBits : Nat) (x : Word w) : FloatValue :=
  let fractionBase := 2 ^ fractionBits
  let fraction := x.low.val % fractionBase
  let exponentField := x.low.val / fractionBase
  let exponentBits := w - fractionBits
  let exponentMax := 2 ^ exponentBits - 1
  let bias := 2 ^ (exponentBits - 1) - 1
  if exponentField = exponentMax then
    if fraction = 0 then .infinity x.negative else .nan x.negative fraction
  else if exponentField = 0 then
    .finite x.negative fraction (1 - (bias : Int) - (fractionBits : Int))
  else
    .finite x.negative (fractionBase + fraction)
      ((exponentField : Int) - (bias : Int) - (fractionBits : Int))

/-- Normal finite words carry the implicit leading bit. The exponent
accounts for both the field bias and the stored fraction bits. -/
theorem decode_normal {w : Nat} (f : Nat) (x : Word w)
    (nonzero : x.low.val / 2^f ≠ 0) (finite : x.low.val / 2^f ≠ 2^(w-f) - 1) :
    decodeFloat f x = .finite x.negative (2^f + x.low.val % 2^f)
      (((x.low.val / 2^f : Nat) : Int) - (2^(w-f-1) - 1 : Int) - (f : Int)) := by
  simp only [decodeFloat, ite_eq_right finite, ite_eq_right nonzero]

theorem single_one :
    decodeFloat 23 (⟨false, ⟨1065353216, by decide⟩⟩ : Word 31) =
      .finite false 8388608 (-23) := by decide

theorem floatNeg_decoded {w : Nat} (fractionBits : Nat) (x : Word w) :
    decodeFloat fractionBits (floatNeg x) = (decodeFloat fractionBits x).negate := by
  unfold decodeFloat floatNeg
  dsimp only
  split
  · split <;> simp_all [FloatValue.negate]
  · split <;> simp_all [FloatValue.negate]

/-- All words include the one-bit signed boundary; no positive-size mode is vacuous. -/
def zeroWord (w : Nat) : Word w := ⟨false, ⟨0, half_pos w⟩⟩

def minimumWord (w : Nat) : Word w := ⟨true, ⟨0, half_pos w⟩⟩

theorem zeroWord_value (w : Nat) : signedValue (zeroWord w) = 0 := by
  simp [signedValue, zeroWord]

theorem minimumWord_value (w : Nat) : signedValue (minimumWord w) = -(half w : Int) := by
  simp [signedValue, minimumWord]

theorem minimum_saturates (w : Nat) :
    signedValue (satNeg (minimumWord w)) = (half w : Int) - 1 := by
  exact satNeg_minimum (minimumWord w) (minimumWord_value w)

theorem one_bit_minimum_saturates : satNeg (minimumWord 0) = zeroWord 0 := by decide

theorem floating_zero_sign_distinct (w : Nat) : floatNeg (zeroWord w) ≠ zeroWord w := by
  intro h
  have hs := congrArg Word.negative h
  simp [floatNeg, zeroWord] at hs

/-- Explicit single-precision zero witnesses use 32 bits; this is a witness,
not an implicit replacement of the parent's independently supplied width. -/
theorem single_positive_zero :
    decodeFloat 23 (zeroWord 31) = .finite false 0 (-149) := by decide

theorem single_negative_zero :
    decodeFloat 23 (floatNeg (zeroWord 31)) = .finite true 0 (-149) := by decide

def singleInfinity (negative : Bool) : Word 31 :=
  ⟨negative, ⟨2139095040, by decide⟩⟩

def singleNaN (negative : Bool) : Word 31 :=
  ⟨negative, ⟨2139095041, by decide⟩⟩

theorem single_infinity (negative : Bool) :
    decodeFloat 23 (singleInfinity negative) = .infinity negative := by
  cases negative <;> decide

theorem single_nan_payload (negative : Bool) :
    decodeFloat 23 (singleNaN negative) = .nan negative 1 := by
  cases negative <;> decide

/-- MSB-first field-level bus layout: false is real, true is imaginary. -/
def interleave {n w : Nat} (x : Fin n → Word w × Word w) : Fin n × Bool → Word w :=
  fun p => if p.2 then (x p.1).2 else (x p.1).1

def deinterleave {n w : Nat} (x : Fin n × Bool → Word w) : Fin n → Word w × Word w :=
  fun i => (x (i, false), x (i, true))

theorem deinterleave_interleave {n w : Nat} (x : Fin n → Word w × Word w) :
    deinterleave (interleave x) = x := by
  funext i
  simp [deinterleave, interleave]

theorem interleave_deinterleave {n w : Nat} (x : Fin n × Bool → Word w) :
    interleave (deinterleave x) = x := by
  funext p
  cases p with
  | mk i side => cases side <;> rfl

end Casper.TwiddleStage2
