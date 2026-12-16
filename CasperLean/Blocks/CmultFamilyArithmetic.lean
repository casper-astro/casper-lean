/-
Copyright (c) 2026.

Exact arithmetic primitives for the resolved `casper_library_multipliers/cmult`
model.  These definitions are executable in Lean's kernel.  In particular they
do not call a native floating-point implementation.

The pinned MATLAB initializer specifies full-precision fixed Mult/AddSub and
the three mask quantizers/overflow modes.  It does not specify the vendor's
floating-point NaN, subnormal, or signed-zero rules.  The general bit codecs
retain subnormal encodings.  Actual arithmetic uses explicit operand/result
flush-to-signed-zero wrappers, including a check before rounding, following
the documented AMD Floating-Point Operator PG060 v7.2 denormal rule.  Normal
arithmetic uses round-to-nearest/ties-to-even, signed zero, infinities and a
canonical quiet NaN.  Exact pinned-version vendor equivalence remains an
external correspondence obligation, not an axiom or conclusion of this file.
-/
import Std

namespace Casper.CmultFamily

inductive Quant where
  | truncate
  | roundAway
  | roundEven
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | saturate
  | flagError
  deriving DecidableEq, Repr

inductive ArithmeticError where
  | invalidWidth
  | overflow (value : Int) (width : Nat)
  deriving DecidableEq, Repr

/-- Core `Except` has no generic equality instance in the pinned toolchain.
Keep the needed instance scoped to this family's concrete arithmetic result. -/
instance arithmeticResultDecidableEq : DecidableEq (Except ArithmeticError Nat)
  | .ok a, .ok b =>
      if h : a = b then .isTrue (by cases h; rfl)
      else .isFalse (fun equality => h (Except.ok.inj equality))
  | .error a, .error b =>
      if h : a = b then .isTrue (by cases h; rfl)
      else .isFalse (fun equality => h (Except.error.inj equality))
  | .ok _, .error _ => .isFalse (by intro equality; cases equality)
  | .error _, .ok _ => .isFalse (by intro equality; cases equality)

structure FixedFormat where
  width : Nat
  binPt : Int
  deriving DecidableEq, Repr

/-- Euclidean modulo gives the low `width` two's-complement bits. -/
def wordBits (width : Nat) (value : Int) : Nat :=
  (value % (2 : Int) ^ width).toNat

/-- Decode only the represented low bits; noncanonical input words are normalized. -/
def signedDecode (width raw : Nat) : Int :=
  let bits := raw % 2 ^ width
  if 0 < width ∧ 2 ^ (width - 1) ≤ bits then
    (bits : Int) - (2 : Int) ^ width
  else bits

/-- The CASPER `ri_to_c` convention: real is high, imaginary is low. -/
def packComplex (width re im : Nat) : Nat :=
  (re % 2 ^ width) * 2 ^ width + im % 2 ^ width

def unpackComplex (width raw : Nat) : Nat × Nat :=
  (raw / 2 ^ width % 2 ^ width, raw % 2 ^ width)

def signedLower (width : Nat) : Int := -(2 : Int) ^ (width - 1)
def signedUpper (width : Nat) : Int := (2 : Int) ^ (width - 1) - 1

theorem wordBits_bounded (width : Nat) (value : Int) :
    wordBits width value < 2 ^ width := by
  have hp : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hnonnegative := Int.emod_nonneg value (Int.ne_of_gt hp)
  have hupper := Int.emod_lt_of_pos value hp
  exact (Int.toNat_lt hnonnegative).2 hupper

/-- Packing and slicing recover each component independently of canonicality. -/
theorem unpack_pack_roundtrip (width re im : Nat) :
    unpackComplex width (packComplex width re im) =
      (re % 2 ^ width, im % 2 ^ width) := by
  have hp := Nat.two_pow_pos width
  have him := Nat.mod_lt im hp
  have high : ((re % 2 ^ width) * 2 ^ width + im % 2 ^ width) / 2 ^ width =
      re % 2 ^ width := by
    rw [Nat.mul_comm (re % 2 ^ width) (2 ^ width), Nat.mul_add_div hp,
      Nat.div_eq_of_lt him, Nat.add_zero]
  simp only [unpackComplex, packComplex, high, Nat.mul_add_mod', Nat.mod_mod]

theorem unpack_pack_canonical (width re im : Nat)
    (hre : re < 2 ^ width) (him : im < 2 ^ width) :
    unpackComplex width (packComplex width re im) = (re, im) := by
  rw [unpack_pack_roundtrip, Nat.mod_eq_of_lt hre, Nat.mod_eq_of_lt him]

theorem packComplex_bounded (width re im : Nat) :
    packComplex width re im < 2 ^ (width + width) := by
  have hre := Nat.mod_lt re (Nat.two_pow_pos width)
  have him := Nat.mod_lt im (Nat.two_pow_pos width)
  have hm := Nat.mul_le_mul_right (2 ^ width)
    (show re % 2 ^ width + 1 ≤ 2 ^ width by omega)
  have hlt : (re % 2 ^ width) * 2 ^ width + im % 2 ^ width <
      (re % 2 ^ width + 1) * 2 ^ width := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  simpa only [packComplex, Nat.pow_add] using Nat.lt_of_lt_of_le hlt hm

/-- Source `bus_replicate` concatenates two copies of the complete complex bus. -/
def replicateTwo (busWidth raw : Nat) : Nat := packComplex busWidth raw raw

/-- Four equal MSB-first slices, expressed as two nested exact half splits. -/
def expandFour (componentWidth raw : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let halves := unpackComplex (componentWidth + componentWidth) raw
  (unpackComplex componentWidth halves.1, unpackComplex componentWidth halves.2)

/-- Discharges the replication/slicing child composition used before all four
source multipliers: both real/imaginary copies contain identical input bits. -/
theorem replicate_expand_contract (width re im : Nat) :
    expandFour width (replicateTwo (width + width) (packComplex width re im)) =
      ((re % 2 ^ width, im % 2 ^ width),
       (re % 2 ^ width, im % 2 ^ width)) := by
  unfold expandFour replicateTwo
  rw [unpack_pack_canonical _ _ _ (packComplex_bounded _ _ _) (packComplex_bounded _ _ _)]
  simp only [unpack_pack_roundtrip]

theorem signed_range_nonempty (width : Nat) : signedLower width ≤ signedUpper width := by
  have hp : (0 : Int) < 2 ^ (width - 1) := Int.pow_pos (by decide)
  unfold signedLower signedUpper
  omega

/-- Every raw input word has a represented signed value in the declared range. -/
theorem signedDecode_range (width raw : Nat) (hw : 0 < width) :
    signedLower width ≤ signedDecode width raw ∧
      signedDecode width raw ≤ signedUpper width := by
  have hbits := Nat.mod_lt raw (Nat.two_pow_pos width)
  have hwidth : width = width - 1 + 1 := by omega
  have hpower : 2 ^ width = 2 ^ (width - 1) * 2 := by
    calc
      2 ^ width = 2 ^ (width - 1 + 1) := congrArg (fun n => 2 ^ n) hwidth
      _ = 2 ^ (width - 1) * 2 := Nat.pow_succ _ _
  change -((2 ^ (width - 1) : Nat) : Int) ≤
      (if 0 < width ∧ 2 ^ (width - 1) ≤ raw % 2 ^ width then
        ((raw % 2 ^ width : Nat) : Int) - ((2 ^ width : Nat) : Int)
       else ((raw % 2 ^ width : Nat) : Int)) ∧
    (if 0 < width ∧ 2 ^ (width - 1) ≤ raw % 2 ^ width then
        ((raw % 2 ^ width : Nat) : Int) - ((2 ^ width : Nat) : Int)
       else ((raw % 2 ^ width : Nat) : Int)) ≤ ((2 ^ (width - 1) : Nat) : Int) - 1
  split <;> omega

/-- The operational quantizer computes a floor quotient and a one-bit increment. -/
def quantize (mode : Quant) (value : Int) (drop : Nat) : Int :=
  let scale := (2 : Int) ^ drop
  let whole := value / scale
  let twiceRemainder := 2 * (value % scale)
  let increment := match mode with
    | .truncate => false
    | .roundAway =>
        decide (scale < twiceRemainder ∨
          (scale = twiceRemainder ∧ 0 ≤ value))
    | .roundEven =>
        decide (scale < twiceRemainder ∨
          (scale = twiceRemainder ∧ whole % 2 ≠ 0))
  whole + if increment then 1 else 0

/-- Independent mathematical case specification of the same three mask modes.
`roundAway` corresponds to the source's "unbiased: ± Inf": nearest with
halfway cases directed away from zero; it is not unconditional ceiling. -/
def quantizeSpec (mode : Quant) (value : Int) (drop : Nat) : Int :=
  let divisor := (2 : Int) ^ drop
  let lower := value / divisor
  let residue := value % divisor
  match mode with
  | .truncate => lower
  | .roundAway =>
      if 2 * residue < divisor then lower
      else if divisor < 2 * residue then lower + 1
      else if value < 0 then lower else lower + 1
  | .roundEven =>
      if 2 * residue < divisor then lower
      else if divisor < 2 * residue then lower + 1
      else if lower % 2 = 0 then lower else lower + 1

theorem quantize_eq_spec (mode : Quant) (value : Int) (drop : Nat) :
    quantize mode value drop = quantizeSpec mode value drop := by
  simp only [quantize, quantizeSpec]
  generalize hwhole : value / (2 : Int) ^ drop = whole
  generalize hresidue : value % (2 : Int) ^ drop = residue
  generalize hscale : (2 : Int) ^ drop = scale
  cases mode with
  | truncate => simp
  | roundAway =>
      by_cases below : 2 * residue < scale
      · have above : ¬ scale < 2 * residue := by omega
        have tie : ¬ scale = 2 * residue := by omega
        simp [below, above, tie]
      · by_cases above : scale < 2 * residue
        · simp [below, above]
        · have tie : scale = 2 * residue := by omega
          by_cases negative : value < 0
          · simp [tie, negative,
              show ¬ 0 ≤ value by omega]
          · simp [tie, negative,
              show 0 ≤ value by omega]
  | roundEven =>
      by_cases below : 2 * residue < scale
      · have above : ¬ scale < 2 * residue := by omega
        have tie : ¬ scale = 2 * residue := by omega
        simp [below, above, tie]
      · by_cases above : scale < 2 * residue
        · simp [below, above]
        · have tie : scale = 2 * residue := by omega
          by_cases even : whole % 2 = 0
          · simp [tie, even]
          · simp [tie, even]

/-- Change binary point without imposing a sign restriction on either point. -/
def requantize (mode : Quant) (value inPoint outPoint : Int) : Int :=
  if inPoint ≤ outPoint then
    value * (2 : Int) ^ (outPoint - inPoint).toNat
  else quantize mode value (inPoint - outPoint).toNat

def requantizeSpec (mode : Quant) (value inPoint outPoint : Int) : Int :=
  if outPoint < inPoint then
    quantizeSpec mode value (inPoint - outPoint).toNat
  else value * (2 : Int) ^ (outPoint - inPoint).toNat

theorem requantize_eq_spec (mode : Quant) (value inPoint outPoint : Int) :
    requantize mode value inPoint outPoint =
      requantizeSpec mode value inPoint outPoint := by
  unfold requantize requantizeSpec
  by_cases h : inPoint ≤ outPoint
  · simp [h, show ¬ outPoint < inPoint by omega]
  · simp [h, show outPoint < inPoint by omega, quantize_eq_spec]

/-- Executable output conversion.  "Flag as error" is an observable error and
is never treated as a hidden no-overflow hypothesis. -/
def convertFixed (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  if width = 0 then .error .invalidWidth
  else
    let y := requantize quant value inPoint outPoint
    match overflow with
    | .wrap => .ok (wordBits width y)
    | .saturate =>
        if y < signedLower width then .ok (wordBits width (signedLower width))
        else if signedUpper width < y then .ok (wordBits width (signedUpper width))
        else .ok (wordBits width y)
    | .flagError =>
        if y < signedLower width ∨ signedUpper width < y then
          .error (.overflow y width)
        else .ok (wordBits width y)

/-- Public arithmetic contract uses the independent quantization specification. -/
def convertFixedSpec (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  let y := requantizeSpec quant value inPoint outPoint
  if width = 0 then .error .invalidWidth
  else match overflow with
    | .wrap => .ok ((y % (2 : Int) ^ width).toNat)
    | .saturate =>
        let clipped := if y < -(2 : Int) ^ (width - 1) then
          -(2 : Int) ^ (width - 1)
          else if (2 : Int) ^ (width - 1) - 1 < y then
            (2 : Int) ^ (width - 1) - 1 else y
        .ok ((clipped % (2 : Int) ^ width).toNat)
    | .flagError =>
        if y < -(2 : Int) ^ (width - 1) ∨ (2 : Int) ^ (width - 1) - 1 < y then
          .error (.overflow y width)
        else .ok ((y % (2 : Int) ^ width).toNat)

theorem convertFixed_eq_spec (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) :
    convertFixed quant overflow width inPoint outPoint value =
      convertFixedSpec quant overflow width inPoint outPoint value := by
  by_cases hw : width = 0
  · simp [convertFixed, convertFixedSpec, hw]
  · cases overflow with
    | wrap =>
        simp [convertFixed, convertFixedSpec, hw, requantize_eq_spec, wordBits]
    | flagError =>
        simp [convertFixed, convertFixedSpec, hw, requantize_eq_spec,
          wordBits, signedLower, signedUpper]
    | saturate =>
        by_cases hlo : requantizeSpec quant value inPoint outPoint <
            -(2 : Int) ^ (width - 1)
        · simp [convertFixed, convertFixedSpec, hw, requantize_eq_spec,
            wordBits, signedLower, hlo]
        · by_cases hhi : (2 : Int) ^ (width - 1) - 1 <
              requantizeSpec quant value inPoint outPoint
          · simp [convertFixed, convertFixedSpec, hw, requantize_eq_spec,
              wordBits, signedLower, signedUpper, hlo, hhi]
          · simp [convertFixed, convertFixedSpec, hw, requantize_eq_spec,
              wordBits, signedLower, signedUpper, hlo, hhi]

theorem convertFixed_invalid_width (q : Quant) (o : Overflow) (a b z : Int) :
    convertFixed q o 0 a b z = .error .invalidWidth := by
  simp [convertFixed]

theorem convertFixed_wrap (q : Quant) (w : Nat) (hw : w ≠ 0) (a b z : Int) :
    convertFixed q .wrap w a b z = .ok (wordBits w (requantize q z a b)) := by
  simp [convertFixed, hw]

theorem convertFixed_flagged (q : Quant) (w : Nat) (hw : w ≠ 0) (a b z : Int)
    (h : requantize q z a b < signedLower w ∨
      signedUpper w < requantize q z a b) :
    convertFixed q .flagError w a b z =
      .error (.overflow (requantize q z a b) w) := by
  simp [convertFixed, hw, h]

theorem convertFixed_unflagged (q : Quant) (w : Nat) (hw : w ≠ 0) (a b z : Int)
    (hlo : signedLower w ≤ requantize q z a b)
    (hhi : requantize q z a b ≤ signedUpper w) :
    convertFixed q .flagError w a b z = .ok (wordBits w (requantize q z a b)) := by
  simp [convertFixed, hw, show ¬ (requantize q z a b < signedLower w ∨
    signedUpper w < requantize q z a b) by omega]

theorem convertFixed_saturate_low (q : Quant) (w : Nat) (hw : w ≠ 0)
    (a b z : Int) (h : requantize q z a b < signedLower w) :
    convertFixed q .saturate w a b z = .ok (wordBits w (signedLower w)) := by
  simp [convertFixed, hw, h]

theorem convertFixed_saturate_high (q : Quant) (w : Nat) (hw : w ≠ 0)
    (a b z : Int) (h : signedUpper w < requantize q z a b) :
    convertFixed q .saturate w a b z = .ok (wordBits w (signedUpper w)) := by
  have range := signed_range_nonempty w
  have hlo : ¬ requantize q z a b < signedLower w := by omega
  simp [convertFixed, hw, h, hlo]

theorem convertFixed_saturate_inside (q : Quant) (w : Nat) (hw : w ≠ 0)
    (a b z : Int) (hlo : signedLower w ≤ requantize q z a b)
    (hhi : requantize q z a b ≤ signedUpper w) :
    convertFixed q .saturate w a b z = .ok (wordBits w (requantize q z a b)) := by
  simp [convertFixed, hw, show ¬ requantize q z a b < signedLower w by omega,
    show ¬ signedUpper w < requantize q z a b by omega]

/-- A successful conversion always exposes a canonical word of the output width. -/
theorem convertFixed_output_bounded (q : Quant) (o : Overflow) (w : Nat)
    (a b z : Int) (bits : Nat)
    (result : convertFixed q o w a b z = .ok bits) : bits < 2 ^ w := by
  by_cases hw : w = 0
  · simp [convertFixed, hw] at result
  · cases o with
    | wrap =>
        simp [convertFixed, hw] at result
        rw [← result]
        exact wordBits_bounded _ _
    | saturate =>
        by_cases hlo : requantize q z a b < signedLower w
        · simp [convertFixed, hw, hlo] at result
          rw [← result]
          exact wordBits_bounded _ _
        · by_cases hhi : signedUpper w < requantize q z a b
          · simp [convertFixed, hw, hlo, hhi] at result
            rw [← result]
            exact wordBits_bounded _ _
          · simp [convertFixed, hw, hlo, hhi] at result
            rw [← result]
            exact wordBits_bounded _ _
    | flagError =>
        by_cases hbad : requantize q z a b < signedLower w ∨
            signedUpper w < requantize q z a b
        · simp [convertFixed, hw, hbad] at result
        · simp [convertFixed, hw, hbad] at result
          rw [← result]
          exact wordBits_bounded _ _

/-- Source product ordering rr, ii, ir, ri. -/
structure Products (α : Type) where
  rr : α
  ii : α
  ir : α
  ri : α
  deriving DecidableEq, Repr

def fourProducts (ar ai br bi : Int) : Products Int :=
  ⟨ar * br, ai * bi, ai * br, ar * bi⟩

def combineProducts (conjugated : Bool) (p : Products Int) : Int × Int :=
  (if conjugated then p.rr + p.ii else p.rr - p.ii,
   if conjugated then p.ir - p.ri else p.ir + p.ri)

/-- Both the initializer header and the product wiring conjugate b. -/
def complexIntSpec (conjugated : Bool) (ar ai br bi : Int) : Int × Int :=
  if conjugated then (ar * br + ai * bi, ai * br - ar * bi)
  else (ar * br - ai * bi, ai * br + ar * bi)

theorem four_products_complex_contract (conjugated : Bool) (ar ai br bi : Int) :
    combineProducts conjugated (fourProducts ar ai br bi) =
      complexIntSpec conjugated ar ai br bi := by
  cases conjugated <;> rfl

def fixedMul (widthA widthB a b : Nat) : Int :=
  signedDecode widthA a * signedDecode widthB b

theorem signed_interval_abs (width : Nat) (x : Int)
    (hx : signedLower width ≤ x ∧ x ≤ signedUpper width) :
    (x.natAbs : Int) ≤ (2 : Int) ^ (width - 1) := by
  unfold signedLower signedUpper at hx
  by_cases hn : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hn]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)]
    omega

/-- Full signed multiplication needs exactly the sum of the input widths;
the proof includes the most-negative-times-most-negative endpoint. -/
theorem signed_mul_headroom (wa wb : Nat) (hwa : 0 < wa) (hwb : 0 < wb)
    (x y : Int) (hx : signedLower wa ≤ x ∧ x ≤ signedUpper wa)
    (hy : signedLower wb ≤ y ∧ y ≤ signedUpper wb) :
    signedLower (wa + wb) ≤ x * y ∧ x * y ≤ signedUpper (wa + wb) := by
  have ha := signed_interval_abs wa x hx
  have hb := signed_interval_abs wb y hy
  have hpA : (0 : Int) < 2 ^ (wa - 1) := Int.pow_pos (by decide)
  have hpB : (0 : Int) < 2 ^ (wb - 1) := Int.pow_pos (by decide)
  have hm := Int.mul_le_mul ha hb (Int.natCast_nonneg y.natAbs) (Int.le_of_lt hpA)
  have habs : ((x * y).natAbs : Int) ≤
      (2 : Int) ^ (wa - 1) * (2 : Int) ^ (wb - 1) := by
    simpa only [Int.natAbs_mul, Int.natCast_mul] using hm
  have hhi : x * y ≤ ((x * y).natAbs : Int) := Int.le_natAbs
  have hlo : -(x * y) ≤ ((x * y).natAbs : Int) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(x * y)))
  have hpositive := Int.mul_pos hpA hpB
  have hindex : wa + wb - 1 = (wa - 1) + (wb - 1) + 1 := by omega
  have hpower : (2 : Int) ^ (wa + wb - 1) =
      ((2 : Int) ^ (wa - 1) * (2 : Int) ^ (wb - 1)) * 2 := by
    rw [hindex, Int.pow_succ, Int.pow_add]
  unfold signedLower signedUpper
  rw [hpower]
  omega

theorem fixedMul_headroom (wa wb a b : Nat) (hwa : 0 < wa) (hwb : 0 < wb) :
    signedLower (wa + wb) ≤ fixedMul wa wb a b ∧
      fixedMul wa wb a b ≤ signedUpper (wa + wb) :=
  signed_mul_headroom wa wb hwa hwb _ _
    (signedDecode_range wa a hwa) (signedDecode_range wb b hwb)

/-- Either full-precision add/sub branch fits in one extra signed bit. -/
theorem signed_addsub_headroom (width : Nat) (hw : 0 < width)
    (x y : Int) (hx : signedLower width ≤ x ∧ x ≤ signedUpper width)
    (hy : signedLower width ≤ y ∧ y ≤ signedUpper width) (subtract : Bool) :
    signedLower (width + 1) ≤ (if subtract then x - y else x + y) ∧
      (if subtract then x - y else x + y) ≤ signedUpper (width + 1) := by
  have hindex : width = width - 1 + 1 := by omega
  have hpower : (2 : Int) ^ width = (2 : Int) ^ (width - 1) * 2 := by
    calc
      (2 : Int) ^ width = (2 : Int) ^ (width - 1 + 1) :=
        congrArg (fun n => (2 : Int) ^ n) hindex
      _ = (2 : Int) ^ (width - 1) * 2 := Int.pow_succ _ _
  simp only [signedLower, signedUpper] at hx hy ⊢
  simp only [Nat.add_sub_cancel, hpower]
  cases subtract <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

def fixedComplex (conjugated : Bool) (widthA widthB a b : Nat) : Int × Int :=
  let aa := unpackComplex widthA a
  let bb := unpackComplex widthB b
  combineProducts conjugated (fourProducts
    (signedDecode widthA aa.1) (signedDecode widthA aa.2)
    (signedDecode widthB bb.1) (signedDecode widthB bb.2))

theorem fixedComplex_eq_spec (conjugated : Bool) (widthA widthB a b : Nat) :
    fixedComplex conjugated widthA widthB a b = complexIntSpec conjugated
      (signedDecode widthA (unpackComplex widthA a).1)
      (signedDecode widthA (unpackComplex widthA a).2)
      (signedDecode widthB (unpackComplex widthB b).1)
      (signedDecode widthB (unpackComplex widthB b).2) :=
  four_products_complex_contract _ _ _ _ _

/-! ## Explicit floating primitive convention -/

structure FloatFormat where
  expWidth : Nat
  significandWidth : Nat
  deriving DecidableEq, Repr

def FloatFormat.width (f : FloatFormat) : Nat := f.expWidth + f.significandWidth
def FloatFormat.fractionBits (f : FloatFormat) : Nat := f.significandWidth - 1
def FloatFormat.bias (f : FloatFormat) : Nat := 2 ^ (f.expWidth - 1) - 1
def FloatFormat.ModelValid (f : FloatFormat) : Prop :=
  2 ≤ f.expWidth ∧ 2 ≤ f.significandWidth

def singleFormat : FloatFormat := ⟨8, 24⟩

/-- `finite s n e` denotes (-1)^s n*2^e, retaining the sign when n=0.
Redundant finite representations are allowed and normalized by encodeFloat. -/
inductive FPValue where
  | finite (negative : Bool) (magnitude : Nat) (exponent : Int)
  | infinity (negative : Bool)
  | nan
  deriving DecidableEq, Repr

/-- Raw sign/exponent/fraction concatenation. -/
def floatFields (f : FloatFormat) (negative : Bool) (exponent fraction : Nat) : Nat :=
  (if negative then 2 ^ (f.width - 1) else 0) +
  (exponent % 2 ^ f.expWidth) * 2 ^ f.fractionBits +
  fraction % 2 ^ f.fractionBits

def decodeFloat (f : FloatFormat) (raw : Nat) : FPValue :=
  let fraction := raw % 2 ^ f.fractionBits
  let exponent := raw / 2 ^ f.fractionBits % 2 ^ f.expWidth
  let negative := decide (raw / 2 ^ (f.width - 1) % 2 = 1)
  if exponent = 2 ^ f.expWidth - 1 then
    if fraction = 0 then .infinity negative else .nan
  else if exponent = 0 then
    .finite negative fraction (1 - (f.bias : Int) - (f.fractionBits : Int))
  else .finite negative (2 ^ f.fractionBits + fraction)
    ((exponent : Int) - (f.bias : Int) - (f.fractionBits : Int))

/-- Exact nonnegative integer rounding to nearest, ties to even. -/
def roundMagnitude (magnitude drop : Nat) : Nat :=
  let d := 2 ^ drop
  let q := magnitude / d
  let r := magnitude % d
  if d < 2 * r ∨ (d = 2 * r ∧ q % 2 = 1) then q + 1 else q

/-- Scale a dyadic significand by a signed power of two and round once. -/
def scaleMagnitude (magnitude : Nat) (shift : Int) : Nat :=
  if 0 ≤ shift then magnitude * 2 ^ shift.toNat
  else roundMagnitude magnitude (-shift).toNat

/-- Integer-only encoding with normal/subnormal rounding and overflow to infinity.
No precondition is needed for totality.  Physical format correspondence is
claimed only separately from this precisely defined model. -/
def encodeFloat (f : FloatFormat) : FPValue → Nat
  | .nan => floatFields f false (2 ^ f.expWidth - 1) (2 ^ (f.fractionBits - 1))
  | .infinity negative => floatFields f negative (2 ^ f.expWidth - 1) 0
  | .finite negative magnitude exponent =>
      if magnitude = 0 then floatFields f negative 0 0
      else
        let minNormal : Int := 1 - (f.bias : Int)
        let leadingExponent := exponent + (Nat.log2 magnitude : Int)
        let unitExponent := max minNormal leadingExponent - (f.fractionBits : Int)
        let rounded := scaleMagnitude magnitude (exponent - unitExponent)
        let carry := decide (2 ^ (f.fractionBits + 1) ≤ rounded)
        let mantissa := if carry then rounded / 2 else rounded
        let unitExponent := unitExponent + if carry then 1 else 0
        if mantissa < 2 ^ f.fractionBits then
          floatFields f negative 0 mantissa
        else if (f.bias : Int) < unitExponent + (f.fractionBits : Int) then
          floatFields f negative (2 ^ f.expWidth - 1) 0
        else
          floatFields f negative
            (unitExponent + (f.fractionBits : Int) + (f.bias : Int)).toNat
            (mantissa - 2 ^ f.fractionBits)

/-- Arithmetic operands with an all-zero exponent field are treated as signed
zero.  The general bit codec above still represents nonzero subnormal numbers.
The sign is taken from the raw word, exactly as for `decodeFloat`. -/
def flushSubnormal (f : FloatFormat) (raw : Nat) : Nat :=
  if raw / 2 ^ f.fractionBits % 2 ^ f.expWidth = 0 then
    floatFields f (decide (raw / 2 ^ (f.width - 1) % 2 = 1)) 0 0
  else raw

def decodePrimitiveFloat (f : FloatFormat) (raw : Nat) : FPValue :=
  decodeFloat f (flushSubnormal f raw)

/-- Arithmetic result encoding follows PG060 v7.2's explicit rule that a value
becoming denormal before rounding is set to signed zero.  This matters when
the general codec alone would round a just-subnormal exact result up to the
minimum normal number.  The final raw-field check also makes result flushing
explicit.  The cmult interface does not expose a floating exception flag. -/
def encodePrimitiveFloat (f : FloatFormat) : FPValue → Nat
  | .finite negative magnitude exponent =>
      if magnitude = 0 then floatFields f negative 0 0
      else if exponent + (Nat.log2 magnitude : Int) < 1 - (f.bias : Int) then
        floatFields f negative 0 0
      else flushSubnormal f (encodeFloat f (.finite negative magnitude exponent))
  | value => encodeFloat f value

theorem flushSubnormal_zero (f : FloatFormat) : flushSubnormal f 0 = 0 := by
  simp [flushSubnormal, floatFields]

/-- Input-side field classification, with no arithmetic-result premise. -/
theorem flushSubnormal_zero_exponent (f : FloatFormat) (raw : Nat)
    (h : raw / 2 ^ f.fractionBits % 2 ^ f.expWidth = 0) :
    flushSubnormal f raw =
      floatFields f (decide (raw / 2 ^ (f.width - 1) % 2 = 1)) 0 0 := by
  simp [flushSubnormal, h]

theorem flushSubnormal_nonzero_exponent (f : FloatFormat) (raw : Nat)
    (h : raw / 2 ^ f.fractionBits % 2 ^ f.expWidth ≠ 0) :
    flushSubnormal f raw = raw := by
  simp [flushSubnormal, h]

theorem decodePrimitiveFloat_nonzero_exponent (f : FloatFormat) (raw : Nat)
    (h : raw / 2 ^ f.fractionBits % 2 ^ f.expWidth ≠ 0) :
    decodePrimitiveFloat f raw = decodeFloat f raw := by
  rw [decodePrimitiveFloat, flushSubnormal_nonzero_exponent f raw h]

theorem encodePrimitiveFloat_zero (f : FloatFormat) (negative : Bool) (exponent : Int) :
    encodePrimitiveFloat f (.finite negative 0 exponent) = floatFields f negative 0 0 := by
  simp [encodePrimitiveFloat]

/-- A nonzero exact finite result strictly below the minimum normal exponent
is replaced by zero with its computed sign, before any format rounding. -/
theorem encodePrimitiveFloat_underflow (f : FloatFormat) (negative : Bool)
    (magnitude : Nat) (exponent : Int) (hm : 0 < magnitude)
    (he : exponent + (Nat.log2 magnitude : Int) < 1 - (f.bias : Int)) :
    encodePrimitiveFloat f (.finite negative magnitude exponent) =
      floatFields f negative 0 0 := by
  have hn : magnitude ≠ 0 := by omega
  simp [encodePrimitiveFloat, hn, he]

theorem encodePrimitiveFloat_normal (f : FloatFormat) (negative : Bool)
    (magnitude : Nat) (exponent : Int) (hm : 0 < magnitude)
    (he : 1 - (f.bias : Int) ≤ exponent + (Nat.log2 magnitude : Int)) :
    encodePrimitiveFloat f (.finite negative magnitude exponent) =
      flushSubnormal f (encodeFloat f (.finite negative magnitude exponent)) := by
  have hn : magnitude ≠ 0 := by omega
  have hge : ¬exponent + (Nat.log2 magnitude : Int) < 1 - (f.bias : Int) := by omega
  simp [encodePrimitiveFloat, hn, hge]

def negateFP : FPValue → FPValue
  | .finite sign magnitude exponent => .finite (!sign) magnitude exponent
  | .infinity sign => .infinity (!sign)
  | .nan => .nan

def signedMagnitude (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

/-- Exact multiplication of decoded values, before the single format rounding. -/
def mulFP : FPValue → FPValue → FPValue
  | .nan, _ | _, .nan => .nan
  | .infinity a, .infinity b => .infinity (a != b)
  | .infinity a, .finite b n _ | .finite b n _, .infinity a =>
      if n = 0 then .nan else .infinity (a != b)
  | .finite a n e, .finite b m d => .finite (a != b) (n * m) (e + d)

/-- Addition aligns integer significands at the lesser binary exponent. -/
def addFP : FPValue → FPValue → FPValue
  | .nan, _ | _, .nan => .nan
  | .infinity a, .infinity b => if a = b then .infinity a else .nan
  | .infinity a, .finite _ _ _ | .finite _ _ _, .infinity a => .infinity a
  | .finite a n e, .finite b m d =>
      if n = 0 ∧ m = 0 then .finite (a && b) 0 0
      else
        let common := min e d
        let z := signedMagnitude a n * (2 : Int) ^ (e - common).toNat +
          signedMagnitude b m * (2 : Int) ^ (d - common).toNat
        .finite (decide (z < 0)) z.natAbs common

def mulFloat (f : FloatFormat) (a b : Nat) : Nat :=
  encodePrimitiveFloat f (mulFP (decodePrimitiveFloat f a) (decodePrimitiveFloat f b))

def addFloat (f : FloatFormat) (a b : Nat) : Nat :=
  encodePrimitiveFloat f (addFP (decodePrimitiveFloat f a) (decodePrimitiveFloat f b))

def subFloat (f : FloatFormat) (a b : Nat) : Nat :=
  encodePrimitiveFloat f
    (addFP (decodePrimitiveFloat f a) (negateFP (decodePrimitiveFloat f b)))

/-- Floating arithmetic applies the explicit operand/result flushing and one
normal-result rounding at each arithmetic node; fixed Convert is bypassed. -/
def floatingComplex (f : FloatFormat) (conjugated : Bool) (a b : Nat) : Nat × Nat :=
  let aa := unpackComplex f.width a
  let bb := unpackComplex f.width b
  let rr := mulFloat f aa.1 bb.1
  let ii := mulFloat f aa.2 bb.2
  let ir := mulFloat f aa.2 bb.1
  let ri := mulFloat f aa.1 bb.2
  if conjugated then (addFloat f rr ii, subFloat f ir ri)
  else (subFloat f rr ii, addFloat f ir ri)

theorem mulFP_finite (a b : Bool) (n m : Nat) (e d : Int) :
    mulFP (.finite a n e) (.finite b m d) = .finite (a != b) (n * m) (e + d) := rfl

/-- For any finite operands after input flushing, multiplication computes their
exact dyadic product, then applies result underflow handling and format rounding. -/
theorem mulFloat_finite_contract (f : FloatFormat) (x y : Nat)
    (a b : Bool) (n m : Nat) (e d : Int)
    (hx : decodePrimitiveFloat f x = .finite a n e)
    (hy : decodePrimitiveFloat f y = .finite b m d) :
    mulFloat f x y = encodePrimitiveFloat f (.finite (a != b) (n * m) (e + d)) := by
  rw [mulFloat, hx, hy, mulFP_finite]

/-- Finite addition after operand flushing aligns both signed integers to the
minimum exponent before adding.  The premise distinguishes the signed-zero
case; it does not assume an arithmetic result or successful execution. -/
theorem addFloat_finite_contract (f : FloatFormat) (x y : Nat)
    (a b : Bool) (n m : Nat) (e d : Int)
    (hx : decodePrimitiveFloat f x = .finite a n e)
    (hy : decodePrimitiveFloat f y = .finite b m d)
    (nonzero : n ≠ 0 ∨ m ≠ 0) :
    let common := min e d
    let exactSum := (if a then -(n : Int) else n) * (2 : Int) ^ (e - common).toNat +
      (if b then -(m : Int) else m) * (2 : Int) ^ (d - common).toNat
    addFloat f x y = encodePrimitiveFloat f
      (.finite (decide (exactSum < 0)) exactSum.natAbs common) := by
  have hn : ¬ (n = 0 ∧ m = 0) := by omega
  simp only [addFloat, hx, hy, addFP, hn, ↓reduceIte, signedMagnitude]
  rfl

theorem addFloat_signed_zeros (f : FloatFormat) (x y : Nat)
    (a b : Bool) (e d : Int)
    (hx : decodePrimitiveFloat f x = .finite a 0 e)
    (hy : decodePrimitiveFloat f y = .finite b 0 d) :
    addFloat f x y = floatFields f (a && b) 0 0 := by
  simp [addFloat, hx, hy, addFP, encodePrimitiveFloat]

theorem negateFP_involution (v : FPValue) : negateFP (negateFP v) = v := by
  cases v <;> simp [negateFP]

theorem mulFloat_exact (f : FloatFormat) (a b : Nat) :
    mulFloat f a b =
      encodePrimitiveFloat f (mulFP (decodePrimitiveFloat f a) (decodePrimitiveFloat f b)) := rfl

theorem addFloat_exact (f : FloatFormat) (a b : Nat) :
    addFloat f a b =
      encodePrimitiveFloat f (addFP (decodePrimitiveFloat f a) (decodePrimitiveFloat f b)) := rfl

theorem subFloat_exact (f : FloatFormat) (a b : Nat) :
    subFloat f a b =
      encodePrimitiveFloat f
        (addFP (decodePrimitiveFloat f a) (negateFP (decodePrimitiveFloat f b))) := rfl

theorem mulFP_nan_left (v : FPValue) : mulFP .nan v = .nan := rfl
theorem mulFP_nan_right (v : FPValue) : mulFP v .nan = .nan := by cases v <;> rfl
theorem addFP_nan_left (v : FPValue) : addFP .nan v = .nan := rfl
theorem addFP_nan_right (v : FPValue) : addFP v .nan = .nan := by cases v <;> rfl

theorem mulFP_zero_infinity (a b : Bool) (e : Int) :
    mulFP (.finite a 0 e) (.infinity b) = .nan := by simp [mulFP]

theorem addFP_opposite_infinities (a : Bool) :
    addFP (.infinity a) (.infinity (!a)) = .nan := by cases a <;> rfl

/-! ## Distinguishing kernel-checked numerical witnesses -/

theorem signed_decode_witness : signedDecode 8 255 = -1 := by decide
theorem packing_witness : packComplex 4 3 12 = 60 ∧ unpackComplex 4 60 = (3, 12) := by decide
theorem conjugation_witness :
    (∀ ar ai br bi : Int, combineProducts true (fourProducts ar ai br bi) =
      (ar * br + ai * bi, ai * br - ar * bi)) ∧
    complexIntSpec true 2 3 5 7 = (31, 1) ∧
    complexIntSpec false 2 3 5 7 = (-11, 29) := by exact ⟨fun _ _ _ _ => rfl, by decide⟩
theorem quantization_witness :
    quantize .truncate (-3) 1 = -2 ∧
    quantize .roundAway (-5) 1 = -3 ∧
    quantize .roundEven (-5) 1 = -2 ∧
    quantize .roundAway 5 1 = 3 ∧
    quantize .roundEven 5 1 = 2 := by decide
theorem fixed_overflow_witness :
    convertFixed .truncate .wrap 4 0 0 10 = .ok 10 ∧
    signedDecode 4 10 = -6 ∧
    convertFixed .truncate .saturate 4 0 0 10 = .ok 7 ∧
    convertFixed .truncate .flagError 4 0 0 10 = .error (.overflow 10 4) := by decide
theorem negative_binary_point_witness :
    convertFixed .truncate .wrap 8 (-2) 1 3 = .ok 24 := by decide
theorem single_multiplication_witness :
    mulFloat singleFormat 0x3f800000 0x40000000 = 0x40000000 := by decide
theorem single_cancellation_witness :
    addFloat singleFormat 0x3f800000 0xbf800000 = 0 := by decide
theorem single_negative_zero_witness :
    mulFloat singleFormat 0x80000000 0x3f800000 = 0x80000000 := by decide
theorem single_infinity_witness :
    addFloat singleFormat 0x7f800000 0xff800000 = 0x7fc00000 := by decide
theorem custom_subnormal_witness :
    decodeFloat ⟨3, 4⟩ 1 = .finite false 1 (-5) ∧
    mulFloat ⟨3, 4⟩ 1 32 = 0 ∧
    mulFloat ⟨3, 4⟩ 65 32 = 64 := by decide

theorem single_subnormal_input_flush_witness :
    mulFloat singleFormat 0x00000001 0x3f800000 = 0 ∧
    mulFloat singleFormat 0x80000001 0x3f800000 = 0x80000000 ∧
    addFloat singleFormat 0x00000001 0x00000001 = 0 ∧
    subFloat singleFormat 0x80000001 0x00000001 = 0x80000000 := by decide

theorem custom_normal_underflow_flush_witness :
    mulFloat ⟨3, 4⟩ 8 16 = 0 ∧
    mulFloat ⟨3, 4⟩ 72 16 = 64 ∧
    subFloat ⟨3, 4⟩ 9 8 = 0 ∧
    subFloat ⟨3, 4⟩ 8 9 = 64 := by decide

theorem single_normal_underflow_flush_witness :
    mulFloat singleFormat 0x00800000 0x3f000000 = 0 ∧
    mulFloat singleFormat 0x80800000 0x3f000000 = 0x80000000 := by decide

/-- The general codec would round 120*2^-9 to the minimum normal value, but
the actual primitive flushes that pre-round subnormal product to signed zero. -/
theorem custom_preround_underflow_witness :
    encodeFloat ⟨3, 4⟩ (.finite false 120 (-9)) = 8 ∧
    mulFloat ⟨3, 4⟩ 12 18 = 0 ∧
    mulFloat ⟨3, 4⟩ 76 18 = 64 := by decide

theorem single_preround_underflow_witness :
    mulFloat singleFormat 0x00800000 0x3f7fffff = 0 ∧
    mulFloat singleFormat 0x80800000 0x3f7fffff = 0x80000000 := by decide

end Casper.CmultFamily
