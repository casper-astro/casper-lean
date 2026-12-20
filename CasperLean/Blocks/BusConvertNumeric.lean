import CasperLean.Blocks.ComplexConvertArithmetic

/-!
# Numeric and bit-routing primitives for `casper_library_bus/bus_convert`

Only signed-to-signed lanes use the sign-extension detector of `convert_of`.
For a nonnegative input and a signed destination, the sign position is the
first out-of-range bit. The unsigned detector therefore checks nOut - 1
magnitude bits, including zero magnitude bits for a one-bit destination.
Both paths include any rounding carry before testing the destination range.
-/

namespace Casper.BusConvertFamily

abbrev Quant := Casper.ComplexConvert.Quant

inductive OverflowMode where
  | wrap | saturate | error
  deriving DecidableEq, Repr

inductive InputArithmetic where
  | unsigned | signed | boolean
  deriving DecidableEq, Repr

instance decidableSignedRange (width : Nat) (value : Int) :
    Decidable (Casper.ComplexConvert.InSignedRange width value) := by
  unfold Casper.ComplexConvert.InSignedRange
  infer_instance

/-- Unsigned representable integer interval `[0, 2^n - 1]`. -/
def InUnsignedRange (n : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x < (Casper.ComplexConvert.pow2 n : Int)

instance decidableUnsignedRange (width : Nat) (value : Int) :
    Decidable (InUnsignedRange width value) := by
  unfold InUnsignedRange
  infer_instance

/-- Primitive reinterpretation of a normalized input slice.  The configuration
layer admits Boolean only at width one and binary point zero. -/
def inputInteger (arith : InputArithmetic) (width bits : Nat) : Int :=
  match arith with
  | .unsigned => bits
  | .signed => Casper.ComplexConvert.signedDecode width bits
  | .boolean => ((bits % 2 : Nat) : Int)

/-- Signed output conversion (`type_out = 1`), shared with downstream fixed-point blocks. -/
def conversion (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) : Option Nat :=
  match o with
  | .wrap => some (Casper.ComplexConvert.convertBits q .wrap nOut bpIn bpOut x)
  | .saturate => some (Casper.ComplexConvert.convertBits q .saturate nOut bpIn bpOut x)
  | .error =>
      let scaled := Casper.ComplexConvert.requantize q x bpIn bpOut
      if Casper.ComplexConvert.InSignedRange nOut scaled then
        some (Casper.ComplexConvert.encode nOut scaled)
      else none

/-- Independent signed scalar contract.  The public relations use exact scaling,
floor/half-LSB bounds and tie rules, signed representability, congruence, and
clamping.  No branch invokes `conversion` or its executable quantizer. -/
def ConversionContract (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (result : Option Nat) : Prop :=
  match o, result with
  | .wrap, some bits =>
      Casper.ComplexConvert.ScalarContract q .wrap nOut bpIn bpOut x bits
  | .saturate, some bits =>
      Casper.ComplexConvert.ScalarContract q .saturate nOut bpIn bpOut x bits
  | .error, some bits =>
      ∃ scaled : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        Casper.ComplexConvert.InSignedRange nOut scaled ∧
        bits = Casper.ComplexConvert.encode nOut scaled ∧
        bits < Casper.ComplexConvert.pow2 nOut
  | .error, none =>
      ∃ scaled : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        ¬ Casper.ComplexConvert.InSignedRange nOut scaled
  | _, none => False

/-- Unsigned output fitting (`xbsIndex_r4/Convert` with `arith_type = 'Unsigned'`). -/
def unsignedFit (o : OverflowMode) (n : Nat) (x : Int) : Int :=
  match o with
  | .wrap => (Casper.ComplexConvert.encode n x : Int)
  | .saturate =>
      let top : Int := Casper.ComplexConvert.pow2 n
      if x < 0 then 0
      else if top ≤ x then top - 1
      else x
  | .error =>
      if 0 ≤ x ∧ x < (Casper.ComplexConvert.pow2 n : Int) then x else 0

/-- Unsigned output conversion (`type_out = 0`, `CASPER-083` fix). -/
def unsignedConversion (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) : Option Nat :=
  let scaled := Casper.ComplexConvert.requantize q x bpIn bpOut
  match o with
  | .wrap => some (Casper.ComplexConvert.encode nOut scaled)
  | .saturate => some (unsignedFit .saturate nOut scaled).toNat
  | .error =>
      if InUnsignedRange nOut scaled then some scaled.toNat else none

/-- Independent unsigned overflow contract. -/
def UnsignedOverflowContract (o : OverflowMode) (n : Nat) (x y : Int) : Prop :=
  InUnsignedRange n y ∧
    match o with
    | .wrap => y % (Casper.ComplexConvert.pow2 n : Int) = x % (Casper.ComplexConvert.pow2 n : Int)
    | .saturate =>
        (x < 0 → y = 0) ∧
        ((Casper.ComplexConvert.pow2 n : Int) ≤ x → y = (Casper.ComplexConvert.pow2 n : Int) - 1) ∧
        (InUnsignedRange n x → y = x)
    | .error =>
        (InUnsignedRange n x → y = x) ∧ (¬ InUnsignedRange n x → y = 0)

/-- Independent unsigned scalar contract. -/
def UnsignedConversionContract (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (result : Option Nat) : Prop :=
  match o, result with
  | .wrap, some bits =>
      ∃ scaled fitted : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        UnsignedOverflowContract .wrap nOut scaled fitted ∧
        bits = fitted.toNat ∧ bits < Casper.ComplexConvert.pow2 nOut
  | .saturate, some bits =>
      ∃ scaled fitted : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        UnsignedOverflowContract .saturate nOut scaled fitted ∧
        bits = fitted.toNat ∧ bits < Casper.ComplexConvert.pow2 nOut
  | .error, some bits =>
      ∃ scaled : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        InUnsignedRange nOut scaled ∧
        bits = scaled.toNat ∧ bits < Casper.ComplexConvert.pow2 nOut
  | .error, none =>
      ∃ scaled : Int,
        Casper.ComplexConvert.ScaleContract q x bpIn bpOut scaled ∧
        ¬ InUnsignedRange nOut scaled
  | _, none => False

/-- Live per-lane conversion honoring `type_out` (`true` = signed, `false` = unsigned). -/
def laneConversion (outputSigned : Bool) (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) : Option Nat :=
  if outputSigned then conversion q o nOut bpIn bpOut x
  else unsignedConversion q o nOut bpIn bpOut x

/-- Independent per-lane scalar contract honoring `type_out`. -/
def LaneConversionContract (outputSigned : Bool) (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (result : Option Nat) : Prop :=
  if outputSigned then ConversionContract q o nOut bpIn bpOut x result
  else UnsignedConversionContract q o nOut bpIn bpOut x result

theorem conversion_contract (q : Quant) (o : OverflowMode) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut x : Int) :
    ConversionContract q o nOut bpIn bpOut x
      (conversion q o nOut bpIn bpOut x) := by
  cases o with
  | wrap => exact Casper.ComplexConvert.convertBits_contract q .wrap nOut hn bpIn bpOut x
  | saturate => exact Casper.ComplexConvert.convertBits_contract q .saturate nOut hn bpIn bpOut x
  | error =>
      unfold conversion
      dsimp
      split
      next h =>
        exact ⟨_, Casper.ComplexConvert.requantize_contract q x bpIn bpOut,
          h, rfl, Casper.ComplexConvert.encode_lt nOut _⟩
      next h =>
        exact ⟨_, Casper.ComplexConvert.requantize_contract q x bpIn bpOut, h⟩

theorem conversion_some_bound (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (bits : Nat)
    (h : conversion q o nOut bpIn bpOut x = some bits) :
    bits < Casper.ComplexConvert.pow2 nOut := by
  cases o with
  | wrap =>
      have he : Casper.ComplexConvert.convertBits q .wrap nOut bpIn bpOut x = bits :=
        Option.some.inj h
      rw [← he]
      exact Casper.ComplexConvert.convertBits_lt q .wrap nOut bpIn bpOut x
  | saturate =>
      have he : Casper.ComplexConvert.convertBits q .saturate nOut bpIn bpOut x = bits :=
        Option.some.inj h
      rw [← he]
      exact Casper.ComplexConvert.convertBits_lt q .saturate nOut bpIn bpOut x
  | error =>
      unfold conversion at h
      dsimp at h
      split at h
      next hp =>
        have he := Option.some.inj h
        rw [← he]
        exact Casper.ComplexConvert.encode_lt nOut _
      next hp => simp at h

theorem conversion_error_iff (q : Quant) (nOut : Nat) (bpIn bpOut x : Int) :
    conversion q .error nOut bpIn bpOut x = none ↔
      ¬ Casper.ComplexConvert.InSignedRange nOut
        (Casper.ComplexConvert.requantize q x bpIn bpOut) := by
  simp [conversion]

theorem conversion_zero (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut : Int) : conversion q o nOut bpIn bpOut 0 = some 0 := by
  have hp := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
  have hz : Casper.ComplexConvert.InSignedRange nOut 0 := by
    unfold Casper.ComplexConvert.InSignedRange
    omega
  cases o <;> simp [conversion, hz]

theorem unsignedConversion_contract (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) :
    UnsignedConversionContract q o nOut bpIn bpOut x
      (unsignedConversion q o nOut bpIn bpOut x) := by
  have hpi : (0 : Int) < (Casper.ComplexConvert.pow2 nOut : Int) :=
    Casper.ComplexConvert.pow2_int_pos nOut
  cases o with
  | wrap =>
      unfold unsignedConversion UnsignedConversionContract
      dsimp
      have hlt : Casper.ComplexConvert.encode nOut
          (Casper.ComplexConvert.requantize q x bpIn bpOut) <
          Casper.ComplexConvert.pow2 nOut :=
        Casper.ComplexConvert.encode_lt nOut _
      refine ⟨Casper.ComplexConvert.requantize q x bpIn bpOut,
        (Casper.ComplexConvert.encode nOut (Casper.ComplexConvert.requantize q x bpIn bpOut) : Int),
        Casper.ComplexConvert.requantize_contract q x bpIn bpOut,
        ⟨⟨by omega, by omega⟩, ?_⟩, by simp, hlt⟩
      have henc : (Casper.ComplexConvert.encode nOut
          (Casper.ComplexConvert.requantize q x bpIn bpOut) : Int) =
          (Casper.ComplexConvert.requantize q x bpIn bpOut) %
            (Casper.ComplexConvert.pow2 nOut : Int) := by
        unfold Casper.ComplexConvert.encode
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [henc, Int.emod_emod]
  | saturate =>
      unfold unsignedConversion UnsignedConversionContract
      dsimp
      have hrange : InUnsignedRange nOut
          (unsignedFit .saturate nOut (Casper.ComplexConvert.requantize q x bpIn bpOut)) := by
        unfold InUnsignedRange unsignedFit
        dsimp
        split
        · omega
        · split <;> omega
      refine ⟨Casper.ComplexConvert.requantize q x bpIn bpOut,
        unsignedFit .saturate nOut (Casper.ComplexConvert.requantize q x bpIn bpOut),
        Casper.ComplexConvert.requantize_contract q x bpIn bpOut,
        ⟨hrange, ?_, ?_, ?_⟩, rfl, ?_⟩
      · intro hlt
        simp [unsignedFit, hlt]
      · intro hge
        have hnot : ¬ Casper.ComplexConvert.requantize q x bpIn bpOut < 0 := by omega
        simp [unsignedFit, hnot, hge]
      · intro hr
        unfold InUnsignedRange at hr
        have h1 : ¬ Casper.ComplexConvert.requantize q x bpIn bpOut < 0 := by omega
        have h2 : ¬ (Casper.ComplexConvert.pow2 nOut : Int) ≤
            Casper.ComplexConvert.requantize q x bpIn bpOut := by omega
        simp [unsignedFit, h1, h2]
      · unfold InUnsignedRange at hrange
        omega
  | error =>
      unfold unsignedConversion
      dsimp
      by_cases hr : InUnsignedRange nOut (Casper.ComplexConvert.requantize q x bpIn bpOut)
      · simp only [hr, ite_true]
        unfold UnsignedConversionContract
        dsimp
        have hlt : (Casper.ComplexConvert.requantize q x bpIn bpOut).toNat <
            Casper.ComplexConvert.pow2 nOut := by
          unfold InUnsignedRange at hr
          omega
        exact ⟨Casper.ComplexConvert.requantize q x bpIn bpOut,
          Casper.ComplexConvert.requantize_contract q x bpIn bpOut, hr, rfl, hlt⟩
      · simp only [hr, ite_false]
        unfold UnsignedConversionContract
        dsimp
        exact ⟨Casper.ComplexConvert.requantize q x bpIn bpOut,
          Casper.ComplexConvert.requantize_contract q x bpIn bpOut, hr⟩

theorem unsignedConversion_some_bound (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (bits : Nat)
    (h : unsignedConversion q o nOut bpIn bpOut x = some bits) :
    bits < Casper.ComplexConvert.pow2 nOut := by
  have hc := unsignedConversion_contract q o nOut bpIn bpOut x
  rw [h] at hc
  cases o with
  | wrap =>
      rcases hc with ⟨_, _, _, _, _, hlt⟩
      exact hlt
  | saturate =>
      rcases hc with ⟨_, _, _, _, _, hlt⟩
      exact hlt
  | error =>
      rcases hc with ⟨_, _, _, _, hlt⟩
      exact hlt

theorem unsignedConversion_error_iff (q : Quant) (nOut : Nat) (bpIn bpOut x : Int) :
    unsignedConversion q .error nOut bpIn bpOut x = none ↔
      ¬ InUnsignedRange nOut (Casper.ComplexConvert.requantize q x bpIn bpOut) := by
  simp [unsignedConversion]

theorem unsignedConversion_zero (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut : Int) : unsignedConversion q o nOut bpIn bpOut 0 = some 0 := by
  have hp := Casper.ComplexConvert.pow2_pos nOut
  have hpi := Casper.ComplexConvert.pow2_int_pos nOut
  have hz : InUnsignedRange nOut 0 := ⟨by omega, hpi⟩
  cases o with
  | wrap => simp [unsignedConversion]
  | saturate =>
      unfold unsignedConversion unsignedFit
      simp [show Casper.ComplexConvert.pow2 nOut ≠ 0 by omega]
  | error => simp [unsignedConversion, hz]

theorem laneConversion_contract (outputSigned : Bool) (q : Quant) (o : OverflowMode) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut x : Int) :
    LaneConversionContract outputSigned q o nOut bpIn bpOut x
      (laneConversion outputSigned q o nOut bpIn bpOut x) := by
  cases outputSigned with
  | true => exact conversion_contract q o nOut hn bpIn bpOut x
  | false => exact unsignedConversion_contract q o nOut bpIn bpOut x

theorem laneConversion_some_bound (outputSigned : Bool) (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut x : Int) (bits : Nat)
    (h : laneConversion outputSigned q o nOut bpIn bpOut x = some bits) :
    bits < Casper.ComplexConvert.pow2 nOut := by
  cases outputSigned with
  | true => exact conversion_some_bound q o nOut bpIn bpOut x bits h
  | false => exact unsignedConversion_some_bound q o nOut bpIn bpOut x bits h

theorem laneConversion_error_iff (outputSigned : Bool) (q : Quant) (nOut : Nat)
    (bpIn bpOut x : Int) :
    laneConversion outputSigned q .error nOut bpIn bpOut x = none ↔
      if outputSigned then
        ¬ Casper.ComplexConvert.InSignedRange nOut
          (Casper.ComplexConvert.requantize q x bpIn bpOut)
      else
        ¬ InUnsignedRange nOut
          (Casper.ComplexConvert.requantize q x bpIn bpOut) := by
  cases outputSigned with
  | true => simpa [laneConversion] using conversion_error_iff q nOut bpIn bpOut x
  | false => simpa [laneConversion] using unsignedConversion_error_iff q nOut bpIn bpOut x

theorem laneConversion_zero (outputSigned : Bool) (q : Quant) (o : OverflowMode) (nOut : Nat)
    (bpIn bpOut : Int) : laneConversion outputSigned q o nOut bpIn bpOut 0 = some 0 := by
  cases outputSigned with
  | true => exact conversion_zero q o nOut bpIn bpOut
  | false => exact unsignedConversion_zero q o nOut bpIn bpOut

theorem inputInteger_zero (arith : InputArithmetic) (width : Nat) :
    inputInteger arith width 0 = 0 := by
  cases arith <;> simp [inputInteger]

theorem inputInteger_unsigned (width bits : Nat) :
    inputInteger .unsigned width bits = (bits : Int) := rfl

theorem inputInteger_signed_range (width bits : Nat) (hw : 0 < width)
    (hb : bits < Casper.ComplexConvert.pow2 width) :
    Casper.ComplexConvert.InSignedRange width (inputInteger .signed width bits) :=
  Casper.ComplexConvert.signedDecode_range width hw bits hb

theorem inputInteger_boolean (bits : Nat) (hb : bits < 2) :
    inputInteger .boolean 1 bits = (bits : Int) := by
  simp [inputInteger, Nat.mod_eq_of_lt hb]

/-!
### Post-rounding signed overflow detector (`convert_of_init.m` at `6989d899`)
-/

def signedShift (bpIn bpOut : Int) : Int := bpOut - bpIn

def signedRoundedWidth (nIn : Nat) (bpIn bpOut : Int) : Nat :=
  (max 2 ((nIn : Int) + signedShift bpIn bpOut + 1)).toNat

def signedWbLost (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int) : Int :=
  let shift := signedShift bpIn bpOut
  if shift < 0 && q != .truncate then
    (signedRoundedWidth nIn bpIn bpOut : Int) - (nOut : Int)
  else
    (nIn : Int) - (nOut : Int) + shift

def signedUsesRounding (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int) : Bool :=
  decide (signedShift bpIn bpOut < 0) && (q != .truncate) &&
    decide (0 < signedWbLost q nIn nOut bpIn bpOut)

/-- Output word of the `rounded` signed Convert block in `convert_of_init.m:134-138`. -/
def signedRoundedWord (q : Quant) (nIn : Nat) (bpIn bpOut : Int) (bits : Nat) : Nat :=
  let rw := signedRoundedWidth nIn bpIn bpOut
  Casper.ComplexConvert.convertBits q .wrap rw bpIn bpOut
    (Casper.ComplexConvert.signedDecode nIn bits)

/-- `high_bits` (MSB-anchored slice of `highWidth` bits) + `signed_high` (signed Reinterpret). -/
def signedHighField (width highWidth word : Nat) : Int :=
  Casper.ComplexConvert.signedDecode highWidth
    ((word / Casper.ComplexConvert.pow2 (width - highWidth)) % Casper.ComplexConvert.pow2 highWidth)

/-- `too_high || too_low` (`signed_high > 0 ∨ signed_high < -1`). -/
def signedHighOverflow (width highWidth word : Nat) : Bool :=
  let hi := signedHighField width highWidth word
  decide (0 < hi ∨ hi < -1)

/-- Complete `convert_of_init.m` overflow-detector circuit at `6989d899`. -/
def signedOverflowFlag (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat) : Bool :=
  let shift := signedShift bpIn bpOut
  let wbLost := signedWbLost q nIn nOut bpIn bpOut
  if wbLost ≤ 0 then false
  else if signedUsesRounding q nIn nOut bpIn bpOut then
    let rw := signedRoundedWidth nIn bpIn bpOut
    signedHighOverflow rw (wbLost.toNat + 1) (signedRoundedWord q nIn bpIn bpOut bits)
  else if (nOut : Int) ≤ shift then
    decide (Casper.ComplexConvert.signedDecode nIn bits ≠ 0)
  else
    signedHighOverflow nIn (wbLost.toNat + 1) bits

/-- Independent post-rounding signed overflow specification. -/
def SignedOverflowFlagContract (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int)
    (bits : Nat) (flag : Bool) : Prop :=
  flag = true ↔
    ¬ Casper.ComplexConvert.InSignedRange nOut
      (Casper.ComplexConvert.requantize q (Casper.ComplexConvert.signedDecode nIn bits) bpIn bpOut)

/-! Elementary integer arithmetic lemmas (pure Core/Std, zero Mathlib). -/

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) :
    Casper.ComplexConvert.pow2 a ≤ Casper.ComplexConvert.pow2 b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem pow2_add_nat (a b : Nat) :
    Casper.ComplexConvert.pow2 (a + b) =
      Casper.ComplexConvert.pow2 a * Casper.ComplexConvert.pow2 b :=
  Nat.pow_add 2 a b

theorem pow2_sub_mul (a b : Nat) (h : b ≤ a) :
    Casper.ComplexConvert.pow2 a =
      Casper.ComplexConvert.pow2 (a - b) * Casper.ComplexConvert.pow2 b := by
  rw [← pow2_add_nat (a - b) b, Nat.sub_add_cancel h]

theorem int_pow2_add (a b : Nat) :
    (Casper.ComplexConvert.pow2 (a + b) : Int) =
      (Casper.ComplexConvert.pow2 a : Int) * (Casper.ComplexConvert.pow2 b : Int) := by
  rw [pow2_add_nat, Int.natCast_mul]

theorem int_pow2_sub_mul (a b : Nat) (h : b ≤ a) :
    (Casper.ComplexConvert.pow2 a : Int) =
      (Casper.ComplexConvert.pow2 (a - b) : Int) * (Casper.ComplexConvert.pow2 b : Int) := by
  rw [pow2_sub_mul a b h, Int.natCast_mul]

theorem int_mul_le_right {a b c : Int} (h : a ≤ b) (hc : 0 < c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h (by omega)

theorem int_mul_lt_right {a b c : Int} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  Int.mul_lt_mul_of_pos_right h hc

theorem int_le_of_mul_le_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have h1 : b < a := by omega
    have h2 := int_mul_lt_right h1 hc
    omega

theorem int_lt_of_mul_lt_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have h1 : b ≤ a := by omega
    have h2 := int_mul_le_right h1 hc
    omega

/-- Top `h` bits of a `w`-bit signed word representing `y ∈ InSignedRange w`,
reinterpreted as an `h`-bit signed integer, equal `y / 2^(w - h)` (Euclidean floor). -/
theorem signedHighField_eq_ediv (w h : Nat) (hw : 0 < w) (hh : 0 < h) (hle : h ≤ w)
    (word : Nat) (hword : word < Casper.ComplexConvert.pow2 w) :
    signedHighField w h word =
      Casper.ComplexConvert.signedDecode w word / (Casper.ComplexConvert.pow2 (w - h) : Int) := by
  have hpw : Casper.ComplexConvert.pow2 w =
      Casper.ComplexConvert.pow2 (w - h) * Casper.ComplexConvert.pow2 h :=
    pow2_sub_mul w h hle
  have hpw1 : Casper.ComplexConvert.pow2 (w - 1) =
      Casper.ComplexConvert.pow2 (w - h) * Casper.ComplexConvert.pow2 (h - 1) := by
    have hs : w - 1 - (h - 1) = w - h := by omega
    rw [← hs]
    exact pow2_sub_mul (w - 1) (h - 1) (by omega)
  have hd_pos : 0 < Casper.ComplexConvert.pow2 (w - h) := Casper.ComplexConvert.pow2_pos _
  have hq_lt : word / Casper.ComplexConvert.pow2 (w - h) < Casper.ComplexConvert.pow2 h := by
    rw [Nat.div_lt_iff_lt_mul hd_pos]
    simpa [hpw, Nat.mul_comm] using hword
  have hmod : (word / Casper.ComplexConvert.pow2 (w - h)) % Casper.ComplexConvert.pow2 h =
      word / Casper.ComplexConvert.pow2 (w - h) := Nat.mod_eq_of_lt hq_lt
  unfold signedHighField
  rw [hmod]
  unfold Casper.ComplexConvert.signedDecode
  have hnat_div : ((word / Casper.ComplexConvert.pow2 (w - h) : Nat) : Int) =
      (word : Int) / (Casper.ComplexConvert.pow2 (w - h) : Int) :=
    (Int.natCast_ediv word (Casper.ComplexConvert.pow2 (w - h))).symm
  by_cases hsign : word < Casper.ComplexConvert.pow2 (w - 1)
  · have hq_sign : word / Casper.ComplexConvert.pow2 (w - h) < Casper.ComplexConvert.pow2 (h - 1) := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      simpa [hpw1, Nat.mul_comm] using hsign
    simp only [hsign, hq_sign, ite_true]
    exact hnat_div
  · have hq_sign : ¬ word / Casper.ComplexConvert.pow2 (w - h) < Casper.ComplexConvert.pow2 (h - 1) := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      simpa [hpw1, Nat.mul_comm] using hsign
    simp only [hsign, hq_sign, ite_false]
    have hpw_int : (Casper.ComplexConvert.pow2 w : Int) =
        (Casper.ComplexConvert.pow2 h : Int) * (Casper.ComplexConvert.pow2 (w - h) : Int) := by
      rw [hpw, Nat.mul_comm, Int.natCast_mul]
    have hdiv_sub : ((word : Int) - (Casper.ComplexConvert.pow2 w : Int)) /
        (Casper.ComplexConvert.pow2 (w - h) : Int) =
        ((word : Int) / (Casper.ComplexConvert.pow2 (w - h) : Int)) -
          (Casper.ComplexConvert.pow2 h : Int) := by
      rw [hpw_int, Int.sub_eq_add_neg, ← Int.neg_mul,
        Int.add_mul_ediv_right _ _ (by omega : (Casper.ComplexConvert.pow2 (w - h) : Int) ≠ 0)]
      omega
    rw [hdiv_sub, hnat_div]

theorem signedHighOverflow_iff_not_inRange (w nOut : Nat) (hw : 0 < w) (hnOut : 0 < nOut)
    (hlt : nOut < w) (word : Nat) (hword : word < Casper.ComplexConvert.pow2 w) :
    signedHighOverflow w (w - nOut + 1) word = true ↔
      ¬ Casper.ComplexConvert.InSignedRange nOut (Casper.ComplexConvert.signedDecode w word) := by
  have hh : 0 < w - nOut + 1 := by omega
  have hle : w - nOut + 1 ≤ w := by omega
  have hsub : w - (w - nOut + 1) = nOut - 1 := by omega
  unfold signedHighOverflow
  rw [signedHighField_eq_ediv w (w - nOut + 1) hw hh hle word hword, hsub]
  simp only [decide_eq_true_eq]
  let y := Casper.ComplexConvert.signedDecode w word
  let d : Int := Casper.ComplexConvert.pow2 (nOut - 1)
  have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
  have hdiv := Casper.ComplexConvert.div_data y d hd
  change (0 < y / d ∨ y / d < -1) ↔ ¬ Casper.ComplexConvert.InSignedRange nOut y
  unfold Casper.ComplexConvert.InSignedRange
  change (0 < y / d ∨ y / d < -1) ↔ ¬ (-d ≤ y ∧ y < d)
  constructor
  · intro hor hr
    rcases hor with hpos | hneg
    · have h1 : 1 * d ≤ (y / d) * d := int_mul_le_right (by omega) hd
      omega
    · have h1 : (y / d) * d ≤ (-2) * d := int_mul_le_right (by omega) hd
      omega
  · intro hnot
    by_cases h1 : y < -d
    · right
      by_cases hlt' : y / d < -1
      · exact hlt'
      · have h2 : (-1) * d ≤ (y / d) * d := int_mul_le_right (by omega) hd
        omega
    · left
      have h2 : d ≤ y := by omega
      by_cases hpos' : 0 < y / d
      · exact hpos'
      · have h3 : (y / d) * d ≤ 0 * d := int_mul_le_right (by omega) hd
        omega

theorem quantize_bounds_signed (q : Quant) (x : Int) (drop : Nat) (k : Nat)
    (hlo : -(Casper.ComplexConvert.pow2 (k + drop) : Int) ≤ x)
    (hhi : x < (Casper.ComplexConvert.pow2 (k + drop) : Int)) :
    -(Casper.ComplexConvert.pow2 k : Int) ≤ Casper.ComplexConvert.quantize q x drop ∧
      Casper.ComplexConvert.quantize q x drop ≤ (Casper.ComplexConvert.pow2 k : Int) := by
  have hc := Casper.ComplexConvert.quantize_contract q x drop
  let d : Int := Casper.ComplexConvert.pow2 drop
  have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos drop
  have hk : (Casper.ComplexConvert.pow2 (k + drop) : Int) =
      (Casper.ComplexConvert.pow2 k : Int) * d := int_pow2_add k drop
  rw [hk] at hlo hhi
  let y := Casper.ComplexConvert.quantize q x drop
  change -(Casper.ComplexConvert.pow2 k : Int) ≤ y ∧ y ≤ (Casper.ComplexConvert.pow2 k : Int)
  cases q with
  | truncate =>
      rcases hc with ⟨hl, hu⟩
      change y * d ≤ x at hl
      change x < (y + 1) * d at hu
      have h1 : -(Casper.ComplexConvert.pow2 k : Int) < y + 1 :=
        int_lt_of_mul_lt_right (by rw [Int.neg_mul]; omega) hd
      have h2 : y < (Casper.ComplexConvert.pow2 k : Int) :=
        int_lt_of_mul_lt_right (by omega : y * d < (Casper.ComplexConvert.pow2 k : Int) * d) hd
      omega
  | roundAway =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl
      change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have h1 : (-(Casper.ComplexConvert.pow2 k : Int) - 1) * (2 * d) < y * (2 * d) := by
        have hsub : (-(Casper.ComplexConvert.pow2 k : Int) - 1) * (2 * d) =
            -(2 * ((Casper.ComplexConvert.pow2 k : Int) * d)) - 2 * d := by
          rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h2 : y * (2 * d) < ((Casper.ComplexConvert.pow2 k : Int) + 1) * (2 * d) := by
        have hadd : ((Casper.ComplexConvert.pow2 k : Int) + 1) * (2 * d) =
            2 * ((Casper.ComplexConvert.pow2 k : Int) * d) + 2 * d := by
          rw [Int.add_mul, Int.one_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have hlo' := int_lt_of_mul_lt_right h1 h2d
      have hhi' := int_lt_of_mul_lt_right h2 h2d
      omega
  | roundEven =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl
      change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have h1 : (-(Casper.ComplexConvert.pow2 k : Int) - 1) * (2 * d) < y * (2 * d) := by
        have hsub : (-(Casper.ComplexConvert.pow2 k : Int) - 1) * (2 * d) =
            -(2 * ((Casper.ComplexConvert.pow2 k : Int) * d)) - 2 * d := by
          rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h2 : y * (2 * d) < ((Casper.ComplexConvert.pow2 k : Int) + 1) * (2 * d) := by
        have hadd : ((Casper.ComplexConvert.pow2 k : Int) + 1) * (2 * d) =
            2 * ((Casper.ComplexConvert.pow2 k : Int) * d) + 2 * d := by
          rw [Int.add_mul, Int.one_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have hlo' := int_lt_of_mul_lt_right h1 h2d
      have hhi' := int_lt_of_mul_lt_right h2 h2d
      omega

theorem quantize_bounds_small_signed (q : Quant) (x : Int) (drop nIn : Nat)
    (hnIn : 0 < nIn) (hdrop : nIn ≤ drop)
    (hlo : -(Casper.ComplexConvert.pow2 (nIn - 1) : Int) ≤ x)
    (hhi : x < (Casper.ComplexConvert.pow2 (nIn - 1) : Int)) :
    -1 ≤ Casper.ComplexConvert.quantize q x drop ∧ Casper.ComplexConvert.quantize q x drop ≤ 0 := by
  have hc := Casper.ComplexConvert.quantize_contract q x drop
  let d : Int := Casper.ComplexConvert.pow2 drop
  have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos drop
  have h2n : 2 * (Casper.ComplexConvert.pow2 (nIn - 1) : Int) ≤ d := by
    have h1 : Casper.ComplexConvert.pow2 nIn = 2 * Casper.ComplexConvert.pow2 (nIn - 1) :=
      Casper.ComplexConvert.pow2_double nIn hnIn
    have h2 : Casper.ComplexConvert.pow2 nIn ≤ Casper.ComplexConvert.pow2 drop :=
      two_pow_le_two_pow hdrop
    omega
  let y := Casper.ComplexConvert.quantize q x drop
  change -1 ≤ y ∧ y ≤ 0
  cases q with
  | truncate =>
      rcases hc with ⟨hl, hu⟩
      change y * d ≤ x at hl
      change x < (y + 1) * d at hu
      have h1 : (-1) * d < (y + 1) * d := by omega
      have h2 : y * d < 1 * d := by omega
      have h1' := int_lt_of_mul_lt_right h1 hd
      have h2' := int_lt_of_mul_lt_right h2 hd
      omega
  | roundAway =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl
      change 2 * (y * d - x) ≤ d at hu
      have h1 : (-1) * d ≤ y * d := by omega
      have h2 : y * d < 1 * d := by omega
      have h1' := int_le_of_mul_le_right h1 hd
      have h2' := int_lt_of_mul_lt_right h2 hd
      omega
  | roundEven =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl
      change 2 * (y * d - x) ≤ d at hu
      have h1 : (-1) * d ≤ y * d := by omega
      have h2 : y * d < 1 * d := by omega
      have h1' := int_le_of_mul_le_right h1 hd
      have h2' := int_lt_of_mul_lt_right h2 hd
      omega

/-- Universal exactness of `convert_of_init.m` at `6989d899` (`CASPER-008` and `CASPER-212` fix):
for all quantizers, positive widths, and integer binary points, `signedOverflowFlag`
raises `true` if and only if the post-rounding rescaled signed integer lies outside
`InSignedRange nOut`. -/
theorem signedOverflowFlag_contract (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat)
    (hnIn : 0 < nIn) (hnOut : 0 < nOut)
    (hbits : bits < Casper.ComplexConvert.pow2 nIn) :
    SignedOverflowFlagContract q nIn nOut bpIn bpOut bits
      (signedOverflowFlag q nIn nOut bpIn bpOut bits) := by
  unfold SignedOverflowFlagContract
  have hx : Casper.ComplexConvert.InSignedRange nIn (Casper.ComplexConvert.signedDecode nIn bits) :=
    Casper.ComplexConvert.signedDecode_range nIn hnIn bits hbits
  unfold Casper.ComplexConvert.InSignedRange at hx
  by_cases hround : signedShift bpIn bpOut < 0 ∧ q ≠ .truncate
  · rcases hround with ⟨hshift, hq⟩
    have hq_ne : (q != .truncate) = true := by cases q <;> simp_all
    have hdrop_pos : 0 < bpIn - bpOut := by unfold signedShift at hshift; omega
    let drop := (bpIn - bpOut).toNat
    have hdrop_eq : (drop : Int) = bpIn - bpOut := Int.toNat_of_nonneg (by omega)
    have hreq : Casper.ComplexConvert.requantize q (Casper.ComplexConvert.signedDecode nIn bits) bpIn bpOut =
        Casper.ComplexConvert.quantize q (Casper.ComplexConvert.signedDecode nIn bits) drop := by
      unfold Casper.ComplexConvert.requantize
      have : ¬ bpIn ≤ bpOut := by omega
      simp [this, drop]
    let rw := signedRoundedWidth nIn bpIn bpOut
    have hrw_ge2 : 2 ≤ rw := by unfold rw signedRoundedWidth; omega
    have hrw_pos : 0 < rw := by omega
    have hscaled_in_rw : Casper.ComplexConvert.InSignedRange rw
        (Casper.ComplexConvert.quantize q (Casper.ComplexConvert.signedDecode nIn bits) drop) := by
      unfold Casper.ComplexConvert.InSignedRange
      by_cases hdn : drop < nIn
      · have hsplit : nIn - 1 = (nIn - 1 - drop) + drop := by omega
        have hb := quantize_bounds_signed q (Casper.ComplexConvert.signedDecode nIn bits) drop (nIn - 1 - drop)
          (by simpa [← hsplit] using hx.1) (by simpa [← hsplit] using hx.2)
        have hrw_eq : rw = (nIn - 1 - drop) + 2 := by
          unfold rw signedRoundedWidth signedShift; omega
        have hpow_rw : Casper.ComplexConvert.pow2 (rw - 1) =
            2 * Casper.ComplexConvert.pow2 (nIn - 1 - drop) := by
          have : rw - 1 = (nIn - 1 - drop) + 1 := by omega
          rw [this, Casper.ComplexConvert.pow2, Nat.pow_succ, Nat.mul_comm]; rfl
        have hpk_pos := Casper.ComplexConvert.pow2_int_pos (nIn - 1 - drop)
        omega
      · have hb := quantize_bounds_small_signed q (Casper.ComplexConvert.signedDecode nIn bits) drop nIn hnIn (by omega) hx.1 hx.2
        have hpow_ge : 2 ≤ Casper.ComplexConvert.pow2 (rw - 1) := by
          have h1 := two_pow_le_two_pow (show 1 ≤ rw - 1 by omega)
          simpa [Casper.ComplexConvert.pow2] using h1
        omega
    have hwb_eq : signedWbLost q nIn nOut bpIn bpOut = (rw : Int) - (nOut : Int) := by
      unfold signedWbLost; simp [hshift, hq_ne, rw]
    rw [hreq]
    unfold signedOverflowFlag
    rw [hwb_eq]
    by_cases hle : (rw : Int) - (nOut : Int) ≤ 0
    · simp only [hle, ite_true, Bool.false_eq_true, false_iff, Classical.not_not]
      have hpow_le := two_pow_le_two_pow (show rw - 1 ≤ nOut - 1 by omega)
      unfold Casper.ComplexConvert.InSignedRange at hscaled_in_rw ⊢
      omega
    · have hlt : nOut < rw := by omega
      have huses : signedUsesRounding q nIn nOut bpIn bpOut = true := by
        unfold signedUsesRounding
        simp [hshift, hq_ne, hwb_eq]
        omega
      simp only [hle, ite_false, huses, ite_true]
      have htoNat : ((rw : Int) - (nOut : Int)).toNat = rw - nOut := by omega
      rw [htoNat]
      have hw_lt : signedRoundedWord q nIn bpIn bpOut bits < Casper.ComplexConvert.pow2 rw :=
        Casper.ComplexConvert.convertBits_lt q .wrap rw bpIn bpOut _
      have hdec : Casper.ComplexConvert.signedDecode rw (signedRoundedWord q nIn bpIn bpOut bits) =
          Casper.ComplexConvert.quantize q (Casper.ComplexConvert.signedDecode nIn bits) drop := by
        unfold signedRoundedWord
        rw [Casper.ComplexConvert.convertBits_no_overflow q .wrap rw hrw_pos bpIn bpOut _
          (by rw [hreq]; exact hscaled_in_rw), hreq]
      have hiff := signedHighOverflow_iff_not_inRange rw nOut hrw_pos hnOut hlt
        (signedRoundedWord q nIn bpIn bpOut bits) hw_lt
      simpa [rw, hdec] using hiff
  · have hnot_round : (decide (signedShift bpIn bpOut < 0) && (q != .truncate)) = false := by
      cases q with
      | truncate => simp
      | roundAway =>
          have hge : ¬ signedShift bpIn bpOut < 0 := fun h => hround ⟨h, by decide⟩
          simp [hge]
      | roundEven =>
          have hge : ¬ signedShift bpIn bpOut < 0 := fun h => hround ⟨h, by decide⟩
          simp [hge]
    have hnot_uses : signedUsesRounding q nIn nOut bpIn bpOut = false := by
      unfold signedUsesRounding; simp [hnot_round]
    have hwb_eq : signedWbLost q nIn nOut bpIn bpOut =
        (nIn : Int) - (nOut : Int) + signedShift bpIn bpOut := by
      unfold signedWbLost
      by_cases hs : signedShift bpIn bpOut < 0
      · have hqf : (q != .truncate) = false := by cases q <;> simp_all
        simp [hs, hqf]
      · simp [hs]
    unfold signedOverflowFlag
    rw [hwb_eq, hnot_uses]
    by_cases hshift_nonneg : 0 ≤ signedShift bpIn bpOut
    · let s := (bpOut - bpIn).toNat
      have hs_eq : (s : Int) = signedShift bpIn bpOut := by
        unfold s signedShift; exact Int.toNat_of_nonneg hshift_nonneg
      have hreq : Casper.ComplexConvert.requantize q (Casper.ComplexConvert.signedDecode nIn bits) bpIn bpOut =
          Casper.ComplexConvert.signedDecode nIn bits * (Casper.ComplexConvert.pow2 s : Int) := by
        unfold Casper.ComplexConvert.requantize
        have : bpIn ≤ bpOut := by unfold signedShift at hshift_nonneg; omega
        simp [this, s]
      rw [hreq]
      have hps := Casper.ComplexConvert.pow2_int_pos s
      by_cases hle : (nIn : Int) - (nOut : Int) + signedShift bpIn bpOut ≤ 0
      · simp only [hle, ite_true, Bool.false_eq_true, false_iff, Classical.not_not]
        unfold Casper.ComplexConvert.InSignedRange
        have hpow_le := two_pow_le_two_pow (show (nIn - 1) + s ≤ nOut - 1 by omega)
        have hmul_eq : (Casper.ComplexConvert.pow2 (nIn - 1) : Int) *
            (Casper.ComplexConvert.pow2 s : Int) =
            (Casper.ComplexConvert.pow2 ((nIn - 1) + s) : Int) := (int_pow2_add _ _).symm
        have h1 : (-(Casper.ComplexConvert.pow2 (nIn - 1) : Int)) * (Casper.ComplexConvert.pow2 s : Int) ≤
            Casper.ComplexConvert.signedDecode nIn bits * (Casper.ComplexConvert.pow2 s : Int) :=
          int_mul_le_right hx.1 hps
        have h2 : Casper.ComplexConvert.signedDecode nIn bits * (Casper.ComplexConvert.pow2 s : Int) <
            (Casper.ComplexConvert.pow2 (nIn - 1) : Int) * (Casper.ComplexConvert.pow2 s : Int) :=
          int_mul_lt_right hx.2 hps
        rw [Int.neg_mul, hmul_eq] at h1
        rw [hmul_eq] at h2
        omega
      · simp only [hle, ite_false, Bool.false_eq_true]
        by_cases hall : (nOut : Int) ≤ signedShift bpIn bpOut
        · simp only [hall, ite_true, decide_eq_true_eq]
          have hge_pow : (Casper.ComplexConvert.pow2 (nOut - 1) : Int) <
              (Casper.ComplexConvert.pow2 s : Int) := by
            have h1 := two_pow_le_two_pow (show nOut ≤ s by omega)
            have h2 := Casper.ComplexConvert.pow2_double nOut hnOut
            have h3 := Casper.ComplexConvert.pow2_pos (nOut - 1)
            omega
          unfold Casper.ComplexConvert.InSignedRange
          have hpout := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
          constructor
          · intro hne hr
            by_cases hpos : 0 < Casper.ComplexConvert.signedDecode nIn bits
            · have h1 := int_mul_le_right (show (1 : Int) ≤ Casper.ComplexConvert.signedDecode nIn bits by omega) hps
              rw [Int.one_mul] at h1; omega
            · have h1 := int_mul_le_right (show Casper.ComplexConvert.signedDecode nIn bits ≤ -1 by omega) hps
              rw [Int.neg_mul, Int.one_mul] at h1; omega
          · intro hnot hzero
            apply hnot
            rw [hzero, Int.zero_mul]
            omega
        · simp only [hall, ite_false]
          have hnOut_sub : 0 < nOut - s := by omega
          have hlt_sub : nOut - s < nIn := by omega
          have htoNat : ((nIn : Int) - (nOut : Int) + signedShift bpIn bpOut).toNat =
              nIn - (nOut - s) := by omega
          rw [htoNat]
          rw [signedHighOverflow_iff_not_inRange nIn (nOut - s) hnIn hnOut_sub hlt_sub bits hbits]
          have hiff_range : Casper.ComplexConvert.InSignedRange (nOut - s)
              (Casper.ComplexConvert.signedDecode nIn bits) ↔
              Casper.ComplexConvert.InSignedRange nOut
                (Casper.ComplexConvert.signedDecode nIn bits * (Casper.ComplexConvert.pow2 s : Int)) := by
            unfold Casper.ComplexConvert.InSignedRange
            have hexp : nOut - 1 = (nOut - s - 1) + s := by omega
            have hpow : (Casper.ComplexConvert.pow2 (nOut - 1) : Int) =
                (Casper.ComplexConvert.pow2 (nOut - s - 1) : Int) *
                  (Casper.ComplexConvert.pow2 s : Int) := by
              rw [hexp]; exact int_pow2_add _ _
            rw [hpow, ← Int.neg_mul]
            constructor
            · intro ⟨h1, h2⟩
              exact ⟨int_mul_le_right h1 hps, int_mul_lt_right h2 hps⟩
            · intro ⟨h1, h2⟩
              exact ⟨int_le_of_mul_le_right h1 hps, int_lt_of_mul_lt_right h2 hps⟩
          exact not_congr hiff_range
    · have hshift_neg : signedShift bpIn bpOut < 0 := by omega
      have hq_trunc : q = .truncate := by
        cases q with
        | truncate => rfl
        | roundAway => exact absurd ⟨hshift_neg, by decide⟩ hround
        | roundEven => exact absurd ⟨hshift_neg, by decide⟩ hround
      subst hq_trunc
      let drop := (bpIn - bpOut).toNat
      have hdrop_eq : (drop : Int) = bpIn - bpOut := by
        unfold drop; unfold signedShift at hshift_neg
        exact Int.toNat_of_nonneg (by omega)
      have hreq : Casper.ComplexConvert.requantize .truncate (Casper.ComplexConvert.signedDecode nIn bits) bpIn bpOut =
          Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) := by
        unfold Casper.ComplexConvert.requantize Casper.ComplexConvert.quantize
        have : ¬ bpIn ≤ bpOut := by unfold signedShift at hshift_neg; omega
        simp [this, drop]
      rw [hreq]
      have hd := Casper.ComplexConvert.pow2_int_pos drop
      have hdiv := Casper.ComplexConvert.div_data (Casper.ComplexConvert.signedDecode nIn bits)
        (Casper.ComplexConvert.pow2 drop : Int) hd
      by_cases hle : (nIn : Int) - (nOut : Int) + signedShift bpIn bpOut ≤ 0
      · simp only [hle, ite_true, Bool.false_eq_true, false_iff, Classical.not_not]
        unfold Casper.ComplexConvert.InSignedRange
        by_cases hdn : drop < nIn
        · have hpow : (Casper.ComplexConvert.pow2 (nIn - 1) : Int) =
              (Casper.ComplexConvert.pow2 (nIn - 1 - drop) : Int) *
                (Casper.ComplexConvert.pow2 drop : Int) :=
            int_pow2_sub_mul (nIn - 1) drop (by omega)
          have hpow_le := two_pow_le_two_pow (show nIn - 1 - drop ≤ nOut - 1 by unfold signedShift at hle; omega)
          rw [hpow] at hx
          have h1 : -(Casper.ComplexConvert.pow2 (nIn - 1 - drop) : Int) <
              Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) + 1 :=
            int_lt_of_mul_lt_right (by
              rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega) hd
          have h2 : Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) <
              (Casper.ComplexConvert.pow2 (nIn - 1 - drop) : Int) :=
            int_lt_of_mul_lt_right (by omega) hd
          omega
        · have hb := quantize_bounds_small_signed .truncate (Casper.ComplexConvert.signedDecode nIn bits) drop nIn hnIn (by omega) hx.1 hx.2
          have hq_def : Casper.ComplexConvert.quantize .truncate (Casper.ComplexConvert.signedDecode nIn bits) drop =
              Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) := rfl
          rw [hq_def] at hb
          have hpout := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
          omega
      · simp only [hle, ite_false, Bool.false_eq_true]
        have hall : ¬ (nOut : Int) ≤ signedShift bpIn bpOut := by omega
        simp only [hall, ite_false]
        have hpos_sum : 0 < nOut + drop := by omega
        have hlt_sum : nOut + drop < nIn := by unfold signedShift at hle; omega
        have htoNat : ((nIn : Int) - (nOut : Int) + signedShift bpIn bpOut).toNat =
            nIn - (nOut + drop) := by unfold signedShift at *; omega
        rw [htoNat]
        rw [signedHighOverflow_iff_not_inRange nIn (nOut + drop) hnIn hpos_sum hlt_sum bits hbits]
        have hiff_range : Casper.ComplexConvert.InSignedRange (nOut + drop)
            (Casper.ComplexConvert.signedDecode nIn bits) ↔
            Casper.ComplexConvert.InSignedRange nOut
              (Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int)) := by
          unfold Casper.ComplexConvert.InSignedRange
          have hexp : nOut + drop - 1 = (nOut - 1) + drop := by omega
          have hpow : (Casper.ComplexConvert.pow2 (nOut + drop - 1) : Int) =
              (Casper.ComplexConvert.pow2 (nOut - 1) : Int) *
                (Casper.ComplexConvert.pow2 drop : Int) := by
            rw [hexp]; exact int_pow2_add _ _
          rw [hpow]
          constructor
          · intro ⟨h1, h2⟩
            have hl : -(Casper.ComplexConvert.pow2 (nOut - 1) : Int) <
                Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) + 1 :=
              int_lt_of_mul_lt_right (by rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega) hd
            have hu : Casper.ComplexConvert.signedDecode nIn bits / (Casper.ComplexConvert.pow2 drop : Int) <
                (Casper.ComplexConvert.pow2 (nOut - 1) : Int) :=
              int_lt_of_mul_lt_right (by omega) hd
            omega
          · intro ⟨h1, h2⟩
            have hl := int_mul_le_right h1 hd
            have hu := int_mul_le_right (show Casper.ComplexConvert.signedDecode nIn bits /
              (Casper.ComplexConvert.pow2 drop : Int) + 1 ≤ (Casper.ComplexConvert.pow2 (nOut - 1) : Int) by omega) hd
            rw [Int.neg_mul] at hl
            rw [Int.add_mul, Int.one_mul] at hu
            omega
        exact not_congr hiff_range

theorem signedOverflowFlag_zero (q : Quant) (nIn nOut : Nat) (bpIn bpOut : Int)
    (hnIn : 0 < nIn) (hnOut : 0 < nOut) :
    signedOverflowFlag q nIn nOut bpIn bpOut 0 = false := by
  have hc := signedOverflowFlag_contract q nIn nOut bpIn bpOut 0 hnIn hnOut
    (Casper.ComplexConvert.pow2_pos nIn)
  have hzero : Casper.ComplexConvert.InSignedRange nOut
      (Casper.ComplexConvert.requantize q (Casper.ComplexConvert.signedDecode nIn 0) bpIn bpOut) := by
    have hsd : Casper.ComplexConvert.signedDecode nIn 0 = 0 := by
      simp [Casper.ComplexConvert.signedDecode, Casper.ComplexConvert.pow2_pos]
    rw [hsd, Casper.ComplexConvert.requantize_zero]
    unfold Casper.ComplexConvert.InSignedRange
    have := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
    omega
  cases hf : signedOverflowFlag q nIn nOut bpIn bpOut 0
  · rfl
  · exact False.elim ((hc.mp hf) hzero)

/-!
### Post-rounding unsigned overflow detector (`unsigned_overflow` in `bus_convert_init.m:401-449`)
-/

def unsignedDropped (bpIn bpOut : Int) : Int := bpIn - bpOut

def unsignedUsesRounding (q : Quant) (bpIn bpOut : Int) : Bool :=
  decide (0 < unsignedDropped bpIn bpOut) && (q != .truncate)

def unsignedStageWidth (q : Quant) (nIn : Nat) (bpIn bpOut : Int) : Nat :=
  if unsignedUsesRounding q bpIn bpOut then
    (max 1 ((nIn : Int) - unsignedDropped bpIn bpOut + 1)).toNat
  else nIn

def unsignedStageDropped (q : Quant) (bpIn bpOut : Int) : Int :=
  if unsignedUsesRounding q bpIn bpOut then 0 else unsignedDropped bpIn bpOut

def unsignedStageWord (arith : InputArithmetic) (q : Quant) (nIn : Nat)
    (bpIn bpOut : Int) (bits : Nat) : Nat :=
  if unsignedUsesRounding q bpIn bpOut then
    let w := unsignedStageWidth q nIn bpIn bpOut
    Casper.ComplexConvert.encode w
      (Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut)
  else bits

def unsignedFirstHigh (arith : InputArithmetic) (q : Quant) (nIn nOut : Nat)
    (bpIn bpOut : Int) : Int :=
  let w := unsignedStageWidth q nIn bpIn bpOut
  let d := unsignedStageDropped q bpIn bpOut
  let raw := max 0 ((nOut : Int) + d)
  if arith == .signed then min raw ((w : Int) - 1) else raw

def unsignedOverflowFlag (arith : InputArithmetic) (q : Quant) (nIn nOut : Nat)
    (bpIn bpOut : Int) (bits : Nat) : Bool :=
  let w := unsignedStageWidth q nIn bpIn bpOut
  let word := unsignedStageWord arith q nIn bpIn bpOut bits
  let fh := unsignedFirstHigh arith q nIn nOut bpIn bpOut
  if fh < (w : Int) then
    let high := (word / Casper.ComplexConvert.pow2 fh.toNat) %
      Casper.ComplexConvert.pow2 (w - fh.toNat)
    decide (high ≠ 0)
  else false

/-- Independent post-rounding unsigned overflow specification. -/
def UnsignedOverflowFlagContract (arith : InputArithmetic) (q : Quant) (nIn nOut : Nat)
    (bpIn bpOut : Int) (bits : Nat) (flag : Bool) : Prop :=
  flag = true ↔
    ¬ InUnsignedRange nOut
      (Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut)

theorem quantize_bounds_unsigned (q : Quant) (x : Int) (drop nIn : Nat)
    (hdrop : drop ≤ nIn) (h0 : 0 ≤ x) (hhi : x < (Casper.ComplexConvert.pow2 nIn : Int)) :
    0 ≤ Casper.ComplexConvert.quantize q x drop ∧
      Casper.ComplexConvert.quantize q x drop ≤ (Casper.ComplexConvert.pow2 (nIn - drop) : Int) := by
  have hc := Casper.ComplexConvert.quantize_contract q x drop
  let d : Int := Casper.ComplexConvert.pow2 drop
  have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos drop
  have hpow : (Casper.ComplexConvert.pow2 nIn : Int) =
      (Casper.ComplexConvert.pow2 (nIn - drop) : Int) * d :=
    int_pow2_sub_mul nIn drop hdrop
  rw [hpow] at hhi
  let y := Casper.ComplexConvert.quantize q x drop
  change 0 ≤ y ∧ y ≤ (Casper.ComplexConvert.pow2 (nIn - drop) : Int)
  cases q with
  | truncate =>
      rcases hc with ⟨hl, hu⟩
      change y * d ≤ x at hl; change x < (y + 1) * d at hu
      have h1 := int_lt_of_mul_lt_right (by rw [Int.zero_mul]; omega : 0 * d < (y + 1) * d) hd
      have h2 := int_lt_of_mul_lt_right (by omega : y * d < (Casper.ComplexConvert.pow2 (nIn - drop) : Int) * d) hd
      omega
  | roundAway =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl; change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have h1 : (-1) * (2 * d) < y * (2 * d) := by
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h2 : y * (2 * d) < ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) + 1) * (2 * d) := by
        have hadd : ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) + 1) * (2 * d) =
            2 * ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) * d) + 2 * d := by
          rw [Int.add_mul, Int.one_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h1' := int_lt_of_mul_lt_right h1 h2d
      have h2' := int_lt_of_mul_lt_right h2 h2d
      omega
  | roundEven =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl; change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have h1 : (-1) * (2 * d) < y * (2 * d) := by
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h2 : y * (2 * d) < ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) + 1) * (2 * d) := by
        have hadd : ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) + 1) * (2 * d) =
            2 * ((Casper.ComplexConvert.pow2 (nIn - drop) : Int) * d) + 2 * d := by
          rw [Int.add_mul, Int.one_mul, Int.mul_left_comm]
        have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
        omega
      have h1' := int_lt_of_mul_lt_right h1 h2d
      have h2' := int_lt_of_mul_lt_right h2 h2d
      omega

theorem quantize_zero_unsigned_large_drop (q : Quant) (x : Int) (drop nIn : Nat)
    (hdrop : nIn < drop) (h0 : 0 ≤ x) (hhi : x < (Casper.ComplexConvert.pow2 nIn : Int)) :
    Casper.ComplexConvert.quantize q x drop = 0 := by
  have hc := Casper.ComplexConvert.quantize_contract q x drop
  let d : Int := Casper.ComplexConvert.pow2 drop
  have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos drop
  have h2n : 2 * (Casper.ComplexConvert.pow2 nIn : Int) ≤ d := by
    have h1 := two_pow_le_two_pow (show nIn + 1 ≤ drop by omega)
    have h2 : Casper.ComplexConvert.pow2 (nIn + 1) = 2 * Casper.ComplexConvert.pow2 nIn := by
      rw [Casper.ComplexConvert.pow2, Nat.pow_succ, Nat.mul_comm]; rfl
    omega
  let y := Casper.ComplexConvert.quantize q x drop
  change y = 0
  cases q with
  | truncate =>
      rcases hc with ⟨hl, hu⟩
      change y * d ≤ x at hl; change x < (y + 1) * d at hu
      have h1 := int_lt_of_mul_lt_right (by rw [Int.zero_mul]; omega : 0 * d < (y + 1) * d) hd
      have h2 := int_lt_of_mul_lt_right (by rw [Int.one_mul]; omega : y * d < 1 * d) hd
      omega
  | roundAway =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl; change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
      have h1 := int_lt_of_mul_lt_right (by omega : (-1) * (2 * d) < y * (2 * d)) h2d
      have h2 := int_lt_of_mul_lt_right (by omega : y * (2 * d) < 1 * (2 * d)) h2d
      omega
  | roundEven =>
      rcases hc.1 with ⟨hl, hu⟩
      change -d ≤ 2 * (y * d - x) at hl; change 2 * (y * d - x) ≤ d at hu
      have h2d : 0 < 2 * d := by omega
      have hy : y * (2 * d) = 2 * (y * d) := by rw [Int.mul_left_comm]
      have h1 := int_lt_of_mul_lt_right (by omega : (-1) * (2 * d) < y * (2 * d)) h2d
      have h2 := int_lt_of_mul_lt_right (by omega : y * (2 * d) < 1 * (2 * d)) h2d
      omega

theorem unsigned_high_nonzero_iff (w fh word : Nat) (hfh : fh < w)
    (hword : word < Casper.ComplexConvert.pow2 w) :
    (word / Casper.ComplexConvert.pow2 fh) % Casper.ComplexConvert.pow2 (w - fh) ≠ 0 ↔
      Casper.ComplexConvert.pow2 fh ≤ word := by
  have hpw : Casper.ComplexConvert.pow2 w =
      Casper.ComplexConvert.pow2 fh * Casper.ComplexConvert.pow2 (w - fh) := by
    rw [Nat.mul_comm]
    have h1 := pow2_sub_mul w fh (by omega)
    simpa [Nat.mul_comm] using h1
  have hq_lt : word / Casper.ComplexConvert.pow2 fh < Casper.ComplexConvert.pow2 (w - fh) := by
    rw [Nat.div_lt_iff_lt_mul (Casper.ComplexConvert.pow2_pos fh)]
    simpa [hpw, Nat.mul_comm] using hword
  rw [Nat.mod_eq_of_lt hq_lt]
  have hp := Casper.ComplexConvert.pow2_pos fh
  constructor
  · intro hne
    by_cases hge : Casper.ComplexConvert.pow2 fh ≤ word
    · exact hge
    · exact False.elim (hne (Nat.div_eq_of_lt (by omega)))
  · intro hge hzero
    have := Nat.div_eq_zero_iff.mp hzero
    omega

theorem signed_high_nonzero_iff (w fh word : Nat) (hw : 0 < w) (hfh : fh < w)
    (hword : word < Casper.ComplexConvert.pow2 w) :
    (word / Casper.ComplexConvert.pow2 fh) % Casper.ComplexConvert.pow2 (w - fh) ≠ 0 ↔
      Casper.ComplexConvert.signedDecode w word < 0 ∨
      (Casper.ComplexConvert.pow2 fh : Int) ≤ Casper.ComplexConvert.signedDecode w word := by
  rw [unsigned_high_nonzero_iff w fh word hfh hword]
  unfold Casper.ComplexConvert.signedDecode
  have hle : Casper.ComplexConvert.pow2 fh ≤ Casper.ComplexConvert.pow2 (w - 1) :=
    two_pow_le_two_pow (by omega)
  by_cases hsign : word < Casper.ComplexConvert.pow2 (w - 1)
  · simp only [hsign, ite_true]
    omega
  · simp only [hsign, ite_false]
    have hneg : (word : Int) - (Casper.ComplexConvert.pow2 w : Int) < 0 := by omega
    constructor
    · intro _; exact Or.inl hneg
    · intro _; omega

/-- Universal exactness of `unsigned_overflow` in `bus_convert_init.m:401-449`
(`CASPER-083` and `CASPER-008` fix): for every input arithmetic (`unsigned`, `signed`,
`boolean`), every quantizer, every positive width pair, and every `bpIn ≤ nIn` and
arbitrary `bpOut : Int`, `unsignedOverflowFlag` raises `true` if and only if the
post-rounding rescaled integer lies outside `InUnsignedRange nOut`. -/
theorem unsignedOverflowFlag_contract_any_width (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat)
    (hnIn : 0 < nIn)
    (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0)
    (hbits : bits < Casper.ComplexConvert.pow2 nIn) :
    UnsignedOverflowFlagContract arith q nIn nOut bpIn bpOut bits
      (unsignedOverflowFlag arith q nIn nOut bpIn bpOut bits) := by
  unfold UnsignedOverflowFlagContract
  by_cases hround : 0 < unsignedDropped bpIn bpOut ∧ q ≠ .truncate
  · rcases hround with ⟨hdrop_pos, hq⟩
    have hq_ne : (q != .truncate) = true := by cases q <;> simp_all
    have huses : unsignedUsesRounding q bpIn bpOut = true := by
      unfold unsignedUsesRounding; simp [hdrop_pos, hq_ne]
    let drop := (bpIn - bpOut).toNat
    have hdrop_eq : (drop : Int) = bpIn - bpOut := by
      unfold drop; unfold unsignedDropped at hdrop_pos
      exact Int.toNat_of_nonneg (by omega)
    have hreq : Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut =
        Casper.ComplexConvert.quantize q (inputInteger arith nIn bits) drop := by
      unfold Casper.ComplexConvert.requantize
      have : ¬ bpIn ≤ bpOut := by unfold unsignedDropped at hdrop_pos; omega
      simp [this, drop]
    let w := unsignedStageWidth q nIn bpIn bpOut
    have hw_def : w = (max 1 ((nIn : Int) - (drop : Int) + 1)).toNat := by
      unfold w unsignedStageWidth unsignedDropped
      simp [huses, hdrop_eq]
    have hw_pos : 0 < w := by omega
    have hsd : unsignedStageDropped q bpIn bpOut = 0 := by
      unfold unsignedStageDropped; simp [huses]
    have hword_def : unsignedStageWord arith q nIn bpIn bpOut bits =
        Casper.ComplexConvert.encode w
          (Casper.ComplexConvert.quantize q (inputInteger arith nIn bits) drop) := by
      unfold unsignedStageWord
      simp [huses, w, hreq]
    have hword_lt : Casper.ComplexConvert.encode w
        (Casper.ComplexConvert.quantize q (inputInteger arith nIn bits) drop) <
        Casper.ComplexConvert.pow2 w := Casper.ComplexConvert.encode_lt w _
    unfold unsignedOverflowFlag
    rw [hreq, hword_def]
    unfold unsignedFirstHigh
    rw [hsd]
    dsimp only
    have hmax0 : max (0 : Int) ((nOut : Int) + 0) = (nOut : Int) := by omega
    rw [hmax0]
    cases arith with
    | signed =>
        simp only [beq_self_eq_true, ite_true]
        have hx : Casper.ComplexConvert.InSignedRange nIn (inputInteger .signed nIn bits) :=
          Casper.ComplexConvert.signedDecode_range nIn hnIn bits hbits
        unfold Casper.ComplexConvert.InSignedRange at hx
        have hy_in_w : Casper.ComplexConvert.InSignedRange w
            (Casper.ComplexConvert.quantize q (inputInteger .signed nIn bits) drop) := by
          unfold Casper.ComplexConvert.InSignedRange
          by_cases hdn : drop < nIn
          · have hsplit : nIn - 1 = (nIn - 1 - drop) + drop := by omega
            have hb := quantize_bounds_signed q (inputInteger .signed nIn bits) drop (nIn - 1 - drop)
              (by simpa [← hsplit] using hx.1) (by simpa [← hsplit] using hx.2)
            have hw_eq : w = (nIn - 1 - drop) + 2 := by omega
            have hpow_w : Casper.ComplexConvert.pow2 (w - 1) =
                2 * Casper.ComplexConvert.pow2 (nIn - 1 - drop) := by
              have : w - 1 = (nIn - 1 - drop) + 1 := by omega
              rw [this, Casper.ComplexConvert.pow2, Nat.pow_succ, Nat.mul_comm]; rfl
            have hpk := Casper.ComplexConvert.pow2_int_pos (nIn - 1 - drop)
            omega
          · by_cases heq : drop = nIn
            · have hb := quantize_bounds_small_signed q (inputInteger .signed nIn bits) drop nIn hnIn (by omega) hx.1 hx.2
              have hw1 : w = 1 := by omega
              simp [hw1, Casper.ComplexConvert.pow2]
              omega
            · have hzero : Casper.ComplexConvert.quantize q (inputInteger .signed nIn bits) drop = 0 := by
                have hc := Casper.ComplexConvert.quantize_contract q (inputInteger .signed nIn bits) drop
                let d : Int := Casper.ComplexConvert.pow2 drop
                have hd : 0 < d := Casper.ComplexConvert.pow2_int_pos drop
                have h4n : 4 * (Casper.ComplexConvert.pow2 (nIn - 1) : Int) ≤ d := by
                  have h1 := two_pow_le_two_pow (show (nIn - 1) + 2 ≤ drop by omega)
                  have h2 : Casper.ComplexConvert.pow2 ((nIn - 1) + 2) =
                      4 * Casper.ComplexConvert.pow2 (nIn - 1) := by
                    rw [pow2_add_nat]; simp [Casper.ComplexConvert.pow2]; omega
                  omega
                cases q with
                | truncate => exact absurd rfl hq
                | roundAway =>
                    rcases hc.1 with ⟨hl, hu⟩
                    change -d ≤ 2 * (Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * d -
                      inputInteger .signed nIn bits) at hl
                    change 2 * (Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * d -
                      inputInteger .signed nIn bits) ≤ d at hu
                    have h2d : 0 < 2 * d := by omega
                    have hy : Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * (2 * d) =
                        2 * (Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * d) := by
                      rw [Int.mul_left_comm]
                    have h1 := int_lt_of_mul_lt_right (by rw [Int.neg_mul, Int.one_mul]; omega : (-1) * (2 * d) <
                        Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * (2 * d)) h2d
                    have h2 := int_lt_of_mul_lt_right (by rw [Int.one_mul]; omega :
                        Casper.ComplexConvert.quantize .roundAway (inputInteger .signed nIn bits) drop * (2 * d) <
                        1 * (2 * d)) h2d
                    omega
                | roundEven =>
                    rcases hc.1 with ⟨hl, hu⟩
                    change -d ≤ 2 * (Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * d -
                      inputInteger .signed nIn bits) at hl
                    change 2 * (Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * d -
                      inputInteger .signed nIn bits) ≤ d at hu
                    have h2d : 0 < 2 * d := by omega
                    have hy : Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * (2 * d) =
                        2 * (Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * d) := by
                      rw [Int.mul_left_comm]
                    have h1 := int_lt_of_mul_lt_right (by rw [Int.neg_mul, Int.one_mul]; omega : (-1) * (2 * d) <
                        Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * (2 * d)) h2d
                    have h2 := int_lt_of_mul_lt_right (by rw [Int.one_mul]; omega :
                        Casper.ComplexConvert.quantize .roundEven (inputInteger .signed nIn bits) drop * (2 * d) <
                        1 * (2 * d)) h2d
                    omega
              rw [hzero]
              have := Casper.ComplexConvert.pow2_int_pos (w - 1)
              omega
        have hfh_lt : min (nOut : Int) ((unsignedStageWidth q nIn bpIn bpOut : Int) - 1) <
            (unsignedStageWidth q nIn bpIn bpOut : Int) := by omega
        simp only [hfh_lt, ite_true, decide_eq_true_eq]
        let fh := (min (nOut : Int) ((w : Int) - 1)).toNat
        have hfh_nat : fh < w := by omega
        have hdec : Casper.ComplexConvert.signedDecode w
            (Casper.ComplexConvert.encode w (Casper.ComplexConvert.quantize q (inputInteger .signed nIn bits) drop)) =
            Casper.ComplexConvert.quantize q (inputInteger .signed nIn bits) drop :=
          Casper.ComplexConvert.signedDecode_encode_of_range w hw_pos _ hy_in_w
        change (Casper.ComplexConvert.encode w (Casper.ComplexConvert.quantize q (inputInteger .signed nIn bits) drop) /
            Casper.ComplexConvert.pow2 fh) % Casper.ComplexConvert.pow2 (w - fh) ≠ 0 ↔ _
        rw [signed_high_nonzero_iff w fh _ hw_pos hfh_nat hword_lt, hdec]
        unfold InUnsignedRange
        by_cases hno : nOut ≤ w - 1
        · have hfh_eq : fh = nOut := by omega
          rw [hfh_eq]; omega
        · have hfh_eq : fh = w - 1 := by omega
          rw [hfh_eq]
          unfold Casper.ComplexConvert.InSignedRange at hy_in_w
          have hpow_le := two_pow_le_two_pow (show w - 1 ≤ nOut by omega)
          omega
    | unsigned =>
        have hne : (InputArithmetic.unsigned == InputArithmetic.signed) = false := rfl
        simp only [hne, Bool.false_eq_true, ite_false]
        have hx0 : 0 ≤ inputInteger .unsigned nIn bits := by simp [inputInteger]
        have hxhi : inputInteger .unsigned nIn bits < (Casper.ComplexConvert.pow2 nIn : Int) := by
          simpa [inputInteger] using hbits
        have hy_in_w : InUnsignedRange w
            (Casper.ComplexConvert.quantize q (inputInteger .unsigned nIn bits) drop) := by
          unfold InUnsignedRange
          by_cases hdn : drop ≤ nIn
          · have hb := quantize_bounds_unsigned q (inputInteger .unsigned nIn bits) drop nIn hdn hx0 hxhi
            by_cases heq : drop = nIn
            · have hw1 : w = 1 := by omega
              have h0 : nIn - drop = 0 := by omega
              rw [h0] at hb
              simp [hw1, Casper.ComplexConvert.pow2] at hb ⊢; omega
            · have hw_eq : w = (nIn - drop) + 1 := by omega
              have hpow_w : Casper.ComplexConvert.pow2 w =
                  2 * Casper.ComplexConvert.pow2 (nIn - drop) := by
                rw [hw_eq, Casper.ComplexConvert.pow2, Nat.pow_succ, Nat.mul_comm]; rfl
              have hp := Casper.ComplexConvert.pow2_int_pos (nIn - drop)
              omega
          · have hzero := quantize_zero_unsigned_large_drop q (inputInteger .unsigned nIn bits) drop nIn (by omega) hx0 hxhi
            rw [hzero]; exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos w⟩
        have henc_y : Casper.ComplexConvert.encode w
            (Casper.ComplexConvert.quantize q (inputInteger .unsigned nIn bits) drop) =
            (Casper.ComplexConvert.quantize q (inputInteger .unsigned nIn bits) drop).toNat := by
          unfold Casper.ComplexConvert.encode
          unfold InUnsignedRange at hy_in_w
          rw [Int.emod_eq_of_lt hy_in_w.1 hy_in_w.2]
        by_cases hlt : (nOut : Int) < (unsignedStageWidth q nIn bpIn bpOut : Int)
        · simp only [hlt, ite_true, decide_eq_true_eq]
          have htoNat : (nOut : Int).toNat = nOut := by omega
          change (Casper.ComplexConvert.encode w _ / Casper.ComplexConvert.pow2 (nOut : Int).toNat) %
            Casper.ComplexConvert.pow2 (w - (nOut : Int).toNat) ≠ 0 ↔ _
          rw [htoNat, unsigned_high_nonzero_iff w nOut _ (by omega) hword_lt, henc_y]
          unfold InUnsignedRange at hy_in_w ⊢; omega
        · simp only [hlt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
          unfold InUnsignedRange at hy_in_w ⊢
          have hpow_le := two_pow_le_two_pow (show w ≤ nOut by omega)
          omega
    | boolean =>
        have hne : (InputArithmetic.boolean == InputArithmetic.signed) = false := rfl
        simp only [hne, Bool.false_eq_true, ite_false]
        rcases hbool rfl with ⟨hn1, hbp0⟩
        subst hn1
        have hx0 : 0 ≤ inputInteger .boolean 1 bits := by dsimp [inputInteger]; omega
        have hxhi : inputInteger .boolean 1 bits < (Casper.ComplexConvert.pow2 1 : Int) := by
          dsimp [inputInteger, Casper.ComplexConvert.pow2]; omega
        have hy_in_w : InUnsignedRange w
            (Casper.ComplexConvert.quantize q (inputInteger .boolean 1 bits) drop) := by
          unfold InUnsignedRange
          by_cases hdn : drop ≤ 1
          · have hb := quantize_bounds_unsigned q (inputInteger .boolean 1 bits) drop 1 hdn hx0 hxhi
            have hdrop1 : drop = 1 := by unfold unsignedDropped at hdrop_pos; omega
            have hw1 : w = 1 := by rw [hw_def, hdrop1]; decide
            have h0 : 1 - drop = 0 := by omega
            rw [h0] at hb
            have hp0 : Casper.ComplexConvert.pow2 0 = 1 := rfl
            have hp1 : Casper.ComplexConvert.pow2 1 = 2 := rfl
            rw [hw1, hp1]; rw [hp0] at hb; omega
          · have hzero := quantize_zero_unsigned_large_drop q (inputInteger .boolean 1 bits) drop 1 (by omega) hx0 hxhi
            rw [hzero]; exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos w⟩
        have henc_y : Casper.ComplexConvert.encode w
            (Casper.ComplexConvert.quantize q (inputInteger .boolean 1 bits) drop) =
            (Casper.ComplexConvert.quantize q (inputInteger .boolean 1 bits) drop).toNat := by
          unfold Casper.ComplexConvert.encode
          unfold InUnsignedRange at hy_in_w
          rw [Int.emod_eq_of_lt hy_in_w.1 hy_in_w.2]
        by_cases hlt : (nOut : Int) < (unsignedStageWidth q 1 bpIn bpOut : Int)
        · simp only [hlt, ite_true, decide_eq_true_eq]
          have htoNat : (nOut : Int).toNat = nOut := by omega
          change (Casper.ComplexConvert.encode w _ / Casper.ComplexConvert.pow2 (nOut : Int).toNat) %
            Casper.ComplexConvert.pow2 (w - (nOut : Int).toNat) ≠ 0 ↔ _
          rw [htoNat, unsigned_high_nonzero_iff w nOut _ (by omega) hword_lt, henc_y]
          unfold InUnsignedRange at hy_in_w ⊢; omega
        · simp only [hlt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
          unfold InUnsignedRange at hy_in_w ⊢
          have hpow_le := two_pow_le_two_pow (show w ≤ nOut by omega)
          omega
  · have huses : unsignedUsesRounding q bpIn bpOut = false := by
      unfold unsignedUsesRounding
      cases q <;> simp_all
    have hw_def : unsignedStageWidth q nIn bpIn bpOut = nIn := by
      unfold unsignedStageWidth; simp [huses]
    have hsd : unsignedStageDropped q bpIn bpOut = bpIn - bpOut := by
      unfold unsignedStageDropped unsignedDropped; simp [huses]
    have hword_def : unsignedStageWord arith q nIn bpIn bpOut bits = bits := by
      unfold unsignedStageWord; simp [huses]
    unfold unsignedOverflowFlag
    rw [hw_def, hword_def]
    unfold unsignedFirstHigh
    rw [hw_def, hsd]
    dsimp only
    have hrange_x : ∀ (v : Int),
        InUnsignedRange nOut (Casper.ComplexConvert.requantize q v bpIn bpOut) ↔
          if bpIn ≤ bpOut then
            0 ≤ v ∧ v * (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) <
              (Casper.ComplexConvert.pow2 nOut : Int)
          else
            0 ≤ v ∧ v < (Casper.ComplexConvert.pow2 (nOut + (bpIn - bpOut).toNat) : Int) := by
      intro v
      unfold InUnsignedRange Casper.ComplexConvert.requantize
      by_cases hbp : bpIn ≤ bpOut
      · simp only [hbp, ite_true]
        have hps := Casper.ComplexConvert.pow2_int_pos (bpOut - bpIn).toNat
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases hv : 0 ≤ v
          · exact hv
          · have := int_mul_lt_right (show v < 0 by omega) hps
            rw [Int.zero_mul] at this; omega
        · intro ⟨h1, h2⟩
          have := int_mul_le_right h1 hps
          rw [Int.zero_mul] at this
          exact ⟨this, h2⟩
      · simp only [hbp, ite_false]
        have hq_trunc : q = .truncate := by
          cases q with
          | truncate => rfl
          | roundAway => exact absurd ⟨by unfold unsignedDropped; omega, by decide⟩ hround
          | roundEven => exact absurd ⟨by unfold unsignedDropped; omega, by decide⟩ hround
        subst hq_trunc
        unfold Casper.ComplexConvert.quantize
        dsimp only
        have hd := Casper.ComplexConvert.pow2_int_pos (bpIn - bpOut).toNat
        have hdiv := Casper.ComplexConvert.div_data v
          (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int) hd
        have hpow := int_pow2_add nOut (bpIn - bpOut).toNat
        rw [hpow]
        constructor
        · intro ⟨h1, h2⟩
          have hl := int_mul_le_right h1 hd
          rw [Int.zero_mul] at hl
          have hu := int_mul_le_right (show v / (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int) + 1 ≤
              (Casper.ComplexConvert.pow2 nOut : Int) by omega) hd
          rw [Int.add_mul, Int.one_mul] at hu
          omega
        · intro ⟨h1, h2⟩
          have hl := int_lt_of_mul_lt_right (by rw [Int.zero_mul, Int.add_mul, Int.one_mul]; omega :
              0 * (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int) <
                (v / (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int) + 1) *
                  (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int)) hd
          have hu := int_lt_of_mul_lt_right (by omega :
              (v / (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int)) *
                (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int) <
                (Casper.ComplexConvert.pow2 nOut : Int) *
                  (Casper.ComplexConvert.pow2 (bpIn - bpOut).toNat : Int)) hd
          omega
    rw [hrange_x (inputInteger arith nIn bits)]
    cases arith with
    | signed =>
        simp only [beq_self_eq_true, ite_true]
        have hfh_lt : min (max 0 ((nOut : Int) + (bpIn - bpOut))) ((nIn : Int) - 1) < (nIn : Int) := by
          omega
        simp only [hfh_lt, ite_true, decide_eq_true_eq]
        let fh := (min (max 0 ((nOut : Int) + (bpIn - bpOut))) ((nIn : Int) - 1)).toNat
        have hfh_nat : fh < nIn := by omega
        change (bits / Casper.ComplexConvert.pow2 fh) % Casper.ComplexConvert.pow2 (nIn - fh) ≠ 0 ↔ _
        rw [signed_high_nonzero_iff nIn fh bits hnIn hfh_nat hbits]
        have hx_def : inputInteger .signed nIn bits = Casper.ComplexConvert.signedDecode nIn bits := rfl
        rw [hx_def]
        have hx_range := Casper.ComplexConvert.signedDecode_range nIn hnIn bits hbits
        unfold Casper.ComplexConvert.InSignedRange at hx_range
        by_cases hbp : bpIn ≤ bpOut
        · simp only [hbp, ite_true]
          have hs_eq : ((bpOut - bpIn).toNat : Int) = bpOut - bpIn := Int.toNat_of_nonneg (by omega)
          have hps := Casper.ComplexConvert.pow2_int_pos (bpOut - bpIn).toNat
          by_cases hzero_fh : (nOut : Int) + (bpIn - bpOut) ≤ 0
          · have hfh0 : fh = 0 := by omega
            have hp0 : Casper.ComplexConvert.pow2 0 = 1 := rfl
            rw [hfh0, hp0, Int.natCast_one]
            have hge_pow : (Casper.ComplexConvert.pow2 nOut : Int) ≤
                (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) := by
              have := two_pow_le_two_pow (show nOut ≤ (bpOut - bpIn).toNat by omega); omega
            constructor
            · intro hor ⟨h1, h2⟩
              rcases hor with hneg | hpos
              · omega
              · have hm := int_mul_le_right hpos hps
                rw [Int.one_mul] at hm; omega
            · intro hnot
              by_cases hneg : Casper.ComplexConvert.signedDecode nIn bits < 0
              · exact Or.inl hneg
              · right
                by_cases h1 : (1 : Int) ≤ Casper.ComplexConvert.signedDecode nIn bits
                · exact h1
                · exfalso; apply hnot
                  have hzero : Casper.ComplexConvert.signedDecode nIn bits = 0 := by omega
                  rw [hzero, Int.zero_mul]
                  exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos nOut⟩
          · by_cases hclamp : (nOut : Int) + (bpIn - bpOut) ≤ (nIn : Int) - 1
            · have hfh_eq : fh = nOut - (bpOut - bpIn).toNat := by omega
              rw [hfh_eq]
              have hpow_eq : (Casper.ComplexConvert.pow2 nOut : Int) =
                  (Casper.ComplexConvert.pow2 (nOut - (bpOut - bpIn).toNat) : Int) *
                    (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) :=
                int_pow2_sub_mul nOut (bpOut - bpIn).toNat (by omega)
              rw [hpow_eq]
              constructor
              · intro hor ⟨h1, h2⟩
                rcases hor with hneg | hpos
                · omega
                · have hm := int_mul_le_right hpos hps; omega
              · intro hnot
                by_cases hneg : Casper.ComplexConvert.signedDecode nIn bits < 0
                · exact Or.inl hneg
                · right
                  by_cases hge : (Casper.ComplexConvert.pow2 (nOut - (bpOut - bpIn).toNat) : Int) ≤
                      Casper.ComplexConvert.signedDecode nIn bits
                  · exact hge
                  · exfalso; apply hnot
                    exact ⟨by omega, int_mul_lt_right (by omega) hps⟩
            · have hfh_eq : fh = nIn - 1 := by omega
              rw [hfh_eq]
              have hpow_le : (Casper.ComplexConvert.pow2 (nIn - 1) : Int) *
                  (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) ≤
                  (Casper.ComplexConvert.pow2 nOut : Int) := by
                rw [← int_pow2_add]
                have := two_pow_le_two_pow (show (nIn - 1) + (bpOut - bpIn).toNat ≤ nOut by omega); omega
              constructor
              · intro hor ⟨h1, h2⟩
                rcases hor with hneg | hpos <;> omega
              · intro hnot
                by_cases hneg : Casper.ComplexConvert.signedDecode nIn bits < 0
                · exact Or.inl hneg
                · exfalso; apply hnot
                  have hm := int_mul_lt_right hx_range.2 hps
                  exact ⟨by omega, by omega⟩
        · simp only [hbp, ite_false]
          have hdrop_eq : ((bpIn - bpOut).toNat : Int) = bpIn - bpOut := Int.toNat_of_nonneg (by omega)
          by_cases hclamp : nOut + (bpIn - bpOut).toNat ≤ nIn - 1
          · have hfh_eq : fh = nOut + (bpIn - bpOut).toNat := by omega
            rw [hfh_eq]; omega
          · have hfh_eq : fh = nIn - 1 := by omega
            rw [hfh_eq]
            have hpow_le : (Casper.ComplexConvert.pow2 (nIn - 1) : Int) ≤
                (Casper.ComplexConvert.pow2 (nOut + (bpIn - bpOut).toNat) : Int) := by
              have := two_pow_le_two_pow (show nIn - 1 ≤ nOut + (bpIn - bpOut).toNat by omega); omega
            omega
    | unsigned =>
        have hne : (InputArithmetic.unsigned == InputArithmetic.signed) = false := rfl
        simp only [hne, Bool.false_eq_true, ite_false]
        have hx_eq : inputInteger .unsigned nIn bits = (bits : Int) := rfl
        rw [hx_eq]
        by_cases hbp : bpIn ≤ bpOut
        · simp only [hbp, ite_true]
          have hs_eq : ((bpOut - bpIn).toNat : Int) = bpOut - bpIn := Int.toNat_of_nonneg (by omega)
          have hps := Casper.ComplexConvert.pow2_int_pos (bpOut - bpIn).toNat
          by_cases hzero_fh : (nOut : Int) + (bpIn - bpOut) ≤ 0
          · have hmax0 : max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) = 0 := by omega
            simp only [hmax0, show (0 : Int) < (nIn : Int) by omega, ite_true, decide_eq_true_eq]
            have hto0 : (0 : Int).toNat = 0 := rfl
            have hp0 : Casper.ComplexConvert.pow2 0 = 1 := rfl
            rw [hto0, unsigned_high_nonzero_iff nIn 0 bits hnIn hbits, hp0]
            have hge_pow : (Casper.ComplexConvert.pow2 nOut : Int) ≤
                (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) := by
              have := two_pow_le_two_pow (show nOut ≤ (bpOut - bpIn).toNat by omega); omega
            constructor
            · intro h1 ⟨_, h2⟩
              have hm := int_mul_le_right (show (1 : Int) ≤ (bits : Int) by omega) hps
              rw [Int.one_mul] at hm; omega
            · intro hnot
              by_cases h1 : 1 ≤ bits
              · exact h1
              · exfalso; apply hnot
                have hb0 : bits = 0 := by omega
                rw [hb0, Int.natCast_zero, Int.zero_mul]
                exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos nOut⟩
          · have hmax_eq : max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) =
                ((nOut - (bpOut - bpIn).toNat : Nat) : Int) := by omega
            simp only [hmax_eq]
            by_cases hlt : ((nOut - (bpOut - bpIn).toNat : Nat) : Int) < (nIn : Int)
            · simp only [hlt, ite_true, decide_eq_true_eq]
              have hto : ((nOut - (bpOut - bpIn).toNat : Nat) : Int).toNat =
                  nOut - (bpOut - bpIn).toNat := by omega
              rw [hto, unsigned_high_nonzero_iff nIn (nOut - (bpOut - bpIn).toNat) bits (by omega) hbits]
              have hpow_eq : (Casper.ComplexConvert.pow2 nOut : Int) =
                  (Casper.ComplexConvert.pow2 (nOut - (bpOut - bpIn).toNat) : Int) *
                    (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) :=
                int_pow2_sub_mul nOut (bpOut - bpIn).toNat (by omega)
              rw [hpow_eq]
              constructor
              · intro h1 ⟨_, h2⟩
                have hm := int_mul_le_right
                  (show (Casper.ComplexConvert.pow2 (nOut - (bpOut - bpIn).toNat) : Int) ≤ (bits : Int) by omega) hps
                omega
              · intro hnot
                by_cases hge : Casper.ComplexConvert.pow2 (nOut - (bpOut - bpIn).toNat) ≤ bits
                · exact hge
                · exfalso; apply hnot
                  exact ⟨by omega, int_mul_lt_right (by omega) hps⟩
            · simp only [hlt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
              have hpow_le : (Casper.ComplexConvert.pow2 nIn : Int) *
                  (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) ≤
                  (Casper.ComplexConvert.pow2 nOut : Int) := by
                rw [← int_pow2_add]
                have := two_pow_le_two_pow (show nIn + (bpOut - bpIn).toNat ≤ nOut by omega); omega
              have hm := int_mul_lt_right (show (bits : Int) < (Casper.ComplexConvert.pow2 nIn : Int) by omega) hps
              exact ⟨by omega, by omega⟩
        · simp only [hbp, ite_false]
          have hdrop_eq : ((bpIn - bpOut).toNat : Int) = bpIn - bpOut := Int.toNat_of_nonneg (by omega)
          have hmax_eq : max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) =
              ((nOut + (bpIn - bpOut).toNat : Nat) : Int) := by omega
          simp only [hmax_eq]
          by_cases hlt : ((nOut + (bpIn - bpOut).toNat : Nat) : Int) < (nIn : Int)
          · simp only [hlt, ite_true, decide_eq_true_eq]
            have hto : ((nOut + (bpIn - bpOut).toNat : Nat) : Int).toNat =
                nOut + (bpIn - bpOut).toNat := by omega
            rw [hto, unsigned_high_nonzero_iff nIn (nOut + (bpIn - bpOut).toNat) bits (by omega) hbits]
            omega
          · simp only [hlt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
            have hpow_le := two_pow_le_two_pow (show nIn ≤ nOut + (bpIn - bpOut).toNat by omega)
            omega
    | boolean =>
        have hne : (InputArithmetic.boolean == InputArithmetic.signed) = false := rfl
        simp only [hne, Bool.false_eq_true, ite_false]
        rcases hbool rfl with ⟨hn1, hbp0⟩
        subst hn1
        have hbits2 : bits < 2 := by simpa [Casper.ComplexConvert.pow2] using hbits
        have hx_eq : inputInteger .boolean 1 bits = (bits : Int) := inputInteger_boolean bits hbits2
        rw [hx_eq]
        by_cases hbp : bpIn ≤ bpOut
        · simp only [hbp, ite_true]
          have hs_eq : ((bpOut - bpIn).toNat : Int) = bpOut - bpIn := Int.toNat_of_nonneg (by omega)
          have hps := Casper.ComplexConvert.pow2_int_pos (bpOut - bpIn).toNat
          by_cases hzero_fh : (nOut : Int) + (bpIn - bpOut) ≤ 0
          · have hmax0 : max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) = 0 := by omega
            simp only [hmax0, Int.natCast_one, Int.zero_lt_one, ite_true, decide_eq_true_eq]
            have hto0 : (0 : Int).toNat = 0 := rfl
            have hp0 : Casper.ComplexConvert.pow2 0 = 1 := rfl
            rw [hto0, unsigned_high_nonzero_iff 1 0 bits (by omega) hbits, hp0]
            have hge_pow : (Casper.ComplexConvert.pow2 nOut : Int) ≤
                (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) := by
              have := two_pow_le_two_pow (show nOut ≤ (bpOut - bpIn).toNat by omega); omega
            constructor
            · intro h1 ⟨_, h2⟩
              have hm := int_mul_le_right (show (1 : Int) ≤ (bits : Int) by omega) hps
              rw [Int.one_mul] at hm; omega
            · intro hnot
              by_cases h1 : 1 ≤ bits
              · exact h1
              · exfalso; apply hnot
                have hb0 : bits = 0 := by omega
                rw [hb0, Int.natCast_zero, Int.zero_mul]
                exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos nOut⟩
          · have hnot_lt : ¬ max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) < (1 : Int) := by omega
            simp only [Int.natCast_one, hnot_lt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
            have hpow_le : 2 * (Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat : Int) ≤
                (Casper.ComplexConvert.pow2 nOut : Int) := by
              have h1 := two_pow_le_two_pow (show 1 + (bpOut - bpIn).toNat ≤ nOut by omega)
              have h2 : Casper.ComplexConvert.pow2 (1 + (bpOut - bpIn).toNat) =
                  2 * Casper.ComplexConvert.pow2 (bpOut - bpIn).toNat := by
                rw [pow2_add_nat]; simp [Casper.ComplexConvert.pow2]
              omega
            have hm := int_mul_lt_right (show (bits : Int) < 2 by omega) hps
            exact ⟨by omega, by omega⟩
        · simp only [hbp, ite_false]
          have hdrop_eq : ((bpIn - bpOut).toNat : Int) = bpIn - bpOut := Int.toNat_of_nonneg (by omega)
          have hnot_lt : ¬ max (0 : Int) ((nOut : Int) + (bpIn - bpOut)) < (1 : Int) := by omega
          simp only [Int.natCast_one, hnot_lt, ite_false, Bool.false_eq_true, false_iff, Classical.not_not]
          have hpow_le := two_pow_le_two_pow (show 1 ≤ nOut + (bpIn - bpOut).toNat by omega)
          have hp1 : Casper.ComplexConvert.pow2 1 = 2 := rfl
          rw [hp1] at hpow_le
          omega

theorem unsignedOverflowFlag_contract (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat)
    (hnIn : 0 < nIn) (_hnOut : 0 < nOut)
    (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0)
    (hbits : bits < Casper.ComplexConvert.pow2 nIn) :
    UnsignedOverflowFlagContract arith q nIn nOut bpIn bpOut bits
      (unsignedOverflowFlag arith q nIn nOut bpIn bpOut bits) :=
  unsignedOverflowFlag_contract_any_width arith q nIn nOut bpIn bpOut bits hnIn hbpIn hbool hbits

theorem unsignedOverflowFlag_zero (arith : InputArithmetic) (q : Quant) (nIn nOut : Nat)
    (bpIn bpOut : Int) (hnIn : 0 < nIn) (hnOut : 0 < nOut) (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0) :
    unsignedOverflowFlag arith q nIn nOut bpIn bpOut 0 = false := by
  have hc := unsignedOverflowFlag_contract arith q nIn nOut bpIn bpOut 0 hnIn hnOut hbpIn hbool
    (Casper.ComplexConvert.pow2_pos nIn)
  have hzero : InUnsignedRange nOut
      (Casper.ComplexConvert.requantize q (inputInteger arith nIn 0) bpIn bpOut) := by
    rw [inputInteger_zero, Casper.ComplexConvert.requantize_zero]
    exact ⟨by omega, Casper.ComplexConvert.pow2_int_pos nOut⟩
  cases hf : unsignedOverflowFlag arith q nIn nOut bpIn bpOut 0
  · rfl
  · exact False.elim ((hc.mp hf) hzero)

/-- Only a signed source can use the signed high-field test. For nonnegative
inputs the sign position is already out of range, including one-bit targets. -/
def laneOverflowFlag (outputSigned : Bool) (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat) : Bool :=
  if outputSigned then
    if arith = .signed then signedOverflowFlag q nIn nOut bpIn bpOut bits
    else unsignedOverflowFlag arith q nIn (nOut - 1) bpIn bpOut bits
  else unsignedOverflowFlag arith q nIn nOut bpIn bpOut bits

def LaneOverflowFlagContract (outputSigned : Bool) (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat) (flag : Bool) : Prop :=
  if outputSigned then
    flag = true ↔ ¬ Casper.ComplexConvert.InSignedRange nOut
      (Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut)
  else UnsignedOverflowFlagContract arith q nIn nOut bpIn bpOut bits flag

theorem nonnegative_signed_flag_iff (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat)
    (ha : arith ≠ .signed) (hnIn : 0 < nIn) (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0)
    (hbits : bits < Casper.ComplexConvert.pow2 nIn) :
    laneOverflowFlag true arith q nIn nOut bpIn bpOut bits = true ↔
      ¬ Casper.ComplexConvert.InSignedRange nOut
        (Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut) := by
  have h := unsignedOverflowFlag_contract_any_width arith q nIn (nOut-1) bpIn bpOut
    bits hnIn hbpIn hbool hbits
  have hx : 0 ≤ inputInteger arith nIn bits ∧
      inputInteger arith nIn bits < (Casper.ComplexConvert.pow2 nIn : Int) := by
    cases arith <;> simp [inputInteger] at * <;> omega
  have hq : 0 ≤ Casper.ComplexConvert.requantize q (inputInteger arith nIn bits) bpIn bpOut := by
    unfold Casper.ComplexConvert.requantize
    split
    · exact Int.mul_nonneg hx.1 (Int.natCast_nonneg _)
    · let d := (bpIn - bpOut).toNat
      have hpow := two_pow_le_two_pow (Nat.le_add_right nIn d)
      exact (quantize_bounds_unsigned q _ d (nIn+d) (by omega) hx.1 (by omega)).1
  simp only [laneOverflowFlag, ha, ↓reduceIte]
  unfold UnsignedOverflowFlagContract at h
  rw [h]
  unfold InUnsignedRange Casper.ComplexConvert.InSignedRange
  omega

theorem laneOverflowFlag_contract (outputSigned : Bool) (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int) (bits : Nat)
    (hnIn : 0 < nIn) (hnOut : 0 < nOut)
    (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0)
    (hbits : bits < Casper.ComplexConvert.pow2 nIn) :
    LaneOverflowFlagContract outputSigned arith q nIn nOut bpIn bpOut bits
      (laneOverflowFlag outputSigned arith q nIn nOut bpIn bpOut bits) := by
  cases outputSigned with
  | true =>
      by_cases ha : arith = .signed
      · subst arith
        exact signedOverflowFlag_contract q nIn nOut bpIn bpOut bits hnIn hnOut hbits
      · exact nonnegative_signed_flag_iff arith q nIn nOut bpIn bpOut bits ha hnIn hbpIn hbool hbits
  | false =>
      exact unsignedOverflowFlag_contract arith q nIn nOut bpIn bpOut bits hnIn hnOut
        hbpIn hbool hbits

theorem laneOverflowFlag_zero (outputSigned : Bool) (arith : InputArithmetic) (q : Quant)
    (nIn nOut : Nat) (bpIn bpOut : Int)
    (hnIn : 0 < nIn) (hnOut : 0 < nOut)
    (hbpIn : bpIn ≤ (nIn : Int))
    (hbool : arith = .boolean → nIn = 1 ∧ bpIn = 0) :
    laneOverflowFlag outputSigned arith q nIn nOut bpIn bpOut 0 = false := by
  cases outputSigned with
  | true =>
      have h := laneOverflowFlag_contract true arith q nIn nOut bpIn bpOut 0 hnIn hnOut
        hbpIn hbool (Casper.ComplexConvert.pow2_pos _)
      simp only [LaneOverflowFlagContract, ↓reduceIte, inputInteger_zero,
        Casper.ComplexConvert.requantize_zero, Casper.ComplexConvert.InSignedRange] at h
      have hp := Casper.ComplexConvert.pow2_int_pos (nOut - 1)
      cases hv : laneOverflowFlag true arith q nIn nOut bpIn bpOut 0 <;> simp [hv] at * <;> omega
  | false =>
      exact unsignedOverflowFlag_zero arith q nIn nOut bpIn bpOut hnIn hnOut hbpIn hbool

/-- Total bit count of ordered `(width, value)` fields. -/
def packedWidth : List (Nat × Nat) → Nat
  | [] => 0
  | (width, _) :: rest => width + packedWidth rest

/-- `bus_create` order: port one is the most significant field. -/
def packWords : List (Nat × Nat) → Nat
  | [] => 0
  | (_, value) :: rest => value * Casper.ComplexConvert.pow2 (packedWidth rest) + packWords rest

def WordsValid : List (Nat × Nat) → Prop
  | [] => True
  | (width, value) :: rest => value < Casper.ComplexConvert.pow2 width ∧ WordsValid rest

theorem packWords_bound (words : List (Nat × Nat)) (hw : WordsValid words) :
    packWords words < Casper.ComplexConvert.pow2 (packedWidth words) := by
  induction words with
  | nil => simp [packWords, packedWidth, Casper.ComplexConvert.pow2]
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      have hv := hw.1
      have ht := ih hw.2
      have hm := Nat.mul_le_mul_right (Casper.ComplexConvert.pow2 (packedWidth rest))
        (Nat.succ_le_of_lt hv)
      have hp : Casper.ComplexConvert.pow2 (width + packedWidth rest) =
          Casper.ComplexConvert.pow2 width * Casper.ComplexConvert.pow2 (packedWidth rest) :=
        Nat.pow_add _ _ _
      simp only [Nat.succ_mul] at hm
      simp only [packWords, packedWidth]
      rw [hp]
      omega

theorem packWords_head (width value : Nat) (rest : List (Nat × Nat))
    (hr : WordsValid rest) :
    packWords ((width, value) :: rest) / Casper.ComplexConvert.pow2 (packedWidth rest) = value := by
  change (value * Casper.ComplexConvert.pow2 (packedWidth rest) + packWords rest) /
    Casper.ComplexConvert.pow2 (packedWidth rest) = value
  rw [Nat.mul_comm value (Casper.ComplexConvert.pow2 (packedWidth rest)),
    Nat.mul_add_div (Casper.ComplexConvert.pow2_pos _)]
  simp [Nat.div_eq_of_lt (packWords_bound rest hr)]

theorem packWords_tail (width value : Nat) (rest : List (Nat × Nat))
    (hr : WordsValid rest) :
    packWords ((width, value) :: rest) % Casper.ComplexConvert.pow2 (packedWidth rest) =
      packWords rest := by
  simp [packWords, Nat.add_mod, Nat.mod_eq_of_lt (packWords_bound rest hr)]

def unpackWords : List Nat → Nat → List Nat
  | [], _ => []
  | width :: rest, bits =>
      (bits / Casper.ComplexConvert.pow2 rest.sum % Casper.ComplexConvert.pow2 width) ::
        unpackWords rest (bits % Casper.ComplexConvert.pow2 rest.sum)

theorem packedWidth_eq_sum (words : List (Nat × Nat)) :
    packedWidth words = (words.map Prod.fst).sum := by
  induction words with
  | nil => rfl
  | cons field rest ih => simp [packedWidth, ih]

theorem unpackWords_packWords (words : List (Nat × Nat)) (hw : WordsValid words) :
    unpackWords (words.map Prod.fst) (packWords words) = words.map Prod.snd := by
  induction words with
  | nil => rfl
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      simp only [List.map_cons, unpackWords]
      rw [← packedWidth_eq_sum rest, packWords_head width value rest hw.2,
        packWords_tail width value rest hw.2, Nat.mod_eq_of_lt hw.1]
      exact congrArg (List.cons value) (ih hw.2)

theorem packWords_single (width value : Nat) : packWords [(width, value)] = value := by
  simp [packWords, packedWidth, Casper.ComplexConvert.pow2]

theorem packedWidth_take_add_le (words : List (Nat × Nat)) (k : Nat)
    (hk : k < words.length) :
    packedWidth (words.take k) + (words[k]'hk).1 ≤ packedWidth words := by
  induction words generalizing k with
  | nil => simp at hk
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      cases k with
      | zero =>
          simp only [List.take_zero, List.getElem_cons_zero, packedWidth]
          omega
      | succ j =>
          have hj : j < rest.length := by simpa using hk
          have h := ih j hj
          simp only [List.take_succ_cons, List.getElem_cons_succ, packedWidth]
          omega

theorem shifted_slice (word tail low shift width : Nat) (hl : low < 2 ^ tail) :
    (word * 2 ^ tail + low) / 2 ^ (shift + tail) % 2 ^ width =
      word / 2 ^ shift % 2 ^ width := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ shift) (2 ^ tail), ← Nat.div_div_eq_div_mul,
    Nat.mul_comm word (2 ^ tail), Nat.mul_add_div (Nat.two_pow_pos tail),
    Nat.div_eq_of_lt hl, Nat.add_zero]

theorem packWords_slice (words : List (Nat × Nat)) (hw : WordsValid words) (k : Nat)
    (hk : k < words.length) :
    packWords words /
        2 ^ (packedWidth words - packedWidth (words.take k) - (words[k]'hk).1) %
      2 ^ (words[k]'hk).1 = (words[k]'hk).2 := by
  induction words generalizing k with
  | nil => simp at hk
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      have hr : packWords rest < 2 ^ packedWidth rest := packWords_bound rest hw.2
      cases k with
      | zero =>
          simp only [List.take_zero, List.getElem_cons_zero, packedWidth, packWords,
            Casper.ComplexConvert.pow2]
          have he : width + packedWidth rest - 0 - width = packedWidth rest := by omega
          rw [he, Nat.mul_comm value, Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hr, Nat.add_zero]
          exact Nat.mod_eq_of_lt hw.1
      | succ j =>
          have hj : j < rest.length := by simpa using hk
          have hle := packedWidth_take_add_le rest j hj
          have ih' := ih hw.2 j hj
          simp only [List.take_succ_cons, List.getElem_cons_succ, packedWidth, packWords,
            Casper.ComplexConvert.pow2]
          have he : width + packedWidth rest - (width + packedWidth (rest.take j)) - (rest[j]'hj).1 =
              packedWidth rest - packedWidth (rest.take j) - (rest[j]'hj).1 := by omega
          rw [he]
          generalize hs : packedWidth rest - packedWidth (rest.take j) - (rest[j]'hj).1 = shift
            at ih' ⊢
          have hR : packedWidth rest = shift + ((rest[j]'hj).1 + packedWidth (rest.take j)) := by
            omega
          have hm : value * 2 ^ packedWidth rest + packWords rest =
              packWords rest + (value * 2 ^ packedWidth (rest.take j) * 2 ^ (rest[j]'hj).1) *
                2 ^ shift := by
            rw [hR, Nat.pow_add, Nat.pow_add]
            ac_rfl
          rw [hm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift),
            Nat.add_mul_mod_self_right, ih']

/-- Asymmetric payloads expose a reversed lane order. -/
theorem packing_order_witness :
    packWords [(3, 5), (2, 1)] = 21 ∧
    unpackWords [3, 2] 21 = [5, 1] ∧
    packWords [(2, 1), (3, 5)] = 13 := by decide

/-- The same raw word has different signed/unsigned values and conversions. -/
theorem input_signedness_witness :
    inputInteger .signed 4 8 = -8 ∧ inputInteger .unsigned 4 8 = 8 ∧
    conversion .truncate .wrap 5 0 0 (inputInteger .signed 4 8) = some 24 ∧
    conversion .truncate .wrap 5 0 0 (inputInteger .unsigned 4 8) = some 8 := by decide

/-- Unsigned output conversion (`CASPER-083` fix) differs from signed conversion. -/
theorem unsigned_output_conversion_witness :
    laneConversion false .truncate .saturate 4 0 0 (-3) = some 0 ∧
    laneConversion false .truncate .saturate 4 0 0 12 = some 12 ∧
    laneConversion true .truncate .saturate 4 0 0 12 = some 7 ∧
    laneConversion false .truncate .error 4 0 0 (-1) = none ∧
    laneConversion false .truncate .error 4 0 0 15 = some 15 ∧
    laneConversion false .truncate .wrap 4 0 0 (-1) = some 15 := by decide

theorem quantizer_ties_witness :
    conversion .truncate .wrap 4 1 0 (-1) = some 15 ∧
    conversion .roundAway .wrap 4 1 0 (-1) = some 15 ∧
    conversion .roundEven .wrap 4 1 0 (-1) = some 0 ∧
    conversion .roundAway .wrap 4 1 0 1 = some 1 ∧
    conversion .roundEven .wrap 4 1 0 1 = some 0 := by decide

theorem overflow_modes_witness :
    conversion .truncate .wrap 3 0 0 4 = some 4 ∧
    conversion .truncate .saturate 3 0 0 4 = some 3 ∧
    conversion .truncate .error 3 0 0 4 = none ∧
    conversion .truncate .error 3 0 0 (-4) = some 4 := by decide

/-- Positive `CASPER-008` and `CASPER-212` contract witness: rounding-induced
overflow on `7/4 = 1.75` (`Fix_4_2 -> Fix_3_1`) is now flagged under `roundAway`
and not under `truncate`; rounding back into range (`-9/2 = -4.5` under `roundEven`
-> `-4`) is not falsely flagged; and all-fractional `shift >= bit_width_o`
(`Fix_4_0 -> Fix_2_2`) flags nonzero inputs without slicing below bit zero. -/
theorem rounding_overflow_now_flagged :
    signedOverflowFlag .roundAway 4 3 2 1 7 = true ∧
    signedOverflowFlag .truncate 4 3 2 1 7 = false ∧
    signedOverflowFlag .roundEven 5 3 1 0 23 = false ∧
    signedOverflowFlag .roundAway 5 3 1 0 23 = true ∧
    signedOverflowFlag .truncate 4 2 0 2 0 = false ∧
    signedOverflowFlag .truncate 4 2 0 2 1 = true ∧
    signedOverflowFlag .truncate 4 2 0 2 15 = true := by decide

/-- Positive `CASPER-083` + `CASPER-008` witness for `unsigned_overflow`:
negative signed inputs flag overflow unless rounded to zero, unsigned rounding
carries flag overflow, and in-range inputs do not. -/
theorem unsigned_overflow_witness :
    unsignedOverflowFlag .signed .truncate 4 3 0 0 15 = true ∧
    unsignedOverflowFlag .signed .roundAway 4 3 1 0 15 = true ∧
    unsignedOverflowFlag .signed .roundEven 4 3 1 0 15 = false ∧
    unsignedOverflowFlag .unsigned .roundAway 2 1 1 0 3 = true ∧
    unsignedOverflowFlag .unsigned .truncate 2 1 1 0 3 = false ∧
    unsignedOverflowFlag .unsigned .truncate 4 3 0 2 1 = false ∧
    unsignedOverflowFlag .unsigned .truncate 4 3 0 2 2 = true := by decide

theorem width_one_witness :
    conversion .truncate .saturate 1 0 0 9 = some 0 ∧
    conversion .truncate .saturate 1 0 0 (-9) = some 1 ∧
    conversion .truncate .error 1 0 0 (-1) = some 1 ∧
    conversion .truncate .error 1 0 0 1 = none := by decide

/-- Assemble all lane results without dropping a failed conversion.  The
failure of any lane makes the data bus an evaluation failure. -/
def gatherFields : List (Nat × Option Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (_, none) :: _ => none
  | (width, some value) :: rest =>
      (gatherFields rest).map (fun words => (width, value) :: words)

theorem gatherFields_map_some (words : List (Nat × Nat)) :
    gatherFields (words.map (fun field => (field.1, some field.2))) = some words := by
  induction words with
  | nil => rfl
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      simp [gatherFields, ih]

theorem gatherFields_some (fields : List (Nat × Option Nat)) (words : List (Nat × Nat))
    (hg : gatherFields fields = some words) :
    fields = words.map (fun field => (field.1, some field.2)) := by
  induction fields generalizing words with
  | nil =>
      have he : ([] : List (Nat × Nat)) = words := Option.some.inj hg
      subst words
      rfl
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      cases value with
      | none => simp [gatherFields] at hg
      | some value =>
          cases ht : gatherFields rest with
          | none => simp [gatherFields, ht] at hg
          | some tail =>
              have he : (width, value) :: tail = words := by
                simpa [gatherFields, ht] using hg
              subst words
              simp [ih tail ht]

theorem gatherFields_some_iff (fields : List (Nat × Option Nat)) (words : List (Nat × Nat)) :
    gatherFields fields = some words ↔
      fields = words.map (fun field => (field.1, some field.2)) := by
  constructor
  · exact gatherFields_some fields words
  · intro he
    rw [he]
    exact gatherFields_map_some words

theorem gatherFields_none_iff (fields : List (Nat × Option Nat)) :
    gatherFields fields = none ↔ ∃ width, (width, none) ∈ fields := by
  induction fields with
  | nil => simp [gatherFields]
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      cases value with
      | none => simp [gatherFields]
      | some value => simp [gatherFields, ih]

def PresentFieldsValid (fields : List (Nat × Option Nat)) : Prop :=
  ∀ width value, (width, some value) ∈ fields →
    value < Casper.ComplexConvert.pow2 width

theorem wordsValid_of_forall (words : List (Nat × Nat))
    (hw : ∀ field ∈ words, field.2 < Casper.ComplexConvert.pow2 field.1) :
    WordsValid words := by
  induction words with
  | nil => trivial
  | cons field rest ih =>
      rcases field with ⟨width, value⟩
      refine ⟨hw (width, value) (by simp), ih ?_⟩
      intro tailField ht
      exact hw tailField (List.mem_cons_of_mem _ ht)

theorem gatherFields_valid (fields : List (Nat × Option Nat)) (words : List (Nat × Nat))
    (hv : PresentFieldsValid fields) (hg : gatherFields fields = some words) :
    WordsValid words := by
  apply wordsValid_of_forall words
  intro field hm
  rcases field with ⟨width, value⟩
  apply hv width value
  rw [gatherFields_some fields words hg]
  exact List.mem_map.mpr ⟨(width, value), hm, rfl⟩

theorem gatherFields_pack_bound (fields : List (Nat × Option Nat)) (words : List (Nat × Nat))
    (hv : PresentFieldsValid fields) (hg : gatherFields fields = some words) :
    packWords words < Casper.ComplexConvert.pow2 (packedWidth words) :=
  packWords_bound words (gatherFields_valid fields words hv hg)

theorem gatherFields_widths (fields : List (Nat × Option Nat)) (words : List (Nat × Nat))
    (hg : gatherFields fields = some words) :
    words.map Prod.fst = fields.map Prod.fst := by
  rw [gatherFields_some fields words hg]
  simp [List.map_map]

theorem gatherFields_length (fields : List (Nat × Option Nat)) (words : List (Nat × Nat))
    (hg : gatherFields fields = some words) : words.length = fields.length := by
  rw [gatherFields_some fields words hg]
  simp

theorem gatherFields_all_some_map {α : Type} (items : List α)
    (width value : α → Nat) :
    gatherFields (items.map (fun a => (width a, some (value a)))) =
      some (items.map (fun a => (width a, value a))) := by
  simpa [List.map_map, Function.comp_def] using
    gatherFields_map_some (items.map (fun a => (width a, value a)))

theorem gatherFields_error_witness :
    gatherFields [(4, some 7), (3, none), (2, some 1)] = none ∧
    gatherFields [(4, some 7), (3, some 4), (2, some 1)] =
      some [(4, 7), (3, 4), (2, 1)] := by decide

end Casper.BusConvertFamily
