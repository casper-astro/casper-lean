import Std

/-!
# Exact arithmetic for `casper_library_misc/complex_convert`

This module uses integer arithmetic only.  Binary points are arbitrary integers;
the vendor-supported subdomain is selected by the family configuration layer.
The executable quantizer is proved against inequalities and tie rules, and the
executable overflow operator against signed range and congruence/clamping rules.
No specification below calls the corresponding executable conversion function.
-/

namespace Casper.ComplexConvert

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

/-- An unsigned word's modulus. -/
def pow2 (n : Nat) : Nat := 2 ^ n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  exact Nat.two_pow_pos n

theorem pow2_int_pos (n : Nat) : 0 < (pow2 n : Int) := by
  have := pow2_pos n
  omega

theorem pow2_double (n : Nat) (hn : 0 < n) :
    pow2 n = 2 * pow2 (n - 1) := by
  have h := Nat.two_pow_pred_mul_two hn
  simpa only [pow2, Nat.mul_comm] using h.symm

/-- Euclidean quotient/remainder implementation of the three mask modes.
`roundAway` is nearest with midpoints away from zero, not directed rounding. -/
def quantize (mode : Quant) (x : Int) (drop : Nat) : Int :=
  let d : Int := pow2 drop
  let q := x / d
  let r := x % d
  match mode with
  | .truncate => q
  | .roundAway =>
      if 2 * r < d then q
      else if d < 2 * r then q + 1
      else if x < 0 then q else q + 1
  | .roundEven =>
      if 2 * r < d then q
      else if d < 2 * r then q + 1
      else if q % 2 = 0 then q else q + 1

/-- Exact binary-point change in integer output units. -/
def requantize (mode : Quant) (x bpIn bpOut : Int) : Int :=
  if bpIn ≤ bpOut then x * (pow2 (bpOut - bpIn).toNat : Int)
  else quantize mode x (bpIn - bpOut).toNat

/-- Low `n` bits, normalized as a natural number. -/
def encode (n : Nat) (x : Int) : Nat := (x % (pow2 n : Int)).toNat

/-- Signed two's-complement interpretation of an already normalized word.
Principal bounds and inversion theorems require positive width. -/
def signedDecode (n bits : Nat) : Int :=
  if bits < pow2 (n - 1) then (bits : Int)
  else (bits : Int) - (pow2 n : Int)

/-- Internal payload. Flagged events have a zero placeholder, discarded
by the checked output. No hardware word on error is specified. -/
def fit (mode : Overflow) (n : Nat) (x : Int) : Int :=
  match mode with
  | .flagError => if -(pow2 (n - 1) : Int) ≤ x ∧ x < (pow2 (n - 1) : Int) then x else 0
  | .wrap => signedDecode n (encode n x)
  | .saturate =>
      let h : Int := pow2 (n - 1)
      if x < -h then -h
      else if h ≤ x then h - 1
      else x

/-- One signed component's executable conversion, including its final bits. -/
def convertBits (q : Quant) (o : Overflow) (nOut : Nat)
    (bpIn bpOut inputInt : Int) : Nat :=
  encode nOut (fit o nOut (requantize q inputInt bpIn bpOut))

/-- Mathematical floor characterization, independent of the quantizer. -/
def FloorContract (x d y : Int) : Prop := y * d ≤ x ∧ x < (y + 1) * d

/-- Twice the signed error lies in `[-d,d]`: absolute error at most half
one output LSB when the input numerator has denominator `d`. -/
def HalfLsbContract (x d y : Int) : Prop :=
  -d ≤ 2 * (y * d - x) ∧ 2 * (y * d - x) ≤ d

/-- At exact midpoints, the selected value lies on the side away from zero. -/
def AwayTieContract (x d y : Int) : Prop :=
  2 * (x % d) = d →
    (x < 0 → y * d ≤ x) ∧ (0 ≤ x → x ≤ y * d)

/-- At exact midpoints, the output integer is even. -/
def EvenTieContract (x d y : Int) : Prop :=
  2 * (x % d) = d → y % 2 = 0

/-- Independent rounding contract for every public quantization mode. -/
def RoundingContract (mode : Quant) (x d y : Int) : Prop :=
  match mode with
  | .truncate => FloorContract x d y
  | .roundAway => HalfLsbContract x d y ∧ AwayTieContract x d y
  | .roundEven => HalfLsbContract x d y ∧ EvenTieContract x d y

/-- Independent exact rescaling or quantified rounding specification. -/
def ScaleContract (mode : Quant) (x bpIn bpOut y : Int) : Prop :=
  if bpIn ≤ bpOut then y = x * (pow2 (bpOut - bpIn).toNat : Int)
  else RoundingContract mode x (pow2 (bpIn - bpOut).toNat : Int) y

/-- Signed representable integer interval, including the negative endpoint. -/
def InSignedRange (n : Nat) (x : Int) : Prop :=
  -(pow2 (n - 1) : Int) ≤ x ∧ x < (pow2 (n - 1) : Int)

/-- Independent signed overflow contract. Wrapping is characterized by range
and congruence; saturation by its three disjoint input regions. -/
def OverflowContract (mode : Overflow) (n : Nat) (x y : Int) : Prop :=
  InSignedRange n y ∧
    match mode with
    | .flagError => (InSignedRange n x → y = x) ∧ (¬ InSignedRange n x → y = 0)
    | .wrap => y % (pow2 n : Int) = x % (pow2 n : Int)
    | .saturate =>
        (x < -(pow2 (n - 1) : Int) → y = -(pow2 (n - 1) : Int)) ∧
        ((pow2 (n - 1) : Int) ≤ x → y = (pow2 (n - 1) : Int) - 1) ∧
        (InSignedRange n x → y = x)

/-- Public independent scalar contract. The two existential integers expose
the separately specified rescaling and overflow stages. -/
def ScalarContract (q : Quant) (o : Overflow) (nOut : Nat)
    (bpIn bpOut inputInt : Int) (outBits : Nat) : Prop :=
  ∃ scaled fitted : Int,
    ScaleContract q inputInt bpIn bpOut scaled ∧
    OverflowContract o nOut scaled fitted ∧
    outBits = encode nOut fitted ∧ outBits < pow2 nOut

theorem div_data (x d : Int) (hd : 0 < d) :
    0 ≤ x % d ∧ x % d < d ∧ x / d * d + x % d = x := by
  refine ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hd, ?_⟩
  simpa only [Int.mul_comm] using Int.mul_ediv_add_emod x d

theorem quantize_truncate_floor (x : Int) (drop : Nat) :
    FloorContract x (pow2 drop : Int) (quantize .truncate x drop) := by
  have h := div_data x (pow2 drop : Int) (pow2_int_pos drop)
  simp only [FloorContract, quantize, Int.add_mul, Int.one_mul]
  omega

theorem quantize_roundAway_error (x : Int) (drop : Nat) :
    HalfLsbContract x (pow2 drop : Int) (quantize .roundAway x drop) := by
  have h := div_data x (pow2 drop : Int) (pow2_int_pos drop)
  simp only [HalfLsbContract, quantize]
  split <;> (try split) <;> (try split) <;>
    (try simp only [Int.add_mul, Int.one_mul]) <;> omega

theorem quantize_roundEven_error (x : Int) (drop : Nat) :
    HalfLsbContract x (pow2 drop : Int) (quantize .roundEven x drop) := by
  have h := div_data x (pow2 drop : Int) (pow2_int_pos drop)
  simp only [HalfLsbContract, quantize]
  split <;> (try split) <;> (try split) <;>
    (try simp only [Int.add_mul, Int.one_mul]) <;> omega

theorem quantize_roundAway_ties (x : Int) (drop : Nat) :
    AwayTieContract x (pow2 drop : Int) (quantize .roundAway x drop) := by
  have h := div_data x (pow2 drop : Int) (pow2_int_pos drop)
  intro ht
  have hl : ¬ 2 * (x % (pow2 drop : Int)) < (pow2 drop : Int) := by omega
  have hu : ¬ (pow2 drop : Int) < 2 * (x % (pow2 drop : Int)) := by omega
  simp only [quantize, ite_eq_right hl, ite_eq_right hu]
  split <;> (try simp only [Int.add_mul, Int.one_mul]) <;> omega

theorem quantize_roundEven_ties (x : Int) (drop : Nat) :
    EvenTieContract x (pow2 drop : Int) (quantize .roundEven x drop) := by
  intro ht
  have hl : ¬ 2 * (x % (pow2 drop : Int)) < (pow2 drop : Int) := by omega
  have hu : ¬ (pow2 drop : Int) < 2 * (x % (pow2 drop : Int)) := by omega
  simp only [quantize, ite_eq_right hl, ite_eq_right hu]
  split <;> omega

/-- All signed inputs and all bit-drop counts, partitioned over all three modes. -/
theorem quantize_contract (q : Quant) (x : Int) (drop : Nat) :
    RoundingContract q x (pow2 drop : Int) (quantize q x drop) := by
  cases q with
  | truncate => exact quantize_truncate_floor x drop
  | roundAway => exact ⟨quantize_roundAway_error x drop, quantize_roundAway_ties x drop⟩
  | roundEven => exact ⟨quantize_roundEven_error x drop, quantize_roundEven_ties x drop⟩

@[simp] theorem quantize_zero_drop (q : Quant) (x : Int) : quantize q x 0 = x := by
  cases q <;> simp [quantize, pow2]

@[simp] theorem quantize_zero (q : Quant) (drop : Nat) : quantize q 0 drop = 0 := by
  have hn : pow2 drop ≠ 0 := by have := pow2_pos drop; omega
  cases q <;> simp [quantize, hn]

theorem requantize_exact_upscale (q : Quant) (x bpIn bpOut : Int)
    (h : bpIn ≤ bpOut) :
    requantize q x bpIn bpOut = x * (pow2 (bpOut - bpIn).toNat : Int) := by
  simp [requantize, h]

theorem requantize_contract (q : Quant) (x bpIn bpOut : Int) :
    ScaleContract q x bpIn bpOut (requantize q x bpIn bpOut) := by
  by_cases h : bpIn ≤ bpOut
  · simp [ScaleContract, requantize, h]
  · simpa only [ScaleContract, requantize, ite_eq_right h] using
      quantize_contract q x (bpIn - bpOut).toNat

@[simp] theorem requantize_zero (q : Quant) (bpIn bpOut : Int) :
    requantize q 0 bpIn bpOut = 0 := by
  unfold requantize
  split <;> simp

@[simp] theorem requantize_same_point (q : Quant) (x bp : Int) :
    requantize q x bp bp = x := by
  simp [requantize, pow2]

theorem encode_cast (n : Nat) (x : Int) :
    (encode n x : Int) = x % (pow2 n : Int) := by
  have hp := pow2_int_pos n
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem encode_lt (n : Nat) (x : Int) : encode n x < pow2 n := by
  have hc := encode_cast n x
  have hl := Int.emod_lt_of_pos x (pow2_int_pos n)
  omega

@[simp] theorem encode_zero (n : Nat) : encode n 0 = 0 := by
  simp [encode]

theorem signedDecode_range (n : Nat) (hn : 0 < n) (bits : Nat)
    (hb : bits < pow2 n) : InSignedRange n (signedDecode n bits) := by
  have hp := pow2_pos (n - 1)
  have hd := pow2_double n hn
  unfold InSignedRange signedDecode
  split <;> omega

theorem signedDecode_mod (n bits : Nat) :
    signedDecode n bits % (pow2 n : Int) = (bits : Int) % (pow2 n : Int) := by
  unfold signedDecode
  split
  · rfl
  · exact Int.sub_emod_right (bits : Int) (pow2 n : Int)

@[simp] theorem signedDecode_zero (n : Nat) : signedDecode n 0 = 0 := by
  simp [signedDecode, pow2_pos]

theorem signedDecode_encode_of_range (n : Nat) (hn : 0 < n) (x : Int)
    (hx : InSignedRange n x) : signedDecode n (encode n x) = x := by
  have hp := pow2_pos (n - 1)
  have hd := pow2_double n hn
  have hc := encode_cast n x
  unfold InSignedRange at hx
  unfold signedDecode
  by_cases hnonneg : 0 ≤ x
  · have hm : x % (pow2 n : Int) = x :=
      Int.emod_eq_of_lt hnonneg (by omega)
    rw [hm] at hc
    have hs : encode n x < pow2 (n - 1) := by omega
    simp only [ite_eq_left hs]
    exact hc
  · have hm : x % (pow2 n : Int) = x + (pow2 n : Int) := by
      have hnorm : (x + (pow2 n : Int)) % (pow2 n : Int) =
          x + (pow2 n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      simpa only [Int.add_emod_right] using hnorm
    rw [hm] at hc
    have hs : ¬ encode n x < pow2 (n - 1) := by omega
    simp only [ite_eq_right hs]
    omega

theorem fit_wrap_mod (n : Nat) (x : Int) :
    fit .wrap n x % (pow2 n : Int) = x % (pow2 n : Int) := by
  simp only [fit, signedDecode_mod, encode_cast, Int.emod_emod]

theorem fit_saturate_range (n : Nat) (x : Int) :
    InSignedRange n (fit .saturate n x) := by
  have hp := pow2_int_pos (n - 1)
  simp only [InSignedRange, fit]
  split <;> (try split) <;> omega

theorem fit_saturate_no_overflow (n : Nat) (x : Int) (hx : InSignedRange n x) :
    fit .saturate n x = x := by
  unfold InSignedRange at hx
  simp only [fit]
  split <;> (try split) <;> omega

theorem fit_no_overflow (o : Overflow) (n : Nat) (hn : 0 < n) (x : Int)
    (hx : InSignedRange n x) : fit o n x = x := by
  cases o with
  | flagError => exact ite_eq_left hx
  | wrap => exact signedDecode_encode_of_range n hn x hx
  | saturate => exact fit_saturate_no_overflow n x hx

theorem fit_contract (o : Overflow) (n : Nat) (hn : 0 < n) (x : Int) :
    OverflowContract o n x (fit o n x) := by
  cases o with
  | flagError =>
      have hp := pow2_int_pos (n - 1)
      simp only [OverflowContract, InSignedRange, fit]
      split <;> omega
  | wrap => exact ⟨signedDecode_range n hn (encode n x) (encode_lt n x),
      fit_wrap_mod n x⟩
  | saturate =>
      refine ⟨fit_saturate_range n x, ?_, ?_, fit_saturate_no_overflow n x⟩
      · intro h
        simp [fit, h]
      · intro h
        have hp := pow2_int_pos (n - 1)
        have hlow : ¬ x < -(pow2 (n - 1) : Int) := by omega
        simp [fit, hlow, h]

theorem fit_range (o : Overflow) (n : Nat) (hn : 0 < n) (x : Int) :
    InSignedRange n (fit o n x) := (fit_contract o n hn x).1

@[simp] theorem fit_zero (o : Overflow) (n : Nat) : fit o n 0 = 0 := by
  have hp := pow2_int_pos (n - 1)
  cases o with
  | flagError => simp only [fit]; split <;> rfl
  | wrap => simp [fit]
  | saturate =>
      simp only [fit]
      split <;> (try split) <;> omega

theorem convertBits_lt (q : Quant) (o : Overflow) (nOut : Nat)
    (bpIn bpOut x : Int) : convertBits q o nOut bpIn bpOut x < pow2 nOut := by
  exact encode_lt nOut _

/-- Complete scalar conversion contract for every quantization/overflow choice,
positive output width, signed input integer, and pair of integer binary points. -/
theorem convertBits_contract (q : Quant) (o : Overflow) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut x : Int) :
    ScalarContract q o nOut bpIn bpOut x (convertBits q o nOut bpIn bpOut x) := by
  exact ⟨requantize q x bpIn bpOut, fit o nOut (requantize q x bpIn bpOut),
    requantize_contract q x bpIn bpOut,
    fit_contract o nOut hn (requantize q x bpIn bpOut), rfl, convertBits_lt q o nOut bpIn bpOut x⟩

/-- Decoding the exported bits recovers the specified signed fitted integer. -/
theorem convertBits_decode (q : Quant) (o : Overflow) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut x : Int) :
    signedDecode nOut (convertBits q o nOut bpIn bpOut x) =
      fit o nOut (requantize q x bpIn bpOut) := by
  exact signedDecode_encode_of_range nOut hn _ (fit_range o nOut hn _)

/-- If no overflow occurs after quantization, decoding preserves that integer
exactly for all three modes. -/
theorem convertBits_no_overflow (q : Quant) (o : Overflow) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut x : Int)
    (hx : InSignedRange nOut (requantize q x bpIn bpOut)) :
    signedDecode nOut (convertBits q o nOut bpIn bpOut x) = requantize q x bpIn bpOut := by
  rw [convertBits_decode q o nOut hn bpIn bpOut x]
  exact fit_no_overflow o nOut hn _ hx

@[simp] theorem convertBits_zero (q : Quant) (o : Overflow) (nOut : Nat)
    (bpIn bpOut : Int) : convertBits q o nOut bpIn bpOut 0 = 0 := by
  simp [convertBits]

/-- Productive arithmetic witness for every mode, positive width, and binary point. -/
theorem scalar_zero_witness (q : Quant) (o : Overflow) (nOut : Nat)
    (hn : 0 < nOut) (bpIn bpOut : Int) : ScalarContract q o nOut bpIn bpOut 0 0 := by
  simpa only [convertBits_zero] using convertBits_contract q o nOut hn bpIn bpOut 0

/-- Negative half-way values distinguish truncation and ties-to-even. -/
theorem negative_halfway_witness :
    quantize .truncate (-1) 1 = -1 ∧ quantize .roundAway (-1) 1 = -1 ∧
      quantize .roundEven (-1) 1 = 0 := by decide

/-- Positive half-way values distinguish the two nearest modes. -/
theorem positive_halfway_witness :
    quantize .roundAway 1 1 = 1 ∧ quantize .roundEven 1 1 = 0 := by decide

/-- Wrap and saturation differ at positive and negative signed overflow. -/
theorem overflow_witness :
    fit .wrap 3 4 = -4 ∧ fit .saturate 3 4 = 3 ∧
      fit .wrap 3 (-5) = 3 ∧ fit .saturate 3 (-5) = -4 := by decide

/-- Width one is supported; its signed range is exactly {-1,0}. -/
theorem width_one_witness :
    fit .saturate 1 9 = 0 ∧ fit .saturate 1 (-9) = -1 ∧
      signedDecode 1 1 = -1 := by decide

end Casper.ComplexConvert
