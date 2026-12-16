import Std

/-!
# Exact resolved Gateway In arithmetic for `snap_adc`

A finite binary value is `mantissa / 2^fractionalBits`; no approximation or
floating-point oracle is used. The MATLAB initializer sets the signed width and
binary point. Quantization and overflow are resolved vendor settings, because
it does not set those fields. The saved library explicitly uses round-away ties
and saturation. This file covers all three System Generator rounding modes and
both overflow choices.
-/

namespace Casper.Blocks.SnapAdc

inductive Width where
  | w8 | w16
  deriving DecidableEq, Repr, Inhabited

def Width.bits : Width → Nat
  | .w8 => 8
  | .w16 => 16

def Width.binPt : Width → Nat
  | .w8 => 7
  | .w16 => 15

inductive QuantMode where
  | truncate | roundInf | roundEven
  deriving DecidableEq, Repr, Inhabited

inductive OverflowMode where
  | wrap | saturate
  deriving DecidableEq, Repr, Inhabited

/-- Exact finite binary sample. There is no restriction on magnitude or sign. -/
structure Sample where
  mantissa : Int
  fractionalBits : Nat
  deriving DecidableEq, Repr, Inhabited

structure GatewaySetting where
  width : Width
  quantization : QuantMode
  overflow : OverflowMode
  deriving DecidableEq, Repr, Inhabited

def powerTwo (n : Nat) : Int := (2 : Int) ^ n

theorem powerTwo_positive (n : Nat) : 0 < powerTwo n :=
  Int.pow_pos (by decide)

def Width.half (w : Width) : Int := powerTwo w.binPt

def Width.modulus (w : Width) : Int := powerTwo w.bits

def Width.lower (w : Width) : Int := -w.half

def Width.upper (w : Width) : Int := w.half - 1

theorem width_arithmetic (w : Width) :
    w.bits = w.binPt + 1 ∧ 0 < w.half ∧ w.modulus = 2 * w.half := by
  cases w <;> decide

theorem width_lower_le_upper (w : Width) : w.lower ≤ w.upper := by
  have h := (width_arithmetic w).2.1
  simp only [Width.lower, Width.upper]
  omega

/-- Numerator of the exact input expressed in target-code units. -/
def scaledNumerator (w : Width) (x : Sample) : Int :=
  x.mantissa * powerTwo w.binPt

def sampleDenominator (x : Sample) : Int := powerTwo x.fractionalBits

/-- Executable integer divider: choose the lower or upper neighboring code. -/
def roundUp (q : QuantMode) (n d : Int) : Bool :=
  match q with
  | .truncate => false
  | .roundInf => decide (d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ 0 ≤ n))
  | .roundEven => decide (d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ (n / d) % 2 ≠ 0))

def quantizeDiv (q : QuantMode) (n d : Int) : Int :=
  n / d + if roundUp q n d then 1 else 0

/-- Independent nearest-neighbor specification. Remainders below or above
half choose the lower or upper code; the equality case states the tie rule.
This specification does not call `roundUp` or `quantizeDiv`. -/
def roundSpec (q : QuantMode) (n d : Int) : Int :=
  match q with
  | .truncate => n / d
  | .roundInf =>
      if 2 * (n % d) < d then n / d
      else if d < 2 * (n % d) then n / d + 1
      else if 0 ≤ n then n / d + 1 else n / d
  | .roundEven =>
      if 2 * (n % d) < d then n / d
      else if d < 2 * (n % d) then n / d + 1
      else if (n / d) % 2 = 0 then n / d else n / d + 1

theorem quantizeDiv_eq_roundSpec (q : QuantMode) (n d : Int) :
    quantizeDiv q n d = roundSpec q n d := by
  cases q with
  | truncate => simp [quantizeDiv, roundUp, roundSpec]
  | roundInf =>
      by_cases hl : 2 * (n % d) < d
      · have hg : ¬ d < 2 * (n % d) := by omega
        have he : d ≠ 2 * (n % d) := by omega
        simp [quantizeDiv, roundUp, roundSpec, hl, hg, he]
      · by_cases hg : d < 2 * (n % d)
        · simp [quantizeDiv, roundUp, roundSpec, hl, hg]
        · by_cases hs : 0 ≤ n <;>
            simp [quantizeDiv, roundUp, roundSpec, hl, hg, hs] <;> omega
  | roundEven =>
      by_cases hl : 2 * (n % d) < d
      · have hg : ¬ d < 2 * (n % d) := by omega
        have he : d ≠ 2 * (n % d) := by omega
        simp [quantizeDiv, roundUp, roundSpec, hl, hg, he]
      · by_cases hg : d < 2 * (n % d)
        · simp [quantizeDiv, roundUp, roundSpec, hl, hg]
        · by_cases hp : (n / d) % 2 = 0 <;>
            simp [quantizeDiv, roundUp, roundSpec, hl, hg, hp] <;> omega

theorem quantizeDiv_neighbors (q : QuantMode) (n d : Int) :
    quantizeDiv q n d = n / d ∨ quantizeDiv q n d = n / d + 1 := by
  unfold quantizeDiv
  cases roundUp q n d <;> simp

theorem roundUp_false_of_divisible (q : QuantMode) (n d : Int)
    (hd : 0 < d) (hr : n % d = 0) : roundUp q n d = false := by
  cases q <;> simp [roundUp, hr] <;> omega

theorem quantizeDiv_exact_of_divisible (q : QuantMode) (n d : Int)
    (hd : 0 < d) (hr : n % d = 0) : quantizeDiv q n d = n / d := by
  simp [quantizeDiv, roundUp_false_of_divisible q n d hd hr]

/-- Exact signed error in numerator units, before overflow handling. -/
theorem quantizeDiv_error_equation (q : QuantMode) (n d : Int) :
    quantizeDiv q n d * d - n =
      (if roundUp q n d then d else 0) - n % d := by
  have h := Int.mul_ediv_add_emod n d
  rw [Int.mul_comm d (n / d)] at h
  unfold quantizeDiv
  cases roundUp q n d <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.add_zero, Int.zero_sub, Int.add_mul, Int.one_mul] <;> omega

/-- Truncation and either nearest mode have error less than one target unit.
Clipping and modular overflow are separate operations below. -/
theorem quantizeDiv_error_bound (q : QuantMode) (n d : Int) (hd : 0 < d) :
    -d < quantizeDiv q n d * d - n ∧ quantizeDiv q n d * d - n < d := by
  have hr0 := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hrd := Int.emod_lt_of_pos n hd
  simp only [quantizeDiv_error_equation]
  cases h : roundUp q n d with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub]; omega
  | true =>
      have hr : n % d ≠ 0 := by
        intro hz
        have hh := roundUp_false_of_divisible q n d hd hz
        simp [h] at hh
      simp only [↓reduceIte]
      omega

/-- The two nearest modes have at most half a target unit of pre-overflow
error, including both tie directions and negative samples. -/
theorem quantizeDiv_nearest_error (q : QuantMode) (n d : Int)
    (hd : 0 < d) (hq : q ≠ .truncate) :
    -d ≤ 2 * (quantizeDiv q n d * d - n) ∧
      2 * (quantizeDiv q n d * d - n) ≤ d := by
  have hr0 := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hrd := Int.emod_lt_of_pos n hd
  rw [quantizeDiv_error_equation]
  cases q with
  | truncate => exact False.elim (hq rfl)
  | roundInf =>
      cases h : roundUp .roundInf n d <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub] <;>
        simp [roundUp] at h <;> omega
  | roundEven =>
      cases h : roundUp .roundEven n d <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub] <;>
        simp [roundUp] at h <;> omega

def quantizedCode (g : GatewaySetting) (x : Sample) : Int :=
  quantizeDiv g.quantization (scaledNumerator g.width x) (sampleDenominator x)

/-- Executable overflow adapter, using offset residues for signed wrap. -/
def fitCode (w : Width) (o : OverflowMode) (z : Int) : Int :=
  match o with
  | .wrap => (z - w.lower) % w.modulus + w.lower
  | .saturate => if z < w.lower then w.lower else if w.upper < z then w.upper else z

def convertCode (g : GatewaySetting) (x : Sample) : Int :=
  fitCode g.width g.overflow (quantizedCode g x)

/-- Independent public arithmetic specification: round the exact scaled
sample, then clamp or choose its signed residue representative. -/
def gatewaySpecCode (g : GatewaySetting) (x : Sample) : Int :=
  let z := roundSpec g.quantization (x.mantissa * powerTwo g.width.binPt)
    (powerTwo x.fractionalBits)
  match g.overflow with
  | .wrap => (z - g.width.lower) % g.width.modulus + g.width.lower
  | .saturate => max g.width.lower (min g.width.upper z)

theorem fitCode_bounds (w : Width) (o : OverflowMode) (z : Int) :
    w.lower ≤ fitCode w o z ∧ fitCode w o z ≤ w.upper := by
  have h := width_arithmetic w
  have hm : 0 < w.modulus := powerTwo_positive w.bits
  cases o with
  | wrap =>
      have hr0 := Int.emod_nonneg (z - w.lower) (Int.ne_of_gt hm)
      have hrd := Int.emod_lt_of_pos (z - w.lower) hm
      simp only [fitCode, Width.lower, Width.upper] at *
      omega
  | saturate =>
      have hlo := width_lower_le_upper w
      by_cases hl : z < w.lower
      · simp [fitCode, hl, hlo]
      · by_cases hu : w.upper < z <;> simp [fitCode, hl, hu] <;> omega

theorem fitCode_saturate_clamp (w : Width) (z : Int) :
    fitCode w .saturate z = max w.lower (min w.upper z) := by
  have h := width_lower_le_upper w
  by_cases hl : z < w.lower
  · simp [fitCode, hl, Int.min_eq_right (by omega : z ≤ w.upper),
      Int.max_eq_left (by omega : z ≤ w.lower)]
  · by_cases hu : w.upper < z
    · simp [fitCode, hl, hu, Int.min_eq_left (by omega : w.upper ≤ z),
        Int.max_eq_right h]
    · simp [fitCode, hl, hu, Int.min_eq_right (by omega : z ≤ w.upper),
        Int.max_eq_right (by omega : w.lower ≤ z)]

theorem convertCode_eq_spec (g : GatewaySetting) (x : Sample) :
    convertCode g x = gatewaySpecCode g x := by
  unfold convertCode quantizedCode
  rw [quantizeDiv_eq_roundSpec]
  cases h : g.overflow with
  | wrap => simp only [gatewaySpecCode, h, fitCode, scaledNumerator, sampleDenominator]
  | saturate =>
      simp only [gatewaySpecCode, h, scaledNumerator, sampleDenominator]
      exact fitCode_saturate_clamp _ _

theorem convertCode_bounds (g : GatewaySetting) (x : Sample) :
    g.width.lower ≤ convertCode g x ∧ convertCode g x ≤ g.width.upper :=
  fitCode_bounds _ _ _

def encodeBits (w : Width) (z : Int) : Nat := (z % w.modulus).toNat

def convertBits (g : GatewaySetting) (x : Sample) : Nat :=
  (convertCode g x % (2 : Int) ^ g.width.bits).toNat

def decodeBits (w : Width) (bits : Nat) : Int :=
  if (bits : Int) < w.half then bits else (bits : Int) - w.modulus

theorem convertBits_eq_spec (g : GatewaySetting) (x : Sample) :
    convertBits g x = (gatewaySpecCode g x % (2 : Int) ^ g.width.bits).toNat := by
  rw [convertBits, convertCode_eq_spec]

theorem encodeBits_lt (w : Width) (z : Int) : encodeBits w z < 2 ^ w.bits := by
  have hp := powerTwo_positive w.bits
  have hn := Int.emod_nonneg z (Int.ne_of_gt hp)
  have hl := Int.emod_lt_of_pos z hp
  have he := Int.toNat_of_nonneg hn
  cases w <;> simp [encodeBits, Width.modulus, Width.bits, powerTwo] at * <;> omega

theorem convertBits_lt (g : GatewaySetting) (x : Sample) :
    convertBits g x < 2 ^ g.width.bits :=
  encodeBits_lt g.width (convertCode g x)

theorem decodeBits_encodeBits (w : Width) (z : Int)
    (hl : w.lower ≤ z) (hu : z ≤ w.upper) : decodeBits w (encodeBits w z) = z := by
  cases w <;>
    simp [Width.lower, Width.upper, Width.half, Width.binPt, Width.modulus,
      Width.bits, powerTwo, encodeBits, decodeBits] at * <;>
    split <;> omega

theorem decode_convertBits (g : GatewaySetting) (x : Sample) :
    decodeBits g.width (convertBits g x) = convertCode g x := by
  have h := convertCode_bounds g x
  exact decodeBits_encodeBits g.width _ h.1 h.2

theorem fitCode_identity (w : Width) (o : OverflowMode) (z : Int)
    (hl : w.lower ≤ z) (hu : z ≤ w.upper) : fitCode w o z = z := by
  have h := width_arithmetic w
  cases o with
  | wrap =>
      have hn : 0 ≤ z - w.lower := by omega
      have ht : z - w.lower < w.modulus := by
        simp only [Width.lower, Width.upper] at hl hu ⊢
        omega
      simp [fitCode, Int.emod_eq_of_lt hn ht]
  | saturate =>
      simp [fitCode, show ¬ z < w.lower by omega, show ¬ w.upper < z by omega]

theorem quantizedCode_grid (g : GatewaySetting) (z : Int) :
    quantizedCode g ⟨z, g.width.binPt⟩ = z := by
  have hp := powerTwo_positive g.width.binPt
  unfold quantizedCode scaledNumerator sampleDenominator
  rw [quantizeDiv_exact_of_divisible _ _ _ hp (by simp)]
  exact Int.mul_ediv_cancel z (Int.ne_of_gt hp)

theorem convert_nonzero (g : GatewaySetting) :
    convertCode g ⟨1, g.width.binPt⟩ = 1 := by
  unfold convertCode
  rw [quantizedCode_grid]
  apply fitCode_identity <;> cases g.width <;> decide

theorem convert_zero (g : GatewaySetting) :
    convertCode g ⟨0, g.width.binPt⟩ = 0 := by
  unfold convertCode
  rw [quantizedCode_grid]
  apply fitCode_identity <;> cases g.width <;> decide

theorem convert_negative (g : GatewaySetting) :
    convertCode g ⟨-1, g.width.binPt⟩ = -1 := by
  unfold convertCode
  rw [quantizedCode_grid]
  apply fitCode_identity <;> cases g.width <;> decide

/-- Independent relational overflow contract. Wrap preserves the offset
residue, while saturation has all three exact clipping regions. -/
def OverflowRelation (w : Width) (o : OverflowMode) (input output : Int) : Prop :=
  w.lower ≤ output ∧ output ≤ w.upper ∧
    match o with
    | .wrap => (output - w.lower) % w.modulus = (input - w.lower) % w.modulus
    | .saturate =>
        (input < w.lower → output = w.lower) ∧
        (w.upper < input → output = w.upper) ∧
        (w.lower ≤ input → input ≤ w.upper → output = input)

theorem fitCode_relation (w : Width) (o : OverflowMode) (z : Int) :
    OverflowRelation w o z (fitCode w o z) := by
  obtain ⟨hl, hu⟩ := fitCode_bounds w o z
  refine ⟨hl, hu, ?_⟩
  cases o with
  | wrap => simp [fitCode]
  | saturate =>
      have hlu := width_lower_le_upper w
      refine ⟨?_, ?_, ?_⟩
      · intro h; simp [fitCode, h]
      · intro h; simp [fitCode, h, show ¬ z < w.lower by omega]
      · intro hlo hhi
        exact fitCode_identity w .saturate z hlo hhi

/-- The relational overflow contract identifies one and only one signed code.
This uses only the interval and residue/clipping clauses, not executable fit. -/
theorem overflow_relation_unique (w : Width) (o : OverflowMode) (z a b : Int)
    (ha : OverflowRelation w o z a) (hb : OverflowRelation w o z b) : a = b := by
  rcases ha with ⟨ha0, ha1, ha⟩
  rcases hb with ⟨hb0, hb1, hb⟩
  cases o with
  | wrap =>
      have hw := width_arithmetic w
      have hal : 0 ≤ a - w.lower := by omega
      have hbl : 0 ≤ b - w.lower := by omega
      have hau : a - w.lower < w.modulus := by
        simp only [Width.lower, Width.upper] at ha0 ha1 ⊢
        omega
      have hbu : b - w.lower < w.modulus := by
        simp only [Width.lower, Width.upper] at hb0 hb1 ⊢
        omega
      have he : (a - w.lower) % w.modulus = (b - w.lower) % w.modulus :=
        ha.trans hb.symm
      rw [Int.emod_eq_of_lt hal hau, Int.emod_eq_of_lt hbl hbu] at he
      omega
  | saturate =>
      by_cases hl : z < w.lower
      · exact (ha.1 hl).trans (hb.1 hl).symm
      · by_cases hu : w.upper < z
        · exact (ha.2.1 hu).trans (hb.2.1 hu).symm
        · exact (ha.2.2 (by omega) (by omega)).trans
            (hb.2.2 (by omega) (by omega)).symm

def GatewayRelation (g : GatewaySetting) (x : Sample) (y : Int) : Prop :=
  OverflowRelation g.width g.overflow
    (roundSpec g.quantization (x.mantissa * powerTwo g.width.binPt)
      (powerTwo x.fractionalBits)) y

theorem convertCode_relation (g : GatewaySetting) (x : Sample) :
    GatewayRelation g x (convertCode g x) := by
  unfold GatewayRelation convertCode quantizedCode
  rw [quantizeDiv_eq_roundSpec]
  exact fitCode_relation _ _ _

/-- Exact characterization by the independent relational Gateway contract. -/
theorem gateway_relation_iff (g : GatewaySetting) (x : Sample) (y : Int) :
    GatewayRelation g x y ↔ y = convertCode g x := by
  constructor
  · intro h
    exact overflow_relation_unique g.width g.overflow _ y (convertCode g x)
      h (convertCode_relation g x)
  · intro h
    rw [h]
    exact convertCode_relation g x

theorem nearest_away_tie (n d : Int) (htie : d = 2 * (n % d)) :
    quantizeDiv .roundInf n d = if 0 ≤ n then n / d + 1 else n / d := by
  rw [quantizeDiv_eq_roundSpec]
  have hl : ¬ 2 * (n % d) < d := by omega
  have hg : ¬ d < 2 * (n % d) := by omega
  simp [roundSpec, hl, hg]

theorem nearest_even_tie (n d : Int) (htie : d = 2 * (n % d)) :
    quantizeDiv .roundEven n d =
      if (n / d) % 2 = 0 then n / d else n / d + 1 := by
  rw [quantizeDiv_eq_roundSpec]
  have hl : ¬ 2 * (n % d) < d := by omega
  have hg : ¬ d < 2 * (n % d) := by omega
  simp [roundSpec, hl, hg]

theorem quantizer_tie_witnesses :
    convertCode ⟨.w8, .roundInf, .saturate⟩ ⟨1, 8⟩ = 1 ∧
    convertCode ⟨.w8, .roundEven, .saturate⟩ ⟨1, 8⟩ = 0 ∧
    convertCode ⟨.w8, .roundInf, .saturate⟩ ⟨-1, 8⟩ = -1 ∧
    convertCode ⟨.w8, .roundEven, .saturate⟩ ⟨-1, 8⟩ = 0 ∧
    convertCode ⟨.w16, .roundInf, .saturate⟩ ⟨1, 16⟩ = 1 ∧
    convertCode ⟨.w16, .roundEven, .saturate⟩ ⟨1, 16⟩ = 0 := by decide

theorem quantizer_overflow_witnesses :
    convertCode ⟨.w8, .roundInf, .saturate⟩ ⟨1, 0⟩ = 127 ∧
    convertCode ⟨.w8, .roundInf, .wrap⟩ ⟨1, 0⟩ = -128 ∧
    convertCode ⟨.w8, .roundInf, .saturate⟩ ⟨-2, 0⟩ = -128 ∧
    convertCode ⟨.w8, .roundInf, .wrap⟩ ⟨-2, 0⟩ = 0 ∧
    convertCode ⟨.w16, .roundInf, .saturate⟩ ⟨1, 0⟩ = 32767 ∧
    convertCode ⟨.w16, .roundInf, .wrap⟩ ⟨1, 0⟩ = -32768 := by decide

theorem quantizer_negative_truncate_witness :
    convertCode ⟨.w8, .truncate, .saturate⟩ ⟨-1, 9⟩ = -1 ∧
    convertCode ⟨.w8, .roundInf, .saturate⟩ ⟨-1, 9⟩ = 0 ∧
    convertBits ⟨.w8, .truncate, .saturate⟩ ⟨-1, 9⟩ = 255 := by decide

/-- Repaired twelve-bit input clipping, after the resolved double conversion.
    Both endpoints are exact dyadic values: -1 and 2047/2048. -/
def clipTwelve (s : Sample) : Sample :=
  if s.mantissa < -(sampleDenominator s) then ⟨-1, 0⟩
  else if 2047 * sampleDenominator s < s.mantissa * 2048 then ⟨2047, 11⟩
  else s

/-- The live hardware-facing Gateway In has 16 storage bits and binary point 11. -/
def twelveGatewayCode (q : QuantMode) (s : Sample) : Int :=
  let clipped := clipTwelve s
  quantizeDiv q (clipped.mantissa * 2048) (sampleDenominator clipped)

/-- The zero-latency Convert keeps value, changing Q1.11 to Q1.15. -/
def twelveOutputCode (q : QuantMode) (s : Sample) : Int := 16 * twelveGatewayCode q s

/-- Independent piecewise clipping/rounding specification, without clipTwelve. -/
def twelveGatewaySpec (q : QuantMode) (s : Sample) : Int :=
  if s.mantissa < -(powerTwo s.fractionalBits) then -2048
  else if 2047 * powerTwo s.fractionalBits < s.mantissa * 2048 then 2047
  else roundSpec q (s.mantissa * 2048) (powerTwo s.fractionalBits)

def twelveOutputSpec (q : QuantMode) (s : Sample) : Int := 16 * twelveGatewaySpec q s

theorem twelve_rail_quantization (q : QuantMode) :
    quantizeDiv q (-2048) 1 = -2048 ∧
    quantizeDiv q (2047 * 2048) 2048 = 2047 := by
  cases q <;> decide

theorem twelve_gateway_refines_spec (q : QuantMode) (s : Sample) :
    twelveGatewayCode q s = twelveGatewaySpec q s := by
  unfold twelveGatewayCode clipTwelve twelveGatewaySpec
  simp only [sampleDenominator]
  by_cases hl : s.mantissa < -(powerTwo s.fractionalBits)
  · simp only [hl, ↓reduceIte]
    simpa [powerTwo] using (twelve_rail_quantization q).1
  · by_cases hu : 2047 * powerTwo s.fractionalBits < s.mantissa * 2048
    · simp only [hl, hu, ↓reduceIte]
      simpa [powerTwo] using (twelve_rail_quantization q).2
    · simpa only [hl, hu, ↓reduceIte] using
        quantizeDiv_eq_roundSpec q (s.mantissa * 2048) (powerTwo s.fractionalBits)

theorem clip_twelve_bounds (s : Sample) :
    -2048 * sampleDenominator (clipTwelve s) ≤ (clipTwelve s).mantissa * 2048 ∧
    (clipTwelve s).mantissa * 2048 ≤ 2047 * sampleDenominator (clipTwelve s) := by
  unfold clipTwelve
  simp only [sampleDenominator]
  by_cases hl : s.mantissa < -(powerTwo s.fractionalBits)
  · simp only [hl, ↓reduceIte]
    decide
  · by_cases hu : 2047 * powerTwo s.fractionalBits < s.mantissa * 2048
    · simp only [hl, hu, ↓reduceIte]
      decide
    · simp only [hl, hu, ↓reduceIte]
      omega

/-- Every rounding policy stays in an integral closed interval whose endpoints
    are exactly representable; derived from the strict one-unit error theorem. -/
theorem quantize_closed_interval (q : QuantMode) (n d lo hi : Int) (hd : 0 < d)
    (hl : lo * d ≤ n) (hu : n ≤ hi * d) :
    lo ≤ quantizeDiv q n d ∧ quantizeDiv q n d ≤ hi := by
  have herr := quantizeDiv_error_bound q n d hd
  constructor
  · by_cases h : lo ≤ quantizeDiv q n d
    · exact h
    exfalso
    have hz : quantizeDiv q n d ≤ lo - 1 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hz (by omega : 0 ≤ d)
    rw [Int.sub_mul, Int.one_mul] at hm
    omega
  · by_cases h : quantizeDiv q n d ≤ hi
    · exact h
    exfalso
    have hz : hi + 1 ≤ quantizeDiv q n d := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hz (by omega : 0 ≤ d)
    rw [Int.add_mul, Int.one_mul] at hm
    omega

theorem twelve_gateway_bounds (q : QuantMode) (s : Sample) :
    -2048 ≤ twelveGatewayCode q s ∧ twelveGatewayCode q s ≤ 2047 := by
  exact quantize_closed_interval q _ _ (-2048) 2047
    (powerTwo_positive _) (clip_twelve_bounds s).1 (clip_twelve_bounds s).2

theorem twelve_output_bounds (q : QuantMode) (s : Sample) :
    -32768 ≤ twelveOutputCode q s ∧ twelveOutputCode q s ≤ 32752 := by
  have h := twelve_gateway_bounds q s
  unfold twelveOutputCode
  omega

theorem twelve_output_refines_spec (q : QuantMode) (s : Sample) :
    twelveOutputCode q s = twelveOutputSpec q s := by
  simp [twelveOutputCode, twelveOutputSpec, twelve_gateway_refines_spec]

/-- Every physical twelve-bit code is preserved at the hardware-facing Q1.11
    gateway and represented by sixteen times that code at the Q1.15 output. -/
theorem fixed_twelve_grid_contract (q : QuantMode) (z : Int)
    (hl : -2048 ≤ z) (hu : z ≤ 2047) :
    twelveGatewayCode q ⟨z, 11⟩ = z ∧ twelveOutputCode q ⟨z, 11⟩ = 16 * z := by
  have hc : clipTwelve ⟨z, 11⟩ = ⟨z, 11⟩ := by
    unfold clipTwelve
    simp only [sampleDenominator, powerTwo, Int.reducePow]
    have hlow : ¬ z < -2048 := by omega
    have hhigh : ¬ 2047 * 2048 < z * 2048 := by omega
    simp only [hlow, hhigh, ↓reduceIte]
  have he : twelveGatewayCode q ⟨z, 11⟩ = z := by
    unfold twelveGatewayCode
    rw [hc]
    simp only [sampleDenominator, powerTwo, Int.reducePow]
    rw [quantizeDiv_exact_of_divisible q _ _ (by decide) (by omega)]
    omega
  exact ⟨he, by simp [twelveOutputCode, he]⟩

def decodeTwelveBits (bits : Fin 4096) : Int :=
  if bits.val < 2048 then bits.val else (bits.val : Int) - 4096

def signExtendTwelve (bits : Fin 4096) : Nat :=
  if bits.val < 2048 then bits.val else bits.val + 61440

/-- Sign extension preserves the resolved signed twelve-bit pattern, after
the offset-binary MSB inversion in adc_unit.vhd. -/
theorem hardware_sign_extension_contract (bits : Fin 4096) :
    decodeBits .w16 (signExtendTwelve bits) = decodeTwelveBits bits ∧
    -2048 ≤ decodeTwelveBits bits ∧ decodeTwelveBits bits ≤ 2047 := by
  have h := bits.isLt
  by_cases hs : bits.val < 2048 <;>
    simp [decodeBits, signExtendTwelve, decodeTwelveBits, Width.half,
      Width.binPt, Width.modulus, Width.bits, powerTwo, hs] <;> omega

/-- Physical-code normalization agrees across the live port and simulated output. -/
theorem hardware_simulation_normalization (q : QuantMode) (bits : Fin 4096) :
    twelveOutputCode q ⟨decodeTwelveBits bits, 11⟩ =
      16 * decodeBits .w16 (signExtendTwelve bits) ∧
    twelveOutputCode q ⟨decodeTwelveBits bits, 11⟩ * 2048 =
      decodeBits .w16 (signExtendTwelve bits) * 32768 := by
  have hh := hardware_sign_extension_contract bits
  have hg := (fixed_twelve_grid_contract q (decodeTwelveBits bits) hh.2.1 hh.2.2).2
  rw [hh.1]
  exact ⟨hg, by omega⟩

/-- adc_unit.vhd keeps the eleven low bits and fills bits 15..11 with the
inverted ADC MSB. This is offset-binary conversion plus sign extension. The
argument is one captured/deserialized lane, before that MSB inversion. -/
def offsetBinaryTwelvePort (raw : Fin 4096) : Nat :=
  raw.val % 2048 + if raw.val < 2048 then 63488 else 0

theorem offset_binary_hardware_contract (raw : Fin 4096) :
    decodeBits .w16 (offsetBinaryTwelvePort raw) = (raw.val : Int) - 2048 ∧
    offsetBinaryTwelvePort raw < 65536 := by
  have h := raw.isLt
  by_cases hs : raw.val < 2048 <;>
    simp [offsetBinaryTwelvePort, decodeBits, Width.half, Width.binPt,
      Width.modulus, Width.bits, powerTwo, hs] <;> omega

/-- The repaired simulation agrees with the actual captured offset-binary ADC
word after the source's MSB inversion, without shifting the live HDL word. -/
theorem offset_binary_simulation_contract (q : QuantMode) (raw : Fin 4096) :
    twelveOutputCode q ⟨(raw.val : Int) - 2048, 11⟩ =
      16 * decodeBits .w16 (offsetBinaryTwelvePort raw) ∧
    twelveOutputCode q ⟨(raw.val : Int) - 2048, 11⟩ * 2048 =
      decodeBits .w16 (offsetBinaryTwelvePort raw) * 32768 := by
  have h := raw.isLt
  have hg := (fixed_twelve_grid_contract q ((raw.val : Int) - 2048)
    (by omega) (by omega)).2
  rw [(offset_binary_hardware_contract raw).1]
  exact ⟨hg, by omega⟩

end Casper.Blocks.SnapAdc
