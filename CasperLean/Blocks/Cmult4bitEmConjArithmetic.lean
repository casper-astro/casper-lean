import Std

/-!
Exact coefficient semantics for the pinned `cmult_4bit_em*` subsystem.

The four input formats are inherited by the source.  Binary points remain
integers in this mathematical model.  A value with coefficient `n` and binary
point `p` denotes `n * 2^(-p)`.  Multiplication adds binary points; each final
adder aligns its two operands to their maximum binary point using exact left
shifts.  No custom-precision conversion, rounding, saturation, or wrap is
inserted.  The saved inactive custom precision fields are not type constraints.

The range envelopes below describe the formal integer representation.  They do
not claim to reconstruct the proprietary vendor's minimal output-type inference
or its accepted raw MATLAB expressions.
-/

namespace Casper.Cmult4bitEmConj

structure WordFormat where
  width : Nat
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq

structure FormatConfig where
  a : WordFormat
  b : WordFormat
  c : WordFormat
  d : WordFormat
  deriving DecidableEq

structure Sample where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

structure Products where
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  deriving DecidableEq

structure Result where
  re : Int
  im : Int
  deriving DecidableEq

def zeroSample : Sample := ⟨0, 0, 0, 0⟩

def zeroProducts : Products := ⟨0, 0, 0, 0⟩

def zeroResult : Result := ⟨0, 0⟩

def signedFour : WordFormat := ⟨4, true, 0⟩

def zeroConfig : FormatConfig := ⟨signedFour, signedFour, signedFour, signedFour⟩

def acBinaryPoint (cfg : FormatConfig) : Int := cfg.a.binaryPoint + cfg.c.binaryPoint

def adBinaryPoint (cfg : FormatConfig) : Int := cfg.a.binaryPoint + cfg.d.binaryPoint

def bcBinaryPoint (cfg : FormatConfig) : Int := cfg.b.binaryPoint + cfg.c.binaryPoint

def bdBinaryPoint (cfg : FormatConfig) : Int := cfg.b.binaryPoint + cfg.d.binaryPoint

def realBinaryPoint (cfg : FormatConfig) : Int := max (acBinaryPoint cfg) (bdBinaryPoint cfg)

def imagBinaryPoint (cfg : FormatConfig) : Int := max (bcBinaryPoint cfg) (adBinaryPoint cfg)

def alignCoeff (n fromPoint toPoint : Int) : Int :=
  n * (2 : Int) ^ (toPoint - fromPoint).toNat

def mulStage (x : Sample) : Products :=
  ⟨x.a * x.c, x.a * x.d, x.b * x.c, x.b * x.d⟩

def addStage (cfg : FormatConfig) (p : Products) : Result :=
  ⟨alignCoeff p.ac (acBinaryPoint cfg) (realBinaryPoint cfg) +
      alignCoeff p.bd (bdBinaryPoint cfg) (realBinaryPoint cfg),
   alignCoeff p.bc (bcBinaryPoint cfg) (imagBinaryPoint cfg) -
      alignCoeff p.ad (adBinaryPoint cfg) (imagBinaryPoint cfg)⟩

def circuitValue (cfg : FormatConfig) (x : Sample) : Result :=
  addStage cfg (mulStage x)

/-- Independent public dot/determinant formula, without either execution stage. -/
def referenceValue (cfg : FormatConfig) (x : Sample) : Result :=
  ⟨(x.c * x.a) * (2 : Int) ^
      (max (cfg.a.binaryPoint + cfg.c.binaryPoint)
        (cfg.b.binaryPoint + cfg.d.binaryPoint) -
        (cfg.a.binaryPoint + cfg.c.binaryPoint)).toNat +
    (x.d * x.b) * (2 : Int) ^
      (max (cfg.a.binaryPoint + cfg.c.binaryPoint)
        (cfg.b.binaryPoint + cfg.d.binaryPoint) -
        (cfg.b.binaryPoint + cfg.d.binaryPoint)).toNat,
   (x.c * x.b) * (2 : Int) ^
      (max (cfg.b.binaryPoint + cfg.c.binaryPoint)
        (cfg.a.binaryPoint + cfg.d.binaryPoint) -
        (cfg.b.binaryPoint + cfg.c.binaryPoint)).toNat -
    (x.d * x.a) * (2 : Int) ^
      (max (cfg.b.binaryPoint + cfg.c.binaryPoint)
        (cfg.a.binaryPoint + cfg.d.binaryPoint) -
        (cfg.a.binaryPoint + cfg.d.binaryPoint)).toNat⟩

theorem circuitValue_eq_referenceValue (cfg : FormatConfig) (x : Sample) :
    circuitValue cfg x = referenceValue cfg x := by
  simp [circuitValue, addStage, mulStage, referenceValue, alignCoeff,
    realBinaryPoint, imagBinaryPoint, acBinaryPoint, adBinaryPoint,
    bcBinaryPoint, bdBinaryPoint, Int.mul_comm]

theorem multiplier_nodes (x : Sample) :
    (mulStage x).ac = x.a * x.c ∧ (mulStage x).ad = x.a * x.d ∧
    (mulStage x).bc = x.b * x.c ∧ (mulStage x).bd = x.b * x.d := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem adder_nodes (cfg : FormatConfig) (p : Products) :
    (addStage cfg p).re = alignCoeff p.ac (acBinaryPoint cfg) (realBinaryPoint cfg) +
      alignCoeff p.bd (bdBinaryPoint cfg) (realBinaryPoint cfg) ∧
    (addStage cfg p).im = alignCoeff p.bc (bcBinaryPoint cfg) (imagBinaryPoint cfg) -
      alignCoeff p.ad (adBinaryPoint cfg) (imagBinaryPoint cfg) := by
  exact ⟨rfl, rfl⟩

theorem mulStage_zero : mulStage zeroSample = zeroProducts := by
  decide

theorem alignCoeff_zero (p q : Int) : alignCoeff 0 p q = 0 := by
  simp [alignCoeff]

theorem addStage_zero (cfg : FormatConfig) : addStage cfg zeroProducts = zeroResult := by
  simp [addStage, zeroProducts, zeroResult, alignCoeff]

theorem circuitValue_zero (cfg : FormatConfig) : circuitValue cfg zeroSample = zeroResult := by
  simp [circuitValue, mulStage_zero, addStage_zero]

theorem referenceValue_zero (cfg : FormatConfig) :
    referenceValue cfg zeroSample = zeroResult := by
  rw [← circuitValue_eq_referenceValue, circuitValue_zero]

theorem alignCoeff_same (n p : Int) : alignCoeff n p p = n := by
  simp [alignCoeff]

theorem alignment_nonnegative (cfg : FormatConfig) :
    acBinaryPoint cfg ≤ realBinaryPoint cfg ∧
    bdBinaryPoint cfg ≤ realBinaryPoint cfg ∧
    bcBinaryPoint cfg ≤ imagBinaryPoint cfg ∧
    adBinaryPoint cfg ≤ imagBinaryPoint cfg := by
  simp only [realBinaryPoint, imagBinaryPoint]
  omega

theorem alignment_preserves_binary_point (fromPoint toPoint : Int)
    (h : fromPoint ≤ toPoint) :
    fromPoint + ((toPoint - fromPoint).toNat : Int) = toPoint := by
  omega

theorem alignment_positive_scale (fromPoint toPoint : Int) :
    0 < (2 : Int) ^ (toPoint - fromPoint).toNat := by
  exact Int.pow_pos (by decide)

theorem alignCoeff_injective (fromPoint toPoint : Int) (x y : Int)
    (h : alignCoeff x fromPoint toPoint = alignCoeff y fromPoint toPoint) : x = y := by
  have hp := alignment_positive_scale fromPoint toPoint
  exact Int.eq_of_mul_eq_mul_right (by omega) h

theorem alignCoeff_trans (n p q r : Int) (hpq : p ≤ q) (hqr : q ≤ r) :
    alignCoeff (alignCoeff n p q) q r = alignCoeff n p r := by
  have hexp : (r - p).toNat = (q - p).toNat + (r - q).toNat := by omega
  simp only [alignCoeff, hexp, Int.pow_add, Int.mul_assoc]

theorem alignCoeff_add (x y p q : Int) :
    alignCoeff (x + y) p q = alignCoeff x p q + alignCoeff y p q := by
  simp [alignCoeff, Int.add_mul]

theorem alignCoeff_sub (x y p q : Int) :
    alignCoeff (x - y) p q = alignCoeff x p q - alignCoeff y p q := by
  simp [alignCoeff, Int.sub_mul]

theorem alignCoeff_product (x y px py qx qy : Int)
    (hx : px ≤ qx) (hy : py ≤ qy) :
    alignCoeff (x * y) (px + py) (qx + qy) =
      alignCoeff x px qx * alignCoeff y py qy := by
  have hexp : (qx + qy - (px + py)).toNat =
      (qx - px).toNat + (qy - py).toNat := by omega
  simp only [alignCoeff, hexp, Int.pow_add]
  simp [Int.mul_assoc, Int.mul_left_comm]

/-- Exact dyadic interpretation at every sufficiently fine common quantum. -/
theorem circuitValue_at_quantum (cfg : FormatConfig) (x : Sample) (q : Int)
    (hr : realBinaryPoint cfg ≤ q) (hi : imagBinaryPoint cfg ≤ q) :
    alignCoeff (circuitValue cfg x).re (realBinaryPoint cfg) q =
      alignCoeff (x.a * x.c) (acBinaryPoint cfg) q +
      alignCoeff (x.b * x.d) (bdBinaryPoint cfg) q ∧
    alignCoeff (circuitValue cfg x).im (imagBinaryPoint cfg) q =
      alignCoeff (x.b * x.c) (bcBinaryPoint cfg) q -
      alignCoeff (x.a * x.d) (adBinaryPoint cfg) q := by
  have hb := alignment_nonnegative cfg
  constructor
  · simp only [circuitValue, addStage, mulStage]
    rw [alignCoeff_add, alignCoeff_trans _ _ _ _ hb.1 hr,
      alignCoeff_trans _ _ _ _ hb.2.1 hr]
  · simp only [circuitValue, addStage, mulStage]
    rw [alignCoeff_sub, alignCoeff_trans _ _ _ _ hb.2.2.1 hi,
      alignCoeff_trans _ _ _ _ hb.2.2.2 hi]

theorem circuitValue_equal_binary_points (cfg : FormatConfig) (x : Sample)
    (hr : acBinaryPoint cfg = bdBinaryPoint cfg)
    (hi : bcBinaryPoint cfg = adBinaryPoint cfg) :
    circuitValue cfg x = ⟨x.a * x.c + x.b * x.d, x.b * x.c - x.a * x.d⟩ := by
  simp [circuitValue, addStage, mulStage, realBinaryPoint, imagBinaryPoint, hr, hi,
    alignCoeff]

theorem circuitValue_zeroConfig (x : Sample) :
    circuitValue zeroConfig x = ⟨x.a * x.c + x.b * x.d, x.b * x.c - x.a * x.d⟩ := by
  simp [circuitValue, addStage, mulStage, zeroConfig, signedFour, realBinaryPoint,
    imagBinaryPoint, acBinaryPoint, adBinaryPoint, bcBinaryPoint, bdBinaryPoint,
    alignCoeff]

def formatValid (fmt : WordFormat) : Prop := 0 < fmt.width

def configValid (cfg : FormatConfig) : Prop :=
  formatValid cfg.a ∧ formatValid cfg.b ∧ formatValid cfg.c ∧ formatValid cfg.d

def coefficientFits (fmt : WordFormat) (n : Int) : Prop :=
  if fmt.signed then
    -(2 : Int) ^ (fmt.width - 1) ≤ n ∧ n < (2 : Int) ^ (fmt.width - 1)
  else
    0 ≤ n ∧ n < (2 : Int) ^ fmt.width

def sampleFits (cfg : FormatConfig) (x : Sample) : Prop :=
  coefficientFits cfg.a x.a ∧ coefficientFits cfg.b x.b ∧
  coefficientFits cfg.c x.c ∧ coefficientFits cfg.d x.d

def decodeWord (fmt : WordFormat) (bits : BitVec fmt.width) : Int :=
  if fmt.signed then bits.toInt else (bits.toNat : Int)

structure RawSample (cfg : FormatConfig) where
  a : BitVec cfg.a.width
  b : BitVec cfg.b.width
  c : BitVec cfg.c.width
  d : BitVec cfg.d.width

def decodeSample (cfg : FormatConfig) (raw : RawSample cfg) : Sample :=
  ⟨decodeWord cfg.a raw.a, decodeWord cfg.b raw.b,
   decodeWord cfg.c raw.c, decodeWord cfg.d raw.d⟩

def rawCircuitValue (cfg : FormatConfig) (raw : RawSample cfg) : Result :=
  circuitValue cfg (decodeSample cfg raw)

def zeroRawSample (cfg : FormatConfig) : RawSample cfg :=
  ⟨0, 0, 0, 0⟩

theorem decode_zeroRawSample (cfg : FormatConfig) :
    decodeSample cfg (zeroRawSample cfg) = zeroSample := by
  simp [decodeSample, zeroRawSample, zeroSample, decodeWord]

theorem zero_coefficient_fits (fmt : WordFormat) : coefficientFits fmt 0 := by
  unfold coefficientFits
  split
  · have hp : 0 < (2 : Int) ^ (fmt.width - 1) := Int.pow_pos (by decide)
    constructor <;> omega
  · have hp : 0 < (2 : Int) ^ fmt.width := Int.pow_pos (by decide)
    constructor <;> omega

theorem zero_sample_fits (cfg : FormatConfig) : sampleFits cfg zeroSample := by
  exact ⟨zero_coefficient_fits cfg.a, zero_coefficient_fits cfg.b,
    zero_coefficient_fits cfg.c, zero_coefficient_fits cfg.d⟩

theorem rawCircuitValue_exact (cfg : FormatConfig) (raw : RawSample cfg) :
    rawCircuitValue cfg raw = referenceValue cfg (decodeSample cfg raw) := by
  exact circuitValue_eq_referenceValue cfg (decodeSample cfg raw)

theorem decodeWord_fits (fmt : WordFormat) (bits : BitVec fmt.width) :
    coefficientFits fmt (decodeWord fmt bits) := by
  cases hs : fmt.signed with
  | false =>
    simp only [coefficientFits, decodeWord, hs, Bool.false_eq_true, ↓reduceIte]
    constructor
    · omega
    · have hn := bits.isLt
      have hc : (bits.toNat : Int) < ((2 ^ fmt.width : Nat) : Int) := by omega
      simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hc
  | true =>
    simpa [coefficientFits, decodeWord, hs] using
      And.intro (BitVec.le_toInt bits) (BitVec.toInt_lt (x := bits))

theorem decodeSample_fits (cfg : FormatConfig) (raw : RawSample cfg) :
    sampleFits cfg (decodeSample cfg raw) := by
  exact ⟨decodeWord_fits cfg.a raw.a, decodeWord_fits cfg.b raw.b,
    decodeWord_fits cfg.c raw.c, decodeWord_fits cfg.d raw.d⟩

/-- Inclusive magnitude bounds, including the signed minimum coefficient. -/
def magnitudeBits (fmt : WordFormat) : Nat :=
  if fmt.signed then fmt.width - 1 else fmt.width

theorem natAbs_le_bounds (n : Int) (bound : Nat) :
    n.natAbs ≤ bound ↔ -(bound : Int) ≤ n ∧ n ≤ (bound : Int) := by
  rcases Int.natAbs_eq n with hn | hn <;> omega

theorem coefficientFits_magnitude (fmt : WordFormat) (n : Int)
    (h : coefficientFits fmt n) : n.natAbs ≤ 2 ^ magnitudeBits fmt := by
  apply (natAbs_le_bounds n _).mpr
  cases hs : fmt.signed <;>
    simp only [coefficientFits, magnitudeBits, hs, Bool.false_eq_true,
      ↓reduceIte] at h ⊢ <;>
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] <;>
    have hp : 0 < (2 : Int) ^ fmt.width := Int.pow_pos (by decide) <;> omega

theorem twoPow_mono {n m : Nat} (h : n ≤ m) : (2 : Nat) ^ n ≤ 2 ^ m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih =>
    rw [Nat.pow_succ]
    omega

theorem product_magnitude (x y : Int) (nx ny : Nat)
    (hx : x.natAbs ≤ 2 ^ nx) (hy : y.natAbs ≤ 2 ^ ny) :
    (x * y).natAbs ≤ 2 ^ (nx + ny) := by
  rw [Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_le_mul hx hy

theorem alignment_magnitude (x p q : Int) (n : Nat)
    (hx : x.natAbs ≤ 2 ^ n) :
    (alignCoeff x p q).natAbs ≤ 2 ^ (n + (q - p).toNat) := by
  simp only [alignCoeff, Int.natAbs_mul, Int.natAbs_pow, Nat.pow_add]
  exact Nat.mul_le_mul_right _ hx

theorem addition_magnitude_triangle (x y : Int) :
    (x + y).natAbs ≤ x.natAbs + y.natAbs := by
  have hx := (natAbs_le_bounds x x.natAbs).mp (Nat.le_refl _)
  have hy := (natAbs_le_bounds y y.natAbs).mp (Nat.le_refl _)
  apply (natAbs_le_bounds (x + y) _).mpr
  simp only [Int.natCast_add]
  omega

theorem addition_magnitude (x y : Int) (nx ny : Nat)
    (hx : x.natAbs ≤ 2 ^ nx) (hy : y.natAbs ≤ 2 ^ ny) :
    (x + y).natAbs ≤ 2 ^ (max nx ny + 1) := by
  have hxn := twoPow_mono (Nat.le_max_left nx ny)
  have hyn := twoPow_mono (Nat.le_max_right nx ny)
  have hsum := addition_magnitude_triangle x y
  rw [Nat.pow_succ]
  omega

theorem subtraction_magnitude (x y : Int) (nx ny : Nat)
    (hx : x.natAbs ≤ 2 ^ nx) (hy : y.natAbs ≤ 2 ^ ny) :
    (x - y).natAbs ≤ 2 ^ (max nx ny + 1) := by
  have hneg : (-y).natAbs ≤ 2 ^ ny := by simpa using hy
  simpa [Int.sub_eq_add_neg] using addition_magnitude x (-y) nx ny hx hneg

def acMagnitudeBits (cfg : FormatConfig) : Nat :=
  magnitudeBits cfg.a + magnitudeBits cfg.c +
    (realBinaryPoint cfg - acBinaryPoint cfg).toNat

def bdMagnitudeBits (cfg : FormatConfig) : Nat :=
  magnitudeBits cfg.b + magnitudeBits cfg.d +
    (realBinaryPoint cfg - bdBinaryPoint cfg).toNat

def bcMagnitudeBits (cfg : FormatConfig) : Nat :=
  magnitudeBits cfg.b + magnitudeBits cfg.c +
    (imagBinaryPoint cfg - bcBinaryPoint cfg).toNat

def adMagnitudeBits (cfg : FormatConfig) : Nat :=
  magnitudeBits cfg.a + magnitudeBits cfg.d +
    (imagBinaryPoint cfg - adBinaryPoint cfg).toNat

def realMagnitudeBits (cfg : FormatConfig) : Nat :=
  max (acMagnitudeBits cfg) (bdMagnitudeBits cfg) + 1

def imagMagnitudeBits (cfg : FormatConfig) : Nat :=
  max (bcMagnitudeBits cfg) (adMagnitudeBits cfg) + 1

/-- Conservative signed storage envelopes, not proprietary minimal inference. -/
def realFormat (cfg : FormatConfig) : WordFormat :=
  ⟨realMagnitudeBits cfg + 2, true, realBinaryPoint cfg⟩

def imagFormat (cfg : FormatConfig) : WordFormat :=
  ⟨imagMagnitudeBits cfg + 2, true, imagBinaryPoint cfg⟩

theorem output_metadata (cfg : FormatConfig) :
    (realFormat cfg).width = realMagnitudeBits cfg + 2 ∧
    (imagFormat cfg).width = imagMagnitudeBits cfg + 2 ∧
    (realFormat cfg).signed = true ∧ (imagFormat cfg).signed = true ∧
    (realFormat cfg).binaryPoint = realBinaryPoint cfg ∧
    (imagFormat cfg).binaryPoint = imagBinaryPoint cfg := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem output_magnitude (cfg : FormatConfig) (x : Sample)
    (h : sampleFits cfg x) :
    (circuitValue cfg x).re.natAbs ≤ 2 ^ realMagnitudeBits cfg ∧
    (circuitValue cfg x).im.natAbs ≤ 2 ^ imagMagnitudeBits cfg := by
  rcases h with ⟨ha, hb, hc, hd⟩
  have ha' := coefficientFits_magnitude cfg.a x.a ha
  have hb' := coefficientFits_magnitude cfg.b x.b hb
  have hc' := coefficientFits_magnitude cfg.c x.c hc
  have hd' := coefficientFits_magnitude cfg.d x.d hd
  have hac := alignment_magnitude (x.a * x.c) (acBinaryPoint cfg)
    (realBinaryPoint cfg) _ (product_magnitude _ _ _ _ ha' hc')
  have hbd := alignment_magnitude (x.b * x.d) (bdBinaryPoint cfg)
    (realBinaryPoint cfg) _ (product_magnitude _ _ _ _ hb' hd')
  have hbc := alignment_magnitude (x.b * x.c) (bcBinaryPoint cfg)
    (imagBinaryPoint cfg) _ (product_magnitude _ _ _ _ hb' hc')
  have had := alignment_magnitude (x.a * x.d) (adBinaryPoint cfg)
    (imagBinaryPoint cfg) _ (product_magnitude _ _ _ _ ha' hd')
  exact ⟨addition_magnitude _ _ _ _ hac hbd,
    subtraction_magnitude _ _ _ _ hbc had⟩

theorem magnitude_fits_envelope (n : Int) (bits : Nat) (bp : Int)
    (h : n.natAbs ≤ 2 ^ bits) :
    coefficientFits ⟨bits + 2, true, bp⟩ n := by
  have hn := (natAbs_le_bounds n _).mp h
  have hp : 0 < (2 : Int) ^ bits := Int.pow_pos (by decide)
  have he : bits + 2 - 1 = bits + 1 := by omega
  simp only [coefficientFits, ↓reduceIte, he]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at hn
  simp only [Int.pow_succ]
  omega

theorem output_headroom (cfg : FormatConfig) (x : Sample)
    (h : sampleFits cfg x) :
    coefficientFits (realFormat cfg) (circuitValue cfg x).re ∧
    coefficientFits (imagFormat cfg) (circuitValue cfg x).im := by
  have hb := output_magnitude cfg x h
  exact ⟨magnitude_fits_envelope _ _ _ hb.1, magnitude_fits_envelope _ _ _ hb.2⟩

structure PackedResult (cfg : FormatConfig) where
  re : BitVec (realFormat cfg).width
  im : BitVec (imagFormat cfg).width

def encodeResult (cfg : FormatConfig) (y : Result) : PackedResult cfg :=
  ⟨BitVec.ofInt (realFormat cfg).width y.re,
   BitVec.ofInt (imagFormat cfg).width y.im⟩

def decodeResult (cfg : FormatConfig) (y : PackedResult cfg) : Result :=
  ⟨y.re.toInt, y.im.toInt⟩

theorem output_packing_exact (cfg : FormatConfig) (x : Sample)
    (h : sampleFits cfg x) :
    decodeResult cfg (encodeResult cfg (circuitValue cfg x)) = circuitValue cfg x := by
  have hb := output_headroom cfg x h
  have hr : (BitVec.ofInt (realFormat cfg).width (circuitValue cfg x).re).toInt =
      (circuitValue cfg x).re :=
    BitVec.toInt_ofInt_eq_self (by simp [realFormat]) hb.1.1 hb.1.2
  have hi : (BitVec.ofInt (imagFormat cfg).width (circuitValue cfg x).im).toInt =
      (circuitValue cfg x).im :=
    BitVec.toInt_ofInt_eq_self (by simp [imagFormat]) hb.2.1 hb.2.2
  cases hy : circuitValue cfg x
  simp [decodeResult, encodeResult, hy] at hr hi ⊢
  exact ⟨hr, hi⟩

theorem raw_output_packing_exact (cfg : FormatConfig) (raw : RawSample cfg) :
    decodeResult cfg (encodeResult cfg (rawCircuitValue cfg raw)) =
      referenceValue cfg (decodeSample cfg raw) := by
  rw [← circuitValue_eq_referenceValue]
  exact output_packing_exact cfg (decodeSample cfg raw) (decodeSample_fits cfg raw)

theorem signed4_output_formats :
    realFormat zeroConfig = ⟨9, true, 0⟩ ∧ imagFormat zeroConfig = ⟨9, true, 0⟩ := by
  decide

theorem signedFour_valid : formatValid signedFour := by
  unfold formatValid
  decide

theorem zeroConfig_valid : configValid zeroConfig := by
  unfold configValid formatValid
  decide

theorem zeroConfig_zero_fits : sampleFits zeroConfig zeroSample :=
  zero_sample_fits zeroConfig

/-- CASPER-359. Every signed four-bit word tuple realizes all four products
and the conjugating result, including the most negative coefficient. -/
theorem signed4_conjugation_witness (raw : RawSample zeroConfig) :
    sampleFits zeroConfig (decodeSample zeroConfig raw) ∧
    mulStage (decodeSample zeroConfig raw) =
      ⟨raw.a.toInt * raw.c.toInt, raw.a.toInt * raw.d.toInt,
       raw.b.toInt * raw.c.toInt, raw.b.toInt * raw.d.toInt⟩ ∧
    rawCircuitValue zeroConfig raw =
      ⟨raw.a.toInt * raw.c.toInt + raw.b.toInt * raw.d.toInt,
       raw.b.toInt * raw.c.toInt - raw.a.toInt * raw.d.toInt⟩ := by
  exact ⟨decodeSample_fits _ _, rfl, circuitValue_zeroConfig _⟩

theorem signed4_headroom_witness :
    sampleFits zeroConfig ⟨-8, -8, -8, -8⟩ ∧
    circuitValue zeroConfig ⟨-8, -8, -8, -8⟩ = ⟨128, 0⟩ := by
  unfold sampleFits coefficientFits
  decide

theorem signed4_negative_witness :
    sampleFits zeroConfig ⟨-8, 7, 7, -8⟩ ∧
    circuitValue zeroConfig ⟨-8, 7, 7, -8⟩ = ⟨-112, -15⟩ := by
  unfold sampleFits coefficientFits
  decide

theorem signed4_eight_bits_insufficient :
    ¬ coefficientFits ⟨8, true, 0⟩ (circuitValue zeroConfig ⟨-8, -8, -8, -8⟩).re := by
  unfold coefficientFits
  decide

theorem width_not_source_gate :
    configValid ⟨⟨12, false, -3⟩, ⟨5, true, 2⟩, ⟨7, false, 1⟩, ⟨9, true, -1⟩⟩ := by
  unfold configValid formatValid
  decide

theorem heterogeneous_binary_point_witness :
    circuitValue
      ⟨⟨12, false, 0⟩, ⟨5, true, 1⟩, ⟨7, false, 2⟩, ⟨9, true, 4⟩⟩
      ⟨1, 2, 3, 4⟩ = ⟨32, 8⟩ := by
  decide

end Casper.Cmult4bitEmConj
