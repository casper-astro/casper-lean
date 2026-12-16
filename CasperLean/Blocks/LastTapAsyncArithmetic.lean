import CasperLean.Blocks.FirTapAsyncArithmetic
import CasperLean.Blocks.LastTapRealArithmetic

/-!
# Arithmetic and resolved configuration for `casper_library_pfbs/last_tap_async`

The raw integers are resolved mask values, not MATLAB expressions. `Legal` is
the explicit domain of this formal fixed-point adapter. The parent has empty defaults and the summing child defaults only its
block version. This validator is separate from the child mask checks. MATLAB expression evaluation, `num2str`
and `isvarname`, live callbacks, and vendor legality remain external boundaries.

The multiplier interpretation is full precision. The adder trees have exact
integer arithmetic under the explicitly resolved AddSub defaults; no desired
child correctness is assumed. Scaling and conversion preserve all three mask
rounding choices and saturation, including unsigned debug mode.
-/

namespace Casper.Blocks.LastTapAsync

inductive Quantization where
  | truncate
  | nearestAway
  | nearestEven
  deriving DecidableEq, Repr

/-- Exactly the three public mask choices, mapped to accepted arithmetic. -/
def sourceQuantization : Quantization → CasperLean.FirTapAsync.Quantization
  | .truncate => .truncate
  | .nearestAway => .nearestAway
  | .nearestEven => .nearestEven

structure RawConfig where
  totalTaps : Int
  dataInBits : Int
  dataOutBits : Int
  coeffBits : Int
  addLatency : Int
  multLatency : Int
  inputNum : Int
  debug : Bool
  async : Bool
  useHDL : Bool
  useEmbedded : Bool
  quantization : Quantization
  deriving DecidableEq, Repr

/-- Positive physical dimensions and nonnegative clock latencies. Negative
debug input numbers cannot form the source's `lasttapN` workspace prefix. The
MATLAB formatting/identifier check for raw values is a separate boundary. -/
def RawConfig.Legal (r : RawConfig) : Prop :=
  0 < r.totalTaps ∧ 0 < r.dataInBits ∧ 0 < r.dataOutBits ∧
  0 < r.coeffBits ∧ 0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧
  (r.debug = true → 0 ≤ r.inputNum)

instance rawConfigLegalDecidable (r : RawConfig) : Decidable r.Legal :=
  inferInstanceAs (Decidable (0 < r.totalTaps ∧ 0 < r.dataInBits ∧
    0 < r.dataOutBits ∧ 0 < r.coeffBits ∧ 0 ≤ r.addLatency ∧
    0 ≤ r.multLatency ∧ (r.debug = true → 0 ≤ r.inputNum)))

structure Config where
  raw : RawConfig
  legal : raw.Legal

/-- Total resolution of the formal numeric domain, retaining rejected integers. -/
def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

theorem resolve_isSome_iff (r : RawConfig) :
    (resolve r).isSome = true ↔ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) : resolve r = none ↔ ¬ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw = some c := by
  cases c with
  | mk raw legal => simp [resolve, legal]

theorem resolve_some_raw {r : RawConfig} {c : Config}
    (h : resolve r = some c) : c.raw = r := by
  by_cases hr : r.Legal
  · simp only [resolve, hr, ↓reduceDIte, Option.some.injEq] at h
    cases h
    rfl
  · simp [resolve, hr] at h

def RawConfig.Invalid (r : RawConfig) : Prop :=
  r.totalTaps ≤ 0 ∨ r.dataInBits ≤ 0 ∨ r.dataOutBits ≤ 0 ∨
  r.coeffBits ≤ 0 ∨ r.addLatency < 0 ∨ r.multLatency < 0 ∨
  (r.debug = true ∧ r.inputNum < 0)

theorem illegal_iff_invalid (r : RawConfig) : ¬ r.Legal ↔ r.Invalid := by
  unfold RawConfig.Legal RawConfig.Invalid
  cases r.debug <;> simp only [Bool.false_eq_true, false_implies,
    false_and, or_false, and_true, true_implies, true_and] <;> omega

theorem resolve_exists_iff (r : RawConfig) :
    (∃ c : Config, resolve r = some c) ↔ r.Legal := by
  constructor
  · rintro ⟨c, h⟩
    rw [← resolve_some_raw h]
    exact c.legal
  · intro h
    exact ⟨⟨r, h⟩, by simp [resolve, h]⟩

/-- All resolved integer inputs are classified, including zero/negative values;
the accepted and rejected sets are disjoint. No MATLAB error ordering is asserted. -/
theorem configurations_exhaustive (r : RawConfig) :
    ((∃ c : Config, resolve r = some c) ↔ r.Legal) ∧
    (resolve r = none ↔ r.Invalid) ∧
    (r.Legal ∨ r.Invalid) ∧ ¬ (r.Legal ∧ r.Invalid) := by
  refine ⟨resolve_exists_iff r, (resolve_none_iff r).trans (illegal_iff_invalid r), ?_, ?_⟩
  · by_cases h : r.Legal
    · exact Or.inl h
    · exact Or.inr ((illegal_iff_invalid r).mp h)
  · intro h
    exact ((illegal_iff_invalid r).mpr h.2) h.1

theorem legal_independent_flags (r : RawConfig) (async hdl embedded : Bool)
    (quantization : Quantization) :
    ({ r with async := async, useHDL := hdl, useEmbedded := embedded, quantization := quantization }).Legal ↔ r.Legal := Iff.rfl

/-- The exact number of ceil-halving stages. For positive sizes this is
`ceil(log2 n)`; each stage carries an odd residual input through one delay. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else ceilLog2 ((n + 1) / 2) + 1
termination_by n
decreasing_by omega

theorem ceilLog2_small (n : Nat) (h : n ≤ 1) : ceilLog2 n = 0 := by
  rw [ceilLog2]
  simp [h]

theorem ceilLog2_step (n : Nat) (h : 1 < n) :
    ceilLog2 n = ceilLog2 ((n + 1) / 2) + 1 := by
  rw [ceilLog2]
  simp [show ¬ n ≤ 1 by omega]

theorem ceilLog2_pos (n : Nat) (h : 1 < n) : 0 < ceilLog2 n := by
  rw [ceilLog2_step n h]
  omega

/-- All leaves fit the represented number of binary adder levels. -/
theorem size_le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n ≤ 1
      · rw [ceilLog2_small n hn]
        simpa using hn
      · have hn' : 1 < n := by omega
        have hm : (n + 1) / 2 < n := by omega
        have hi := ih ((n + 1) / 2) hm
        rw [ceilLog2_step n hn', Nat.pow_succ]
        omega

/-- No smaller number of binary levels suffices for a nontrivial size. -/
theorem pow_pred_ceilLog2_lt (n : Nat) (hn : 1 < n) :
    2 ^ (ceilLog2 n - 1) < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hm : (n + 1) / 2 < n := by omega
      rw [ceilLog2_step n hn, Nat.add_sub_cancel]
      by_cases hs : (n + 1) / 2 ≤ 1
      · rw [ceilLog2_small _ hs]
        simpa using hn
      · have hs' : 1 < (n + 1) / 2 := by omega
        have hi := ih ((n + 1) / 2) hm hs'
        have hp := ceilLog2_pos ((n + 1) / 2) hs'
        have he : ceilLog2 ((n + 1) / 2) =
            (ceilLog2 ((n + 1) / 2) - 1) + 1 := by omega
        rw [he, Nat.pow_succ]
        omega

theorem ceilLog2_boundaries :
    ceilLog2 0 = 0 ∧ ceilLog2 1 = 0 ∧ ceilLog2 2 = 1 ∧
    ceilLog2 3 = 2 ∧ ceilLog2 4 = 2 ∧ ceilLog2 5 = 3 ∧
    ceilLog2 7 = 3 ∧ ceilLog2 8 = 3 ∧ ceilLog2 9 = 4 := by
  simp [ceilLog2]

theorem ceilLog2_even (n : Nat) (h : 0 < n) :
    ceilLog2 (2 * n) = ceilLog2 n + 1 := by
  rw [ceilLog2_step _ (by omega), show (2 * n + 1) / 2 = n by omega]

theorem ceilLog2_odd (n : Nat) (h : 0 < n) :
    ceilLog2 (2 * n + 1) = ceilLog2 (n + 1) + 1 := by
  rw [ceilLog2_step _ (by omega), show (2 * n + 1 + 1) / 2 = n + 1 by omega]

theorem ceilLog2_power_two (k : Nat) : ceilLog2 (2 ^ k) = k := by
  induction k with
  | zero => exact ceilLog2_small 1 (by decide)
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2,
        ceilLog2_even _ (Nat.two_pow_pos _), ih]

namespace Config

def taps (c : Config) : Nat := c.raw.totalTaps.toNat
def dataWidth (c : Config) : Nat := c.raw.dataInBits.toNat
def coeffWidth (c : Config) : Nat := c.raw.coeffBits.toNat
def outputWidth (c : Config) : Nat := c.raw.dataOutBits.toNat
def productWidth (c : Config) : Nat := c.dataWidth + c.coeffWidth
def addDelay (c : Config) : Nat := c.raw.addLatency.toNat
def multDelay (c : Config) : Nat := c.raw.multLatency.toNat
def levels (c : Config) : Nat := ceilLog2 c.taps
def sourcePoint (c : Config) : Int :=
  (if c.raw.debug then 0 else (c.productWidth : Int) - 2) + 1 + c.levels
def outputPoint (c : Config) : Int :=
  if c.raw.debug then 0 else (c.outputWidth : Int) - 1
def format (c : Config) : CasperLean.FirTapAsync.WordFormat :=
  ⟨c.outputWidth, c.outputPoint, !c.raw.debug⟩

theorem taps_pos (c : Config) : 0 < c.taps := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [taps]
  omega

theorem dataWidth_pos (c : Config) : 0 < c.dataWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataWidth]
  omega

theorem coeffWidth_pos (c : Config) : 0 < c.coeffWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffWidth]
  omega

theorem outputWidth_pos (c : Config) : 0 < c.outputWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [outputWidth]
  omega

theorem productWidth_ge_two (c : Config) : 2 ≤ c.productWidth := by
  have hd := c.dataWidth_pos
  have hc := c.coeffWidth_pos
  simp only [productWidth]
  omega

theorem taps_eq_raw (c : Config) : (c.taps : Int) = c.raw.totalTaps := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [taps]
  omega

theorem dimensions_eq_raw (c : Config) :
    (c.dataWidth : Int) = c.raw.dataInBits ∧
    (c.coeffWidth : Int) = c.raw.coeffBits ∧
    (c.outputWidth : Int) = c.raw.dataOutBits ∧
    (c.addDelay : Int) = c.raw.addLatency ∧
    (c.multDelay : Int) = c.raw.multLatency := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataWidth, coeffWidth, outputWidth, addDelay, multDelay]
  omega

theorem taps_fit_levels (c : Config) : c.taps ≤ 2 ^ c.levels :=
  size_le_pow_ceilLog2 c.taps

theorem one_tap_levels (c : Config) (h : c.taps = 1) : c.levels = 0 := by
  simp only [levels, h]
  exact ceilLog2_small 1 (by decide)

theorem numeric_metadata (c : Config) :
    c.productWidth = c.dataWidth + c.coeffWidth ∧
    c.sourcePoint = (if c.raw.debug then 0 else (c.productWidth : Int) - 2) +
      1 + c.levels ∧
    c.format.width = c.outputWidth ∧
    c.format.point = c.outputPoint ∧ c.format.signed = !c.raw.debug := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Config

structure Pair where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def zeroPair : Pair := ⟨0, 0⟩
def addPair (x y : Pair) : Pair := ⟨x.re + y.re, x.im + y.im⟩

theorem addPair_assoc (x y z : Pair) :
    addPair (addPair x y) z = addPair x (addPair y z) := by
  cases x; cases y; cases z
  simp [addPair, Int.add_assoc]

theorem addPair_zero (x : Pair) : addPair x zeroPair = x := by
  cases x
  simp [addPair, zeroPair]

theorem zeroPair_add (x : Pair) : addPair zeroPair x = x := by
  cases x
  simp [addPair, zeroPair]

theorem addPair_comm (x y : Pair) : addPair x y = addPair y x := by
  cases x; cases y
  simp [addPair, Int.add_comm]

/-- A signed reinterpretation in normal mode, unsigned in debug mode. -/
def decodeWord (debug : Bool) (bits : BitVec width) : Int :=
  if debug then (bits.toNat : Int) else bits.toInt

/-- Decode an incoming word according to this family's resolved debug mode. -/
def decode (c : Config) (bits : BitVec width) : Int := decodeWord c.raw.debug bits

def tapPair (c : Config) (re im : BitVec c.productWidth) : Pair :=
  ⟨decode c re, decode c im⟩

/-- Complex buses are packed with real above imaginary, as both Concat nodes do. -/
def packComplex (re im : BitVec width) : BitVec (width + width) := re ++ im

def splitComplex (packed : BitVec (width + width)) : BitVec width × BitVec width :=
  (packed.extractLsb' width width, packed.extractLsb' 0 width)

theorem split_packComplex (re im : BitVec width) :
    splitComplex (packComplex re im) = (re, im) := by
  simp [splitComplex, packComplex, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]

theorem pack_splitComplex (packed : BitVec (width + width)) :
    packComplex (splitComplex packed).1 (splitComplex packed).2 = packed :=
  BitVec.extractLsb'_append_extractLsb'

/-- Full unsigned multiplication is defined on the physical product word. -/
def unsignedProduct (x : BitVec wd) (y : BitVec wc) : BitVec (wd + wc) :=
  BitVec.ofNat (wd + wc) (x.toNat * y.toNat)

theorem unsigned_product_lt (x : BitVec wd) (y : BitVec wc) :
    x.toNat * y.toNat < 2 ^ (wd + wc) := by
  have h₁ := Nat.mul_le_mul_left x.toNat (Nat.le_of_lt y.isLt)
  have h₂ := Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos wc)
  rw [Nat.pow_add]
  omega

theorem unsignedProduct_toNat (x : BitVec wd) (y : BitVec wc) :
    (unsignedProduct x y).toNat = x.toNat * y.toNat := by
  simp [unsignedProduct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (unsigned_product_lt x y)]

def productWord (debug : Bool) (x : BitVec wd) (y : BitVec wc) :
    BitVec (wd + wc) :=
  if debug then unsignedProduct x y else CasperLean.LastTapReal.fullProduct x y

theorem productWord_exact (debug : Bool) (x : BitVec wd) (y : BitVec wc) :
    decodeWord debug (productWord debug x y) = decodeWord debug x * decodeWord debug y := by
  cases debug with
  | false =>
      simp [decodeWord, productWord, CasperLean.LastTapReal.fullProduct_toInt]
  | true =>
      simp [decodeWord, productWord, unsignedProduct_toNat, Int.natCast_mul]

/-- Executable two-multiplier datapath, including physical full-width outputs. -/
def product (c : Config) (re im : BitVec c.dataWidth) (coeff : BitVec c.coeffWidth) : Pair :=
  ⟨decodeWord c.raw.debug (productWord c.raw.debug re coeff),
   decodeWord c.raw.debug (productWord c.raw.debug im coeff)⟩

/-- Independent integer arithmetic specification of both multiplier lanes. -/
def productSpec (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) : Pair :=
  ⟨decodeWord c.raw.debug re * decodeWord c.raw.debug coeff,
   decodeWord c.raw.debug im * decodeWord c.raw.debug coeff⟩

theorem product_exact (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) : product c re im coeff = productSpec c re im coeff := by
  simp [product, productSpec, productWord_exact]

/-- Scale changes the binary point without changing the integer accumulator. -/
def scaled (c : Config) (sum : Int) : CasperLean.FirTapAsync.Fixed :=
  ⟨sum, c.sourcePoint⟩

def quantizedCode (c : Config) (sum : Int) : Int :=
  CasperLean.FirTapAsync.rescaleCode (sourceQuantization c.raw.quantization)
    (scaled c sum) c.outputPoint

def convertLane (c : Config) (sum : Int) : Int :=
  CasperLean.FirTapAsync.overflowCode .saturate c.format (quantizedCode c sum)

def convertPair (c : Config) (sum : Pair) : Pair :=
  ⟨convertLane c sum.re, convertLane c sum.im⟩

/-- Independent explicit equation, with neither `convertLane` nor
`quantizedCode` on its right-hand side. -/
def conversionSpec (c : Config) (sum : Int) : Int :=
  max c.format.lower (min (c.format.upper - 1)
    (if c.sourcePoint ≤ c.outputPoint then
      sum * CasperLean.FirTapAsync.powerTwo (c.outputPoint - c.sourcePoint).toNat
    else
      CasperLean.FirTapAsync.roundDiv (sourceQuantization c.raw.quantization)
        sum (CasperLean.FirTapAsync.powerTwo (c.sourcePoint - c.outputPoint).toNat)))

theorem convertLane_exact (c : Config) (sum : Int) :
    convertLane c sum = conversionSpec c sum := by
  rw [convertLane, CasperLean.FirTapAsync.overflowCode_saturate_clamp]
  rfl

theorem convertLane_range (c : Config) (sum : Int) :
    c.format.lower ≤ convertLane c sum ∧ convertLane c sum < c.format.upper :=
  CasperLean.FirTapAsync.overflowCode_range .saturate c.format (quantizedCode c sum)

theorem convertPair_range (c : Config) (sum : Pair) :
    c.format.Contains (convertPair c sum).re ∧
    c.format.Contains (convertPair c sum).im :=
  ⟨convertLane_range c sum.re, convertLane_range c sum.im⟩

/-- Conversion results are encoded into their declared physical output width. -/
def encodeLane (c : Config) (code : Int) : BitVec c.outputWidth :=
  BitVec.ofInt c.outputWidth code

theorem decode_encodeLane (c : Config) (code : Int) (h : c.format.Contains code) :
    decode c (encodeLane c code) = code := by
  have hw := c.outputWidth_pos
  have hp : (2 : Int) ^ c.outputWidth = (2 : Int) ^ (c.outputWidth - 1) * 2 := by
    have he : c.outputWidth = (c.outputWidth - 1) + 1 := by omega
    calc
      (2 : Int) ^ c.outputWidth = (2 : Int) ^ ((c.outputWidth - 1) + 1) :=
        congrArg (fun n : Nat => (2 : Int) ^ n) he
      _ = (2 : Int) ^ (c.outputWidth - 1) * 2 := by rw [Int.pow_succ]
  have hh : (2 : Int) ^ c.outputWidth / 2 = (2 : Int) ^ (c.outputWidth - 1) := by
    rw [hp]
    omega
  cases hd : c.raw.debug with
  | false =>
      simp only [CasperLean.FirTapAsync.WordFormat.Contains,
        CasperLean.FirTapAsync.WordFormat.upper, CasperLean.FirTapAsync.WordFormat.lower,
        CasperLean.FirTapAsync.WordFormat.modulus, Config.format,
        CasperLean.FirTapAsync.powerTwo, hd, Bool.not_false, ↓reduceIte, hh] at h
      simp only [decode, decodeWord, hd, Bool.false_eq_true, ↓reduceIte, encodeLane]
      apply BitVec.toInt_ofInt_eq_self hw h.1
      rw [hp] at h
      omega
  | true =>
      simp only [CasperLean.FirTapAsync.WordFormat.Contains,
        CasperLean.FirTapAsync.WordFormat.upper, CasperLean.FirTapAsync.WordFormat.lower,
        CasperLean.FirTapAsync.WordFormat.modulus, Config.format,
        CasperLean.FirTapAsync.powerTwo, hd, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Int.zero_add] at h
      have hm : code % (2 ^ c.outputWidth : Nat) = code := by
        apply Int.emod_eq_of_lt h.1
        simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using h.2
      simp only [decode, decodeWord, hd, ↓reduceIte, encodeLane]
      rw [BitVec.toNat_ofInt, hm]
      omega

def packedOutput (c : Config) (sum : Pair) : BitVec (c.outputWidth + c.outputWidth) :=
  packComplex (encodeLane c (convertLane c sum.re)) (encodeLane c (convertLane c sum.im))

/-- Both packed output lanes decode exactly to the saturated converter results. -/
theorem packedOutput_exact (c : Config) (sum : Pair) :
    let lanes := splitComplex (packedOutput c sum)
    Pair.mk (decode c lanes.1) (decode c lanes.2) = convertPair c sum := by
  simp only [packedOutput, split_packComplex]
  rw [decode_encodeLane c _ (convertLane_range c sum.re),
    decode_encodeLane c _ (convertLane_range c sum.im)]
  rfl

/-- Before saturation, precision extension is exact multiplication by a power of two. -/
theorem quantizedCode_up_exact (c : Config) (sum : Int)
    (h : c.sourcePoint ≤ c.outputPoint) :
    quantizedCode c sum =
      sum * CasperLean.FirTapAsync.powerTwo (c.outputPoint - c.sourcePoint).toNat :=
  CasperLean.FirTapAsync.rescaleCode_up _ _ _ h

/-- Quantization error before saturation is strictly below one target unit,
for every input integer and all three mask modes, including negative inputs. -/
theorem quantizedCode_down_error (c : Config) (sum : Int)
    (h : c.outputPoint < c.sourcePoint) :
    let d := CasperLean.FirTapAsync.powerTwo (c.sourcePoint - c.outputPoint).toNat;
    -d < quantizedCode c sum * d - sum ∧ quantizedCode c sum * d - sum < d :=
  CasperLean.FirTapAsync.rescaleCode_down_error _ _ _ h

theorem convertLane_no_overflow (c : Config) (sum : Int)
    (h : c.format.Contains (quantizedCode c sum)) :
    convertLane c sum = quantizedCode c sum :=
  CasperLean.FirTapAsync.overflowCode_identity .saturate c.format _ h

theorem quantizedCode_zero (c : Config) : quantizedCode c 0 = 0 := by
  by_cases h : c.sourcePoint ≤ c.outputPoint
  · simp [quantizedCode, scaled, CasperLean.FirTapAsync.rescaleCode, h]
  · simp only [quantizedCode, scaled, CasperLean.FirTapAsync.rescaleCode,
      h, ↓reduceIte]
    rw [CasperLean.FirTapAsync.roundDiv_exact_of_divisible _ _ _
      (CasperLean.FirTapAsync.powerTwo_positive _) (by simp)]
    simp

theorem convertLane_zero (c : Config) : convertLane c 0 = 0 := by
  rw [convertLane, quantizedCode_zero]
  exact CasperLean.FirTapAsync.overflowCode_identity .saturate c.format 0
    c.format.zero_in_range

theorem convertPair_zero (c : Config) : convertPair c zeroPair = zeroPair := by
  simp [convertPair, zeroPair, convertLane_zero]

theorem conversionSpec_zero (c : Config) : conversionSpec c 0 = 0 := by
  rw [← convertLane_exact]
  exact convertLane_zero c

/-- The full post-conversion error includes the explicit saturation correction. -/
theorem convertLane_error_decomposition (c : Config) (sum d : Int) :
    convertLane c sum * d - sum =
      (quantizedCode c sum * d - sum) +
      (convertLane c sum - quantizedCode c sum) * d := by
  simp only [Int.sub_mul]
  omega

/-- Source library mask defaults; the parent initializer has no fallbacks. -/
def defaultRaw : RawConfig :=
  ⟨2, 8, 18, 8, 1, 2, 1, false, true, true, false, .truncate⟩

def defaultConfig : Config := ⟨defaultRaw, by decide⟩

theorem default_resolves : resolve defaultRaw = some defaultConfig :=
  resolve_config defaultConfig

/-- Productive domains for every positive size/width and every clock latency,
mode, technology pair and quantization, including one-bit and one-tap cases. -/
def standardConfig (tapPred dataPred outPred coeffPred add mult input : Nat)
    (debug async hdl embedded : Bool) (quantization : Quantization) : Config :=
  { raw := ⟨(tapPred : Int) + 1, (dataPred : Int) + 1, (outPred : Int) + 1,
      (coeffPred : Int) + 1, add, mult, input, debug, async, hdl, embedded,
      quantization⟩
    legal := by simp only [RawConfig.Legal]; omega }

theorem standard_resolves (tp dp op cp a m i : Nat)
    (debug async hdl embedded : Bool) (q : Quantization) :
    resolve (standardConfig tp dp op cp a m i debug async hdl embedded q).raw =
      some (standardConfig tp dp op cp a m i debug async hdl embedded q) := resolve_config _

theorem default_numeric_metadata :
    defaultConfig.taps = 2 ∧ defaultConfig.dataWidth = 8 ∧
    defaultConfig.coeffWidth = 8 ∧ defaultConfig.outputWidth = 18 ∧
    defaultConfig.levels = 1 ∧ defaultConfig.sourcePoint = 16 ∧
    defaultConfig.outputPoint = 17 := by
  simp [defaultConfig, defaultRaw, Config.taps, Config.dataWidth, Config.coeffWidth,
    Config.outputWidth, Config.productWidth, Config.levels, Config.sourcePoint,
    Config.outputPoint, ceilLog2]

theorem signed_and_unsigned_distinguish :
    decodeWord false (BitVec.ofNat 8 255) = -1 ∧ decodeWord true (BitVec.ofNat 8 255) = 255 ∧
    decodeWord false (productWord false (BitVec.ofNat 8 255) (BitVec.ofNat 8 2)) = -2 ∧
    decodeWord true (productWord true (BitVec.ofNat 8 255) (BitVec.ofNat 8 2)) = 510 := by decide

theorem minimum_signed_product :
    decodeWord false (productWord false (BitVec.ofNat 8 128) (BitVec.ofNat 8 128)) = 16384 := by decide

theorem one_bit_product :
    decodeWord false (productWord false (BitVec.ofNat 1 1) (BitVec.ofNat 1 1)) = 1 ∧
    decodeWord true (productWord true (BitVec.ofNat 1 1) (BitVec.ofNat 1 1)) = 1 := by decide

theorem all_rounding_modes_distinguished :
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .truncate) (-1) 2 = -1 ∧
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .nearestAway) (-1) 2 = -1 ∧
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .nearestEven) (-1) 2 = 0 ∧
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .truncate) 3 2 = 1 ∧
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .nearestAway) 3 2 = 2 ∧
    CasperLean.FirTapAsync.roundDiv (sourceQuantization .nearestEven) 5 2 = 2 := by decide

theorem saturation_witnesses :
    CasperLean.FirTapAsync.overflowCode .saturate ⟨3, 0, true⟩ 8 = 3 ∧
    CasperLean.FirTapAsync.overflowCode .saturate ⟨3, 0, true⟩ (-8) = -4 ∧
    CasperLean.FirTapAsync.overflowCode .saturate ⟨3, 0, false⟩ 8 = 7 ∧
    CasperLean.FirTapAsync.overflowCode .saturate ⟨3, 0, false⟩ (-1) = 0 := by decide

theorem zero_taps_rejected : resolve { defaultRaw with totalTaps := 0 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem negative_taps_rejected : resolve { defaultRaw with totalTaps := -1 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem nonpositive_widths_rejected :
    resolve { defaultRaw with dataInBits := 0 } = none ∧
    resolve { defaultRaw with coeffBits := -1 } = none ∧
    resolve { defaultRaw with dataOutBits := 0 } = none := by
  constructor
  · apply (resolve_none_iff _).mpr; decide
  constructor <;> apply (resolve_none_iff _).mpr <;> decide

theorem negative_latencies_rejected :
    resolve { defaultRaw with addLatency := -1 } = none ∧
    resolve { defaultRaw with multLatency := -1 } = none := by
  constructor <;> apply (resolve_none_iff _).mpr <;> decide

theorem debug_negative_input_rejected :
    resolve { defaultRaw with debug := true, inputNum := -1 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem ordinary_negative_input_legal :
    ({ defaultRaw with inputNum := -1 }).Legal := by decide

end Casper.Blocks.LastTapAsync
