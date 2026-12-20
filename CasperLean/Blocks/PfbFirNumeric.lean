import CasperLean.Blocks.LastTapArithmetic
import CasperLean.Blocks.LastTapTree

/-!
# PFB FIR arithmetic after the parent initializer's overrides

The accepted last-tap arithmetic supplies exact signed multiplication, the three
independently specified quantizers, and complex packing.  For `T ≥ 2`, the
parent changes every adder to a fixed signed width with Wrap overflow, changes
the scale to `-bit_growth`, and sets the final converters to Saturate.  For
`T = 1` (CASPER-220), the singleton datapath bypasses the adder tree and feeds
each full-precision multiplier directly into Scale (`-bit_growth`) and Convert
(Saturate).  Under fixed CASPER-065 (`BitWidthOut - 1 >= adder_bin_pt_out + bit_growth`),
forced truncation occurs only when `scaleShift ≤ 0` (no fractional bits
discarded), so conversion always agrees with the user's selected rounding mode.
-/

namespace Casper.PfbFir.Numeric

abbrev Quantization := CasperLean.LastTap.Quantization
abbrev ComplexWord := CasperLean.LastTap.ComplexWord

open CasperLean.LastTap

/-- Ceiling of a nonnegative rational gain given by an exact numerator and
positive common denominator.  The zero-denominator extension is not a gain. -/
def ceilingRatio (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

theorem ceiling_ratio_le_iff (numerator denominator bound : Nat)
    (positive : 0 < denominator) :
    ceilingRatio numerator denominator ≤ bound ↔ numerator ≤ denominator * bound := by
  unfold ceilingRatio
  rw [Nat.div_le_iff_le_mul positive, Nat.mul_comm bound denominator]
  omega

theorem numerator_le_pow_iff (numerator denominator exponent : Nat)
    (positive : 0 < denominator) :
    numerator ≤ denominator * 2 ^ exponent ↔
      ceilingRatio numerator denominator ≤ 2 ^ exponent :=
  (ceiling_ratio_le_iff numerator denominator _ positive).symm

/-- Exact max(0,ceil(log2(gain))) on a nonnegative resolved rational. -/
def ratioGrowth (numerator denominator : Nat) : Nat :=
  Tree.ceilDepth (ceilingRatio numerator denominator)

theorem ratio_growth_le_iff (numerator denominator exponent : Nat)
    (positive : 0 < denominator) :
    ratioGrowth numerator denominator ≤ exponent ↔ numerator ≤ denominator * 2 ^ exponent :=
  (Tree.ceilDepth_le_iff _ exponent).trans
    (ceiling_ratio_le_iff numerator denominator _ positive)

theorem ratio_growth_minimum (numerator denominator : Nat) (positive : 0 < denominator) :
    numerator ≤ denominator * 2 ^ ratioGrowth numerator denominator ∧
      ∀ k, numerator ≤ denominator * 2 ^ k → ratioGrowth numerator denominator ≤ k := by
  exact ⟨(ratio_growth_le_iff numerator denominator _ positive).mp (Nat.le_refl _),
    fun k h => (ratio_growth_le_iff numerator denominator k positive).mpr h⟩

theorem ratio_growth_zero_iff (numerator denominator : Nat) (positive : 0 < denominator) :
    ratioGrowth numerator denominator = 0 ↔ numerator ≤ denominator := by
  have h := ratio_growth_le_iff numerator denominator 0 positive
  simpa using h

/-- Signed two's-complement modular reduction; internal width zero is total. -/
def wrap (width : Nat) (x : Int) : Int := x.bmod (2 ^ width)

@[simp] theorem wrap_zero (width : Nat) : wrap width 0 = 0 := by
  simp [wrap]

@[simp] theorem wrap_idempotent (width : Nat) (x : Int) :
    wrap width (wrap width x) = wrap width x := by
  simp [wrap]

theorem wrap_add_left (width : Nat) (x y : Int) :
    wrap width (wrap width x + y) = wrap width (x + y) := by
  exact Int.bmod_add_bmod

theorem wrap_add_right (width : Nat) (x y : Int) :
    wrap width (x + wrap width y) = wrap width (x + y) := by
  exact Int.add_bmod_bmod

theorem wrap_add_both (width : Nat) (x y : Int) :
    wrap width (wrap width x + wrap width y) = wrap width (x + y) := by
  rw [wrap_add_left, wrap_add_right]

theorem wrap_ofInt (width : Nat) (x : Int) :
    (BitVec.ofInt width x).toInt = wrap width x := BitVec.toInt_ofInt x

theorem wrap_bounds (width : Nat) (x : Int) :
    -(2 : Int) ^ (width - 1) ≤ wrap width x ∧
    wrap width x < (2 : Int) ^ (width - 1) := by
  rw [← wrap_ofInt]
  exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

theorem wrap_of_bounds (width : Nat) (positive : 0 < width) (x : Int)
    (lower : -(2 : Int) ^ (width - 1) ≤ x)
    (upper : x < (2 : Int) ^ (width - 1)) : wrap width x = x := by
  rw [← wrap_ofInt]
  exact BitVec.toInt_ofInt_eq_self positive lower upper

/-- Modular replacement is valid for every lane of the independent ordered sum. -/
theorem sum_wrap_congr (width n : Nat) (x y : Nat → Int)
    (same : ∀ lane, lane < n → wrap width (x lane) = wrap width (y lane)) :
    wrap width (Tree.sumFirst n x) = wrap width (Tree.sumFirst n y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [Tree.sumFirst]
    calc
      wrap width (x 0 + Tree.sumFirst n (fun lane => x (lane + 1))) =
          wrap width (wrap width (x 0) +
            wrap width (Tree.sumFirst n (fun lane => x (lane + 1)))) :=
        (wrap_add_both width _ _).symm
      _ = wrap width (wrap width (y 0) +
            wrap width (Tree.sumFirst n (fun lane => y (lane + 1)))) := by
        rw [same 0 (by omega), ih _ _ (fun lane hl => same (lane + 1) (by omega))]
      _ = wrap width (y 0 + Tree.sumFirst n (fun lane => y (lane + 1))) :=
        wrap_add_both width _ _

/-- An AddSub wraps its pair.  The last odd singleton is only a wire. -/
def pair (width n : Nat) (x : Nat → Int) (lane : Nat) : Int :=
  if 2 * lane + 1 < n then wrap width (x (2 * lane) + x (2 * lane + 1))
  else x (2 * lane)

theorem pair_mod (width n : Nat) (x : Nat → Int) (lane : Nat) :
    wrap width (pair width n x lane) = wrap width (Tree.pair n x lane) := by
  unfold pair Tree.pair
  split <;> simp_all

theorem pair_sum_mod (width n : Nat) (x : Nat → Int) :
    wrap width (Tree.sumFirst ((n + 1) / 2) (pair width n x)) =
      wrap width (Tree.sumFirst n x) := by
  rw [sum_wrap_congr width _ _ (Tree.pair n x)
    (fun lane _ => pair_mod width n x lane), Tree.pair_sum]

/-- Finite register primitives are attached to all adders and odd-lane delays. -/
def stage (width n latency : Nat) (x : Nat → Nat → Int) (lane t : Nat) : Int :=
  Pipeline.delay latency 0 (fun s => pair width n (fun i => x i s) lane) t

theorem stage_adder (width n latency : Nat) (x : Nat → Nat → Int) (lane t : Nat)
    (present : 2 * lane + 1 < n) :
    stage width n latency x lane t =
      Pipeline.delay latency 0
        (fun s => wrap width (x (2 * lane) s + x (2 * lane + 1) s)) t := by
  simp [stage, pair, present]

theorem stage_singleton (width n latency : Nat) (x : Nat → Nat → Int) (lane t : Nat)
    (absent : ¬ 2 * lane + 1 < n) :
    stage width n latency x lane t = Pipeline.delay latency 0 (x (2 * lane)) t := by
  simp [stage, pair, absent]

theorem stage_sum_mod (width n latency : Nat) (x : Nat → Nat → Int) (t : Nat) :
    wrap width (Tree.sumFirst ((n + 1) / 2)
      (fun lane => stage width n latency x lane t)) =
      Pipeline.delay latency 0
        (fun s => wrap width (Tree.sumFirst n (fun lane => x lane s))) t := by
  simp only [stage, Pipeline.delay_eq]
  by_cases filled : latency ≤ t
  · simp only [filled, ↓reduceIte]
    exact pair_sum_mod width n _
  · simp [filled]

/-- Actual source-shaped adjacent-pair tree.  A one-lane tree (`T = 1`,
CASPER-220) is a wire carrying the full product with no adder wrap; zero lanes
is an internal total-model sentinel. -/
def execute (width n latency : Nat) (x : Nat → Nat → Int) (t : Nat) : Int :=
  if h : n ≤ 1 then
    if n = 0 then 0 else x 0 t
  else execute width ((n + 1) / 2) latency (stage width n latency x) t
termination_by n
decreasing_by omega

theorem execute_step (width n latency : Nat) (x : Nat → Nat → Int) (t : Nat)
    (nontrivial : ¬ n ≤ 1) :
    execute width n latency x t =
      execute width ((n + 1) / 2) latency (stage width n latency x) t := by
  rw [execute]
  simp only [nontrivial, ↓reduceDIte]

theorem execute_one (width latency : Nat) (x : Nat → Nat → Int) (t : Nat) :
    execute width 1 latency x t = x 0 t := by
  simp [execute]

/-- Tree output value before Scale/Convert: wrapped to `adderBits` when an
adder tree is present (`n ≥ 2`), and exact full product when `n = 1`. -/
def treeResult (width n : Nat) (sum : Int) : Int :=
  if 2 ≤ n then wrap width sum else sum

/-- Each internal modular reduction preserves the complete sum modulo the
configured adder width, for arbitrary data histories and arbitrary latency. -/
theorem execute_mod (width n : Nat) (positive : 0 < n) (latency : Nat)
    (x : Nat → Nat → Int) (t : Nat) :
    wrap width (execute width n latency x t) =
      Pipeline.delay (Tree.ceilDepth n * latency) 0
        (fun s => wrap width (Tree.sumFirst n (fun lane => x lane s))) t := by
  by_cases small : n ≤ 1
  · have one : n = 1 := by omega
    subst n
    simp [execute, Tree.ceilDepth, Tree.sumFirst, Pipeline.delay_eq]
  · have nextPositive : 0 < (n + 1) / 2 := by omega
    rw [execute_step width n latency x t small,
      execute_mod width ((n + 1) / 2) nextPositive latency (stage width n latency x) t]
    have stages : (fun s => wrap width (Tree.sumFirst ((n + 1) / 2)
        (fun lane => stage width n latency x lane s))) =
        Pipeline.delay latency 0
          (fun s => wrap width (Tree.sumFirst n (fun lane => x lane s))) := by
      funext s
      exact stage_sum_mod width n latency x s
    rw [stages, Pipeline.delay_add, Tree.ceilDepth_step n small]
    simp [Nat.add_mul]
termination_by n
decreasing_by omega

/-- Every nontrivial tree ends at an actual fixed-width adder, so its output
is already a signed word; an odd internal bypass cannot escape the final adder. -/
theorem execute_normalized (width n latency : Nat) (two : 2 ≤ n)
    (x : Nat → Nat → Int) (t : Nat) :
    wrap width (execute width n latency x t) = execute width n latency x t := by
  have nonsmall : ¬ n ≤ 1 := by omega
  by_cases nextSmall : (n + 1) / 2 ≤ 1
  · have hn : n = 2 := by omega
    subst n
    rw [execute_step width 2 latency x t (by decide)]
    simp only [show (2 + 1) / 2 = 1 from rfl, execute_one]
    simp only [stage, Pipeline.delay_eq]
    split
    · simp [pair]
    · simp
  · rw [execute_step width n latency x t nonsmall]
    exact execute_normalized width ((n + 1) / 2) latency (by omega)
      (stage width n latency x) t
termination_by n
decreasing_by omega

/-- Principal adder contract for `2 ≤ n`: no ideal-width or no-overflow assumption. -/
theorem execute_correct (width n latency : Nat) (two : 2 ≤ n)
    (x : Nat → Nat → Int) (t : Nat) :
    execute width n latency x t =
      if Tree.ceilDepth n * latency ≤ t then
        wrap width (Tree.sumFirst n (fun lane => x lane (t - Tree.ceilDepth n * latency)))
      else 0 := by
  calc
    execute width n latency x t = wrap width (execute width n latency x t) :=
      (execute_normalized width n latency two x t).symm
    _ = _ := by
      rw [execute_mod width n (by omega) latency x t, Pipeline.delay_eq]

/-- Unified adder/singleton contract for every `1 ≤ n` (CASPER-220): `n = 1`
preserves the exact full-precision product without adder wrap; `n ≥ 2` wraps
the ordered sum at `width`. -/
theorem execute_correct_pos (width n latency : Nat) (pos : 1 ≤ n)
    (x : Nat → Nat → Int) (t : Nat) :
    execute width n latency x t =
      if Tree.ceilDepth n * latency ≤ t then
        treeResult width n (Tree.sumFirst n (fun lane => x lane (t - Tree.ceilDepth n * latency)))
      else 0 := by
  by_cases htwo : 2 ≤ n
  · simp only [treeResult, htwo, ↓reduceIte]
    exact execute_correct width n latency htwo x t
  · have hone : n = 1 := by omega
    subst n
    rw [Tree.ceilDepth_small 1 (by decide)]
    simp [execute, treeResult, Tree.sumFirst]

theorem execute_delivery (width n latency : Nat) (two : 2 ≤ n)
    (x : Nat → Nat → Int) (event : Nat) :
    execute width n latency x (event + Tree.ceilDepth n * latency) =
      wrap width (Tree.sumFirst n (fun lane => x lane event)) := by
  rw [execute_correct width n latency two]
  simp

/-- The parent's final output conversion uses signed saturation (`Saturate`),
clamping `rescale mode shift x` into `[-(2^(width-1)), 2^(width-1)-1]`. -/
def convert (mode : Quantization) (width : Nat) (shift x : Int) : BitVec width :=
  CasperLean.LastTap.convert mode width shift x

/-- Total signed clamp matching `(BitVec.ofInt width (saturate width z)).toInt`:
agrees with `CasperLean.LastTap.clamp width z` on every physical width `0 < width`,
and returns `0` at internal sentinel `width = 0`. -/
def clampOut (width : Nat) (z : Int) : Int :=
  if width = 0 then 0 else CasperLean.LastTap.clamp width z

@[simp] theorem clampOut_pos {width : Nat} (positive : 0 < width) (z : Int) :
    clampOut width z = CasperLean.LastTap.clamp width z := by
  simp [clampOut, Nat.ne_of_gt positive]

def Converted (mode : Quantization) (width : Nat) (shift x : Int)
    (bits : BitVec width) : Prop :=
  ∃ z, CasperLean.LastTap.Scaled mode shift x z ∧ bits.toInt = clampOut width z

theorem convert_toInt (mode : Quantization) (width : Nat) (shift x : Int) :
    (convert mode width shift x).toInt =
      clampOut width (CasperLean.LastTap.rescale mode shift x) := by
  by_cases h0 : width = 0
  · subst h0
    rw [BitVec.eq_nil (convert mode 0 shift x)]
    rfl
  · have hpos : 0 < width := Nat.pos_of_ne_zero h0
    rw [clampOut_pos hpos]
    exact CasperLean.LastTap.convert_toInt mode hpos shift x

theorem convert_toInt_clamp (mode : Quantization) {width : Nat}
    (positive : 0 < width) (shift x : Int) :
    (convert mode width shift x).toInt =
      CasperLean.LastTap.clamp width (CasperLean.LastTap.rescale mode shift x) := by
  rw [convert_toInt, clampOut_pos positive]

theorem converted_iff_lastTap (mode : Quantization) {width : Nat}
    (positive : 0 < width) (shift x : Int) (bits : BitVec width) :
    Converted mode width shift x bits ↔
      CasperLean.LastTap.Converted mode width shift x bits := by
  simp [Converted, CasperLean.LastTap.Converted, clampOut_pos positive]

theorem convert_refines (mode : Quantization) (width : Nat) (shift x : Int) :
    Converted mode width shift x (convert mode width shift x) :=
  ⟨CasperLean.LastTap.rescale mode shift x,
    CasperLean.LastTap.rescale_contract mode shift x, convert_toInt mode width shift x⟩

theorem converted_unique {mode : Quantization} {width : Nat} {shift x : Int}
    {a b : BitVec width} (ha : Converted mode width shift x a)
    (hb : Converted mode width shift x b) : a = b := by
  rcases ha with ⟨za, hza, ha⟩
  rcases hb with ⟨zb, hzb, hb⟩
  have hz := CasperLean.LastTap.scaled_unique hza hzb
  apply BitVec.toInt_inj.mp
  rw [ha, hb, hz]

@[simp] theorem convert_zero (mode : Quantization) (width : Nat) (shift : Int) :
    convert mode width shift 0 = 0 :=
  CasperLean.LastTap.convert_zero mode width shift

/-- Explicit signed saturation bounds `[-2^(width-1), 2^(width-1)-1]` on `convert`. -/
theorem convert_saturation_bounds (mode : Quantization) {width : Nat}
    (positive : 0 < width) (shift x : Int) :
    -(2 : Int) ^ (width - 1) ≤ (convert mode width shift x).toInt ∧
    (convert mode width shift x).toInt ≤ (2 : Int) ^ (width - 1) - 1 := by
  rw [convert_toInt_clamp mode positive, ← CasperLean.LastTap.saturate_eq_clamp]
  simpa [CasperLean.LastTap.signedLow, CasperLean.LastTap.signedHigh] using
    CasperLean.LastTap.saturate_range width (CasperLean.LastTap.rescale mode shift x)

/-- Positive `+full_scale` saturation: when post-scale rounding reaches or exceeds
`+2^(width-1)` (such as `+1.0` in `Fix_W_{W-1}`), `convert` saturates to
`+2^(width-1) - 1` instead of wrapping to `-2^(width-1)`. -/
theorem convert_positive_full_scale_saturates (mode : Quantization) {width : Nat}
    (positive : 0 < width) (shift x : Int)
    (hover : (2 : Int) ^ (width - 1) ≤ CasperLean.LastTap.rescale mode shift x) :
    (convert mode width shift x).toInt = (2 : Int) ^ (width - 1) - 1 := by
  rw [convert_toInt_clamp mode positive, ← CasperLean.LastTap.saturate_eq_clamp]
  have hp : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  unfold CasperLean.LastTap.saturate CasperLean.LastTap.signedLow CasperLean.LastTap.signedHigh
  split <;> (try split) <;> omega

theorem convert_positive_full_scale_no_sign_inversion (mode : Quantization) {width : Nat}
    (hwidth : 1 < width) (shift x : Int)
    (hover : (2 : Int) ^ (width - 1) ≤ CasperLean.LastTap.rescale mode shift x) :
    (convert mode width shift x).toInt = (2 : Int) ^ (width - 1) - 1 ∧
    0 < (convert mode width shift x).toInt ∧
    (convert mode width shift x).toInt ≠ -(2 : Int) ^ (width - 1) := by
  have hsat := convert_positive_full_scale_saturates mode (by omega) shift x hover
  have hp : 2 ≤ (2 : Int) ^ (width - 1) := by
    have h1 : (2 : Int) ^ 1 ≤ (2 : Int) ^ (width - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (show 1 ≤ width - 1 by omega)
    simpa using h1
  refine ⟨hsat, ?_, ?_⟩ <;> omega

/-- Negative `-full_scale` saturation: values at or below `-2^(width-1)` clamp to `-2^(width-1)`. -/
theorem convert_negative_full_scale_saturates (mode : Quantization) {width : Nat}
    (positive : 0 < width) (shift x : Int)
    (hunder : CasperLean.LastTap.rescale mode shift x ≤ -(2 : Int) ^ (width - 1)) :
    (convert mode width shift x).toInt = -(2 : Int) ^ (width - 1) := by
  rw [convert_toInt_clamp mode positive, ← CasperLean.LastTap.saturate_eq_clamp]
  have hp : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  unfold CasperLean.LastTap.saturate CasperLean.LastTap.signedLow CasperLean.LastTap.signedHigh
  split <;> (try split) <;> omega

/-- Every signed format has an exactly representable negative endpoint.
Changing the fractional scale from W-1 to O-1 preserves that physical value,
for all three quantizers and for both narrowing and widening conversion. -/
theorem rescale_signed_minimum (mode : Quantization) (inputWidth outputWidth : Nat)
    (inputPositive : 0 < inputWidth) (outputPositive : 0 < outputWidth) :
    CasperLean.LastTap.rescale mode ((inputWidth : Int) - (outputWidth : Int))
      (-(2 : Int) ^ (inputWidth - 1)) = -(2 : Int) ^ (outputWidth - 1) := by
  by_cases narrowing : outputWidth ≤ inputWidth
  · have shift : 0 ≤ (inputWidth : Int) - (outputWidth : Int) := by omega
    have discard : ((inputWidth : Int) - (outputWidth : Int)).toNat =
        inputWidth - outputWidth := by omega
    have exponent : inputWidth - 1 = (outputWidth - 1) + (inputWidth - outputWidth) := by omega
    have scale : -(2 : Int) ^ (inputWidth - 1) =
        (-(2 : Int) ^ (outputWidth - 1)) * (2 : Int) ^ (inputWidth - outputWidth) := by
      simp [exponent, Int.pow_add, Int.neg_mul]
    simp only [CasperLean.LastTap.rescale, shift, ↓reduceIte, discard]
    rw [scale, CasperLean.LastTap.quantize_exact_multiple]
  · have shift : ¬ 0 ≤ (inputWidth : Int) - (outputWidth : Int) := by omega
    have addBits : (-((inputWidth : Int) - (outputWidth : Int))).toNat =
        outputWidth - inputWidth := by omega
    have exponent : outputWidth - 1 = (inputWidth - 1) + (outputWidth - inputWidth) := by omega
    simp only [CasperLean.LastTap.rescale, shift, ↓reduceIte, addBits]
    simp [exponent, Int.pow_add, Int.neg_mul]

theorem convert_signed_minimum (mode : Quantization) (inputWidth outputWidth : Nat)
    (inputPositive : 0 < inputWidth) (outputPositive : 0 < outputWidth) :
    (convert mode outputWidth ((inputWidth : Int) - (outputWidth : Int))
      (-(2 : Int) ^ (inputWidth - 1))).toInt = -(2 : Int) ^ (outputWidth - 1) := by
  apply convert_negative_full_scale_saturates mode outputPositive
  rw [rescale_signed_minimum mode inputWidth outputWidth inputPositive outputPositive]
  exact Int.le_refl _

theorem every_numeric_format_nonzero (mode : Quantization) (inputWidth outputWidth : Nat)
    (inputPositive : 0 < inputWidth) (outputPositive : 0 < outputWidth) :
    convert mode outputWidth ((inputWidth : Int) - (outputWidth : Int))
      (-(2 : Int) ^ (inputWidth - 1)) ≠ 0 := by
  intro zero
  have h := convert_signed_minimum mode inputWidth outputWidth inputPositive outputPositive
  rw [zero] at h
  have positive : 0 < (2 : Int) ^ (outputWidth - 1) := Int.pow_pos (by decide)
  have zero_toInt : (0 : BitVec outputWidth).toInt = 0 := by simp
  rw [zero_toInt] at h
  omega

/-- Fixed parent branch (`pfb_fir_init.m:152-156`, CASPER-065):
`if BitWidthOut - 1 >= adder_bin_pt_out + bit_growth, conv_quant = 'Truncate'; end`.
Because `outputWidth ≥ 0`, `(outputWidth : Int) - 1 ≥ productBP + growth` holds
iff `productBP + growth + 1 ≤ outputWidth`, iff `scaleShift ≤ 0`. -/
def selectedQuantization (mode : Quantization) (productBP growth outputWidth : Nat) : Quantization :=
  if productBP + growth + 1 ≤ outputWidth then .truncate else mode

def scaleShift (productBP growth outputWidth : Nat) : Int :=
  (productBP : Int) + (growth : Int) - ((outputWidth : Int) - 1)

def adderWidth (productBP growth : Nat) : Nat := growth + 1 + productBP

theorem source_width_and_shift (productBP growth outputWidth : Nat) :
    0 < adderWidth productBP growth ∧
    (adderWidth productBP growth : Int) - 1 = (productBP : Int) + (growth : Int) ∧
    scaleShift productBP growth outputWidth =
      (adderWidth productBP growth : Int) - (outputWidth : Int) := by
  simp only [adderWidth, scaleShift]
  omega

theorem selected_quantization_matlab_iff (productBP growth outputWidth : Nat) :
    productBP + growth + 1 ≤ outputWidth ↔
      (productBP : Int) + (growth : Int) ≤ (outputWidth : Int) - 1 := by
  omega

theorem selected_quantization_nonpos_shift_iff (productBP growth outputWidth : Nat) :
    productBP + growth + 1 ≤ outputWidth ↔ scaleShift productBP growth outputWidth ≤ 0 := by
  unfold scaleShift
  omega

theorem selected_quantization_partition (mode : Quantization) (productBP growth outputWidth : Nat) :
    (scaleShift productBP growth outputWidth ≤ 0 ∧
      selectedQuantization mode productBP growth outputWidth = .truncate) ∨
    (0 < scaleShift productBP growth outputWidth ∧
      selectedQuantization mode productBP growth outputWidth = mode) := by
  by_cases h : productBP + growth + 1 ≤ outputWidth
  · exact Or.inl ⟨(selected_quantization_nonpos_shift_iff productBP growth outputWidth).1 h,
      by simp [selectedQuantization, h]⟩
  · have hpos : 0 < scaleShift productBP growth outputWidth := by
      unfold scaleShift; omega
    exact Or.inr ⟨hpos, by simp [selectedQuantization, h]⟩

/-- Positive CASPER-065 contract: whenever any fractional bits are discarded
(`0 < scaleShift`), the user's requested rounding mode is preserved. -/
theorem selected_quantization_preserves_rounding (mode : Quantization)
    (productBP growth outputWidth : Nat)
    (hdiscard : 0 < scaleShift productBP growth outputWidth) :
    selectedQuantization mode productBP growth outputWidth = mode := by
  have hnot : ¬ productBP + growth + 1 ≤ outputWidth := by
    rw [selected_quantization_nonpos_shift_iff]
    omega
  simp [selectedQuantization, hnot]

/-- Universal CASPER-065 soundness: forcing `'Truncate'` only at `scaleShift ≤ 0`
never alters the numerical conversion result for any rounding mode, format,
growth, or value. -/
theorem selected_quantization_convert_eq (mode : Quantization)
    (productBP growth outputWidth : Nat) (x : Int) :
    convert (selectedQuantization mode productBP growth outputWidth) outputWidth
      (scaleShift productBP growth outputWidth) x =
      convert mode outputWidth (scaleShift productBP growth outputWidth) x := by
  rcases selected_quantization_partition mode productBP growth outputWidth with
    ⟨hnonpos, htrunc⟩ | ⟨_, hmode⟩
  · rw [htrunc]
    unfold convert CasperLean.LastTap.convert
    congr 2
    unfold CasperLean.LastTap.rescale
    by_cases hzero : 0 ≤ scaleShift productBP growth outputWidth
    · have h0 : scaleShift productBP growth outputWidth = 0 := by omega
      simp only [h0, Int.le_refl, ↓reduceIte, Int.toNat_zero]
      have h1 : ∀ m, CasperLean.LastTap.quantize m x 0 = x := by
        intro m
        simpa using CasperLean.LastTap.quantize_exact_multiple m x 0
      rw [h1 .truncate, h1 mode]
    · simp [hzero]
  · rw [hmode]

theorem auto_width_zero_shift (mode : Quantization) (productBP growth : Nat) :
    scaleShift productBP growth (adderWidth productBP growth) = 0 ∧
    selectedQuantization mode productBP growth (adderWidth productBP growth) = .truncate := by
  unfold scaleShift selectedQuantization adderWidth
  constructor
  · omega
  · simp [show productBP + growth + 1 ≤ growth + 1 + productBP by omega]

/-- One physical component: wrapped adder tree (`n ≥ 2`) or direct product
(`n = 1`), source Scale, saturating Convert, and the converter's separate
add-latency register pipeline. -/
def component (adderBits n latency outputWidth : Nat) (mode : Quantization)
    (shift : Int) (x : Nat → Nat → Int) (t : Nat) : BitVec outputWidth :=
  Pipeline.delay latency 0
    (fun s => convert mode outputWidth shift (execute adderBits n latency x s)) t

theorem component_correct_pos (adderBits n latency outputWidth : Nat) (pos : 1 ≤ n)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n latency outputWidth mode shift x t =
      if Tree.ceilDepth n * latency + latency ≤ t then
        convert mode outputWidth shift
          (treeResult adderBits n (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * latency + latency)))))
      else 0 := by
  simp only [component, Pipeline.delay_eq]
  by_cases filled : Tree.ceilDepth n * latency + latency ≤ t
  · have first : latency ≤ t := by omega
    have treeFilled : Tree.ceilDepth n * latency ≤ t - latency := by omega
    simp only [filled, first, ↓reduceIte, execute_correct_pos adderBits n latency pos,
      treeFilled]
    have sub : t - latency - Tree.ceilDepth n * latency =
        t - (Tree.ceilDepth n * latency + latency) := by omega
    rw [sub]
  · by_cases first : latency ≤ t
    · have treeEmpty : ¬ Tree.ceilDepth n * latency ≤ t - latency := by omega
      simp [filled, first, execute_correct_pos adderBits n latency pos, treeEmpty]
    · simp [filled, first]

theorem component_correct (adderBits n latency outputWidth : Nat) (two : 2 ≤ n)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n latency outputWidth mode shift x t =
      if Tree.ceilDepth n * latency + latency ≤ t then
        convert mode outputWidth shift
          (wrap adderBits (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * latency + latency)))))
      else 0 := by
  rw [component_correct_pos adderBits n latency outputWidth (by omega)]
  simp [treeResult, two]

theorem component_correct_one (adderBits latency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    component adderBits 1 latency outputWidth mode shift x t =
      if latency ≤ t then
        convert mode outputWidth shift (x 0 (t - latency))
      else 0 := by
  rw [component_correct_pos adderBits 1 latency outputWidth (by decide),
    Tree.ceilDepth_small 1 (by decide)]
  simp [treeResult, Tree.sumFirst]

def ComponentContract (adderBits n latency outputWidth : Nat) (mode : Quantization)
    (shift : Int) (x : Nat → Nat → Int) (t : Nat) (bits : BitVec outputWidth) : Prop :=
  if Tree.ceilDepth n * latency + latency ≤ t then
    Converted mode outputWidth shift (wrap adderBits (Tree.sumFirst n
      (fun lane => x lane (t - (Tree.ceilDepth n * latency + latency))))) bits
  else bits = 0

def ComponentContractPos (adderBits n latency outputWidth : Nat) (mode : Quantization)
    (shift : Int) (x : Nat → Nat → Int) (t : Nat) (bits : BitVec outputWidth) : Prop :=
  if Tree.ceilDepth n * latency + latency ≤ t then
    Converted mode outputWidth shift (treeResult adderBits n (Tree.sumFirst n
      (fun lane => x lane (t - (Tree.ceilDepth n * latency + latency))))) bits
  else bits = 0

theorem component_refines (adderBits n latency outputWidth : Nat) (two : 2 ≤ n)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    ComponentContract adderBits n latency outputWidth mode shift x t
      (component adderBits n latency outputWidth mode shift x t) := by
  rw [component_correct adderBits n latency outputWidth two]
  unfold ComponentContract
  by_cases filled : Tree.ceilDepth n * latency + latency ≤ t
  · simp only [filled, ↓reduceIte]
    exact convert_refines mode outputWidth shift _
  · simp [filled]

theorem component_refines_pos (adderBits n latency outputWidth : Nat) (pos : 1 ≤ n)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    ComponentContractPos adderBits n latency outputWidth mode shift x t
      (component adderBits n latency outputWidth mode shift x t) := by
  rw [component_correct_pos adderBits n latency outputWidth pos]
  unfold ComponentContractPos
  by_cases filled : Tree.ceilDepth n * latency + latency ≤ t
  · simp only [filled, ↓reduceIte]
    exact convert_refines mode outputWidth shift _
  · simp [filled]

def packedOutput (adderBits n latency outputWidth : Nat) (mode : Quantization)
    (shift : Int) (real imag : Nat → Nat → Int) (t : Nat) :
    BitVec (outputWidth + outputWidth) :=
  CasperLean.LastTap.pack
    ⟨component adderBits n latency outputWidth mode shift real t,
      component adderBits n latency outputWidth mode shift imag t⟩

theorem packed_output_contract (adderBits n latency outputWidth : Nat) (two : 2 ≤ n)
    (mode : Quantization) (shift : Int) (real imag : Nat → Nat → Int) (t : Nat) :
    ComponentContract adderBits n latency outputWidth mode shift real t
      (CasperLean.LastTap.unpack
        (packedOutput adderBits n latency outputWidth mode shift real imag t)).re ∧
    ComponentContract adderBits n latency outputWidth mode shift imag t
      (CasperLean.LastTap.unpack
        (packedOutput adderBits n latency outputWidth mode shift real imag t)).im := by
  simp only [packedOutput, CasperLean.LastTap.unpack_pack]
  exact ⟨component_refines adderBits n latency outputWidth two mode shift real t,
    component_refines adderBits n latency outputWidth two mode shift imag t⟩

theorem packed_output_contract_pos (adderBits n latency outputWidth : Nat) (pos : 1 ≤ n)
    (mode : Quantization) (shift : Int) (real imag : Nat → Nat → Int) (t : Nat) :
    ComponentContractPos adderBits n latency outputWidth mode shift real t
      (CasperLean.LastTap.unpack
        (packedOutput adderBits n latency outputWidth mode shift real imag t)).re ∧
    ComponentContractPos adderBits n latency outputWidth mode shift imag t
      (CasperLean.LastTap.unpack
        (packedOutput adderBits n latency outputWidth mode shift real imag t)).im := by
  simp only [packedOutput, CasperLean.LastTap.unpack_pack]
  exact ⟨component_refines_pos adderBits n latency outputWidth pos mode shift real t,
    component_refines_pos adderBits n latency outputWidth pos mode shift imag t⟩

/-- Positive saturation witness (#19): post-scale rounding reaching `+1.0`
(`255 / 2 = +127.5` rounded to `+128` in `Fix_8_7`) saturates to `+127` instead
of sign-inverting wrap to `-128`, and parent `convert` matches `LastTap.convert`. -/
theorem positive_full_scale_saturation_witness :
    (convert .nearestAway 8 1 255).toInt = 127 ∧
    (convert .convergent 8 1 255).toInt = 127 ∧
    (convert .truncate 4 0 9).toInt = 7 ∧
    (convert .truncate 4 0 (-10)).toInt = -8 := by decide

/-- A non-power-of-two tree carries its odd lane through every required stage. -/
theorem odd_lane_latency_witness :
    execute 8 3 1 (fun lane _ => if lane = 2 then 7 else 0) 1 = 0 ∧
    execute 8 3 1 (fun lane _ => if lane = 2 then 7 else 0) 2 = 7 := by
  have depth : Tree.ceilDepth 3 = 2 := by
    rw [Tree.ceilDepth_step 3 (by decide), Tree.ceilDepth_step 2 (by decide),
      Tree.ceilDepth_small 1 (by decide)]
  rw [execute_correct 8 3 1 (by decide), execute_correct 8 3 1 (by decide), depth]
  decide

/-- Positive CASPER-065 witness: at BP=8, growth=2, O=9 (`scaleShift = 2 > 0`),
fixed `selectedQuantization` keeps `.nearestAway` and rounds `7/4` to `2`; at
O=11 (`scaleShift = 0`), truncation is forced with no bits discarded. -/
theorem selected_quantization_growth_preserves_rounding_witness :
    selectedQuantization .nearestAway 8 2 9 = .nearestAway ∧
    scaleShift 8 2 9 = 2 ∧
    (convert (selectedQuantization .nearestAway 8 2 9) 9 (scaleShift 8 2 9) 7).toInt = 2 ∧
    selectedQuantization .nearestAway 8 2 11 = .truncate ∧
    scaleShift 8 2 11 = 0 ∧
    (convert (selectedQuantization .nearestAway 8 2 11) 11 (scaleShift 8 2 11) 7).toInt = 7 := by
  decide

/-- Positive CASPER-220 distinction: `T = 1` bypasses the adder tree, so a
full-precision product (`4` in 4-bit signed) does not suffer a 3-bit adder wrap. -/
theorem singleton_no_adder_wrap_witness :
    execute 3 1 0 (fun _ _ => 4) 0 = 4 ∧
    wrap 3 4 = -4 := by
  rw [execute_one]
  decide

theorem sign_and_tie_witness :
    (convert .truncate 8 1 (-3)).toInt = -2 ∧
    (convert .nearestAway 8 1 (-3)).toInt = -2 ∧
    (convert .convergent 8 1 (-5)).toInt = -2 ∧
    (convert .nearestAway 8 1 (-5)).toInt = -3 := by decide

end Casper.PfbFir.Numeric
