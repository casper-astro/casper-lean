import CasperLean.Blocks.PfbFirNumeric

/-!
# Real PFB FIR wrapped arithmetic and independent conversion latency

The parent `pfb_fir_real_init.m` selects a signed, fixed-width, wrapping
adjacent-pair tree for `T ≥ 2` (or a zero-stage bypass of `adder_tree` at `T = 1`,
`CASPER-220`), scales its binary point by `-bit_growth`, then converts to a
signed output with Saturate overflow. Its converter latency is the single separate
`conv_latency` (`CASPER-409`), whereas each tree stage uses `add_latency`.
Under fixed `CASPER-065` (`BitWidthOut - 1 >= adder_bin_pt_out + bit_growth`),
forced truncation occurs only when `scaleShiftInt ≤ 0` (no fractional bits
discarded), so conversion always agrees with the user's selected rounding mode.

Execution reuses the accepted, register-based wrapping tree. The public
contract names an independently folded ordered integer sum and the independent
interval/tie quantization relation from `LastTapArithmetic`. It does not invoke
the circuit, tree execution, or conversion implementation. The exact finite
word result requires neither a no-overflow hypothesis nor a coefficient-gain
claim. Zero before register fill is an explicit primitive interpretation.
-/

namespace Casper.PfbFirReal.Numeric

open CasperLean.LastTap

abbrev Quantization := CasperLean.LastTap.Quantization

/-- Value presented to the independently clocked final converter registers. -/
def converterInput (adderBits n addLatency outputWidth : Nat) (mode : Quantization)
    (shift : Int) (x : Nat → Nat → Int) (t : Nat) : BitVec outputWidth :=
  Casper.PfbFir.Numeric.convert mode outputWidth shift
    (Casper.PfbFir.Numeric.execute adderBits n addLatency x t)

/-- Explicit finite converter-register state; no enable, reset or valid gate. -/
def converterState (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    Pipeline.Registers convLatency (BitVec outputWidth) :=
  Pipeline.states convLatency (converterInput adderBits n addLatency outputWidth mode shift x) t

theorem converter_initial (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) :
    converterState adderBits n addLatency convLatency outputWidth mode shift x 0 =
      Pipeline.initial := rfl

theorem converter_transition (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    converterState adderBits n addLatency convLatency outputWidth mode shift x (t + 1) =
      Pipeline.shift
        (converterState adderBits n addLatency convLatency outputWidth mode shift x t)
        (converterInput adderBits n addLatency outputWidth mode shift x t) := rfl

theorem converter_state_closed (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat)
    (i : Fin convLatency) :
    converterState adderBits n addLatency convLatency outputWidth mode shift x t i =
      if i.val < t then
        some (converterInput adderBits n addLatency outputWidth mode shift x (t - 1 - i.val))
      else none :=
  Pipeline.states_closed convLatency _ t i

/-- The generated real arithmetic circuit. Tree and converter latencies are
independent, including either or both being zero, and `n = 1` bypasses adder wrap. -/
def component (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) : BitVec outputWidth :=
  Pipeline.delay convLatency 0
    (converterInput adderBits n addLatency outputWidth mode shift x) t

theorem component_reads_registers (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n addLatency convLatency outputWidth mode shift x t =
      (Pipeline.read
        (converterState adderBits n addLatency convLatency outputWidth mode shift x t)
        (converterInput adderBits n addLatency outputWidth mode shift x t)).getD 0 := rfl

/-- Unified source-clock arithmetic identity for every `1 ≤ n` (`CASPER-220`):
`n = 1` preserves the exact full product without adder wrap (`adder_tree` has 0
stages and 0 `AddSub` blocks); `n ≥ 2` wraps the ordered sum at `adderBits`. -/
theorem component_correct_pos (adderBits n addLatency convLatency outputWidth : Nat)
    (pos : 1 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n addLatency convLatency outputWidth mode shift x t =
      if Tree.ceilDepth n * addLatency + convLatency ≤ t then
        Casper.PfbFir.Numeric.convert mode outputWidth shift
          (Casper.PfbFir.Numeric.treeResult adderBits n (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency)))))
      else 0 := by
  simp only [component, converterInput, Pipeline.delay_eq]
  by_cases filled : Tree.ceilDepth n * addLatency + convLatency ≤ t
  · have first : convLatency ≤ t := by omega
    have treeFilled : Tree.ceilDepth n * addLatency ≤ t - convLatency := by omega
    simp only [filled, first, ↓reduceIte,
      Casper.PfbFir.Numeric.execute_correct_pos adderBits n addLatency pos, treeFilled]
    have sub : t - convLatency - Tree.ceilDepth n * addLatency =
        t - (Tree.ceilDepth n * addLatency + convLatency) := by omega
    rw [sub]
  · by_cases first : convLatency ≤ t
    · have treeEmpty : ¬ Tree.ceilDepth n * addLatency ≤ t - convLatency := by omega
      simp [filled, first,
        Casper.PfbFir.Numeric.execute_correct_pos adderBits n addLatency pos, treeEmpty]
    · simp [filled, first]

/-- Multi-tap (`2 ≤ n`) arithmetic identity derived from `component_correct_pos`. -/
theorem component_correct (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n addLatency convLatency outputWidth mode shift x t =
      if Tree.ceilDepth n * addLatency + convLatency ≤ t then
        Casper.PfbFir.Numeric.convert mode outputWidth shift
          (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency)))))
      else 0 := by
  rw [component_correct_pos adderBits n addLatency convLatency outputWidth (by omega)]
  simp [Casper.PfbFir.Numeric.treeResult, two]

/-- Singleton (`n = 1`) arithmetic identity (`CASPER-220`): zero adder stages,
no adder wrap, and exact `convLatency` converter pipeline delay. -/
theorem component_correct_one (adderBits addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    component adderBits 1 addLatency convLatency outputWidth mode shift x t =
      if convLatency ≤ t then
        Casper.PfbFir.Numeric.convert mode outputWidth shift (x 0 (t - convLatency))
      else 0 := by
  rw [component_correct_pos adderBits 1 addLatency convLatency outputWidth (by decide),
    Tree.ceilDepth_small 1 (by decide)]
  simp [Casper.PfbFir.Numeric.treeResult, Tree.sumFirst]

/-- Independent multi-tap specification: an ordered sum at a named input clock,
modular signed reduction, and the interval/tie predicate defining the selected
rounding. It does not call `component`, `converterInput`, `execute`, or `convert`. -/
def ComponentContract (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat)
    (bits : BitVec outputWidth) : Prop :=
  if Tree.ceilDepth n * addLatency + convLatency ≤ t then
    Casper.PfbFir.Numeric.Converted mode outputWidth shift
      (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n
        (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency))))) bits
  else bits = 0

/-- Unified independent specification for every `1 ≤ n` (`T = 1` or `T ≥ 2`). -/
def ComponentContractPos (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat)
    (bits : BitVec outputWidth) : Prop :=
  if Tree.ceilDepth n * addLatency + convLatency ≤ t then
    Casper.PfbFir.Numeric.Converted mode outputWidth shift
      (Casper.PfbFir.Numeric.treeResult adderBits n (Tree.sumFirst n
        (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency))))) bits
  else bits = 0

theorem component_refines (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    ComponentContract adderBits n addLatency convLatency outputWidth mode shift x t
      (component adderBits n addLatency convLatency outputWidth mode shift x t) := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two]
  unfold ComponentContract
  by_cases filled : Tree.ceilDepth n * addLatency + convLatency ≤ t
  · simp only [filled, ↓reduceIte]
    exact Casper.PfbFir.Numeric.convert_refines mode outputWidth shift _
  · simp [filled]

theorem component_refines_pos (adderBits n addLatency convLatency outputWidth : Nat)
    (pos : 1 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    ComponentContractPos adderBits n addLatency convLatency outputWidth mode shift x t
      (component adderBits n addLatency convLatency outputWidth mode shift x t) := by
  rw [component_correct_pos adderBits n addLatency convLatency outputWidth pos]
  unfold ComponentContractPos
  by_cases filled : Tree.ceilDepth n * addLatency + convLatency ≤ t
  · simp only [filled, ↓reduceIte]
    exact Casper.PfbFir.Numeric.convert_refines mode outputWidth shift _
  · simp [filled]

/-- The independent contract specifies one exact word, not merely a broad bound. -/
theorem contract_unique (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat)
    (a b : BitVec outputWidth)
    (ha : ComponentContract adderBits n addLatency convLatency outputWidth mode shift x t a)
    (hb : ComponentContract adderBits n addLatency convLatency outputWidth mode shift x t b) :
    a = b := by
  unfold ComponentContract at ha hb
  split at ha
  · rename_i filled
    simp only [filled, ↓reduceIte] at hb
    exact Casper.PfbFir.Numeric.converted_unique ha hb
  · rename_i empty
    simp only [empty, ↓reduceIte] at hb
    exact ha.trans hb.symm

theorem contract_pos_unique (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat)
    (a b : BitVec outputWidth)
    (ha : ComponentContractPos adderBits n addLatency convLatency outputWidth mode shift x t a)
    (hb : ComponentContractPos adderBits n addLatency convLatency outputWidth mode shift x t b) :
    a = b := by
  unfold ComponentContractPos at ha hb
  split at ha
  · rename_i filled
    simp only [filled, ↓reduceIte] at hb
    exact Casper.PfbFir.Numeric.converted_unique ha hb
  · rename_i empty
    simp only [empty, ↓reduceIte] at hb
    exact ha.trans hb.symm

theorem component_startup (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat)
    (empty : t < Tree.ceilDepth n * addLatency + convLatency) :
    component adderBits n addLatency convLatency outputWidth mode shift x t = 0 := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two]
  simp [show ¬ Tree.ceilDepth n * addLatency + convLatency ≤ t from by omega]

theorem component_delivery (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (event : Nat) :
    component adderBits n addLatency convLatency outputWidth mode shift x
      (event + (Tree.ceilDepth n * addLatency + convLatency)) =
      Casper.PfbFir.Numeric.convert mode outputWidth shift
        (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n (fun lane => x lane event))) := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two]
  simp

theorem component_prefix (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x y : Nat → Nat → Int) (t : Nat)
    (same : ∀ lane, lane < n → ∀ s, s ≤ t → x lane s = y lane s) :
    component adderBits n addLatency convLatency outputWidth mode shift x t =
      component adderBits n addLatency convLatency outputWidth mode shift y t := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two,
    component_correct adderBits n addLatency convLatency outputWidth two]
  split
  · have sums : Tree.sumFirst n
        (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency))) =
        Tree.sumFirst n
        (fun lane => y lane (t - (Tree.ceilDepth n * addLatency + convLatency))) := by
      apply Tree.sumFirst_congr
      intro lane present
      exact same lane present _ (by omega)
    rw [sums]
  · rfl

theorem component_zero (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int) (t : Nat) :
    component adderBits n addLatency convLatency outputWidth mode shift (fun _ _ => 0) t = 0 := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two]
  simp

theorem component_combinational (adderBits n outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    component adderBits n 0 0 outputWidth mode shift x t =
      Casper.PfbFir.Numeric.convert mode outputWidth shift
        (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n (fun lane => x lane t))) := by
  rw [component_correct adderBits n 0 0 outputWidth two]
  simp

theorem component_integer_value (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat)
    (filled : Tree.ceilDepth n * addLatency + convLatency ≤ t) :
    (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt =
      Casper.PfbFir.Numeric.clampOut outputWidth
        (CasperLean.LastTap.rescale mode shift
          (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency)))))) := by
  rw [component_correct adderBits n addLatency convLatency outputWidth two]
  simp only [filled, ↓reduceIte, Casper.PfbFir.Numeric.convert_toInt]

theorem component_integer_value_clamp (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (positive : 0 < outputWidth) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat)
    (filled : Tree.ceilDepth n * addLatency + convLatency ≤ t) :
    (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt =
      CasperLean.LastTap.clamp outputWidth
        (CasperLean.LastTap.rescale mode shift
          (Casper.PfbFir.Numeric.wrap adderBits (Tree.sumFirst n
            (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency)))))) := by
  rw [component_integer_value adderBits n addLatency convLatency outputWidth two mode shift x t filled,
    Casper.PfbFir.Numeric.clampOut_pos positive]

theorem component_saturation_bounds (adderBits n addLatency convLatency outputWidth : Nat)
    (pos : 1 ≤ n) (outPos : 0 < outputWidth) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat) :
    -(2 : Int) ^ (outputWidth - 1) ≤
      (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt ∧
    (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt ≤
      (2 : Int) ^ (outputWidth - 1) - 1 := by
  rw [component_correct_pos adderBits n addLatency convLatency outputWidth pos]
  split
  · exact Casper.PfbFir.Numeric.convert_saturation_bounds mode outPos shift _
  · have hp : 0 < (2 : Int) ^ (outputWidth - 1) := Int.pow_pos (by decide)
    have hz : (0 : BitVec outputWidth).toInt = 0 := by simp
    rw [hz]
    omega

theorem component_positive_full_scale_saturates
    (adderBits n addLatency convLatency outputWidth : Nat)
    (pos : 1 ≤ n) (outPos : 0 < outputWidth) (mode : Quantization) (shift : Int)
    (x : Nat → Nat → Int) (t : Nat)
    (filled : Tree.ceilDepth n * addLatency + convLatency ≤ t)
    (hover : (2 : Int) ^ (outputWidth - 1) ≤
      CasperLean.LastTap.rescale mode shift
        (Casper.PfbFir.Numeric.treeResult adderBits n (Tree.sumFirst n
          (fun lane => x lane (t - (Tree.ceilDepth n * addLatency + convLatency)))))) :
    (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt =
      (2 : Int) ^ (outputWidth - 1) - 1 := by
  rw [component_correct_pos adderBits n addLatency convLatency outputWidth pos]
  simp only [filled, ↓reduceIte]
  exact Casper.PfbFir.Numeric.convert_positive_full_scale_saturates mode outPos shift _ hover

theorem component_signed_bounds (adderBits n addLatency convLatency outputWidth : Nat)
    (mode : Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    -(2 : Int) ^ (outputWidth - 1) ≤
        (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt ∧
      (component adderBits n addLatency convLatency outputWidth mode shift x t).toInt <
        (2 : Int) ^ (outputWidth - 1) :=
  ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

theorem sum_first_only (n : Nat) (positive : 0 < n) (z : Int) :
    Tree.sumFirst n (fun lane => if lane = 0 then z else 0) = z := by
  cases n with
  | zero => omega
  | succ n => simp [Tree.sumFirst]

/-- Nonzero operation for every positive input/output arithmetic format, every
quantizer, every supported tree size, and both independently chosen latencies. -/
theorem nonzero_numeric_witness (adderBits n addLatency convLatency outputWidth : Nat)
    (two : 2 ≤ n) (adderPositive : 0 < adderBits) (outputPositive : 0 < outputWidth)
    (mode : Quantization) (event : Nat) :
    (component adderBits n addLatency convLatency outputWidth mode
      ((adderBits : Int) - (outputWidth : Int))
      (fun lane _ => if lane = 0 then -(2 : Int) ^ (adderBits - 1) else 0)
      (event + (Tree.ceilDepth n * addLatency + convLatency))).toInt =
      -(2 : Int) ^ (outputWidth - 1) := by
  rw [component_delivery adderBits n addLatency convLatency outputWidth two]
  rw [sum_first_only n (by omega)]
  have pos : 0 < (2 : Int) ^ (adderBits - 1) := Int.pow_pos (by decide)
  rw [Casper.PfbFir.Numeric.wrap_of_bounds adderBits adderPositive _
    (Int.le_refl _) (by omega)]
  exact Casper.PfbFir.Numeric.convert_signed_minimum mode adderBits outputWidth
    adderPositive outputPositive

/-- Positive saturation witness (#19): post-scale rounding to `+1.0` saturates
to `+2^(W-1) - 1` rather than wrapping to `-2^(W-1)`. -/
theorem positive_full_scale_saturation_witness :
    (Casper.PfbFir.Numeric.convert .nearestAway 8 1 255).toInt = 127 ∧
    (Casper.PfbFir.Numeric.convert .convergent 8 1 255).toInt = 127 ∧
    (Casper.PfbFir.Numeric.convert .truncate 4 0 9).toInt = 7 ∧
    (Casper.PfbFir.Numeric.convert .truncate 4 0 (-10)).toInt = -8 :=
  Casper.PfbFir.Numeric.positive_full_scale_saturation_witness

/-- Signed-BP parent rounding selection (`pfb_fir_real_init.m:184-187`, `CASPER-065`):
forces `.truncate` iff `productBP + growth ≤ outputWidth - 1` (`scaleShiftInt ≤ 0`). -/
def scaleShiftInt (productBP : Int) (growth outputWidth : Nat) : Int :=
  productBP + (growth : Int) - ((outputWidth : Int) - 1)

def selectedQuantizationInt (mode : Quantization) (productBP : Int)
    (growth outputWidth : Nat) : Quantization :=
  if scaleShiftInt productBP growth outputWidth ≤ 0 then .truncate else mode

/-- Positive `CASPER-065` contract: whenever any fractional bits are discarded
(`0 < scaleShiftInt`), the user's requested rounding mode is preserved. -/
theorem selected_quantization_preserves_rounding (mode : Quantization)
    (productBP : Int) (growth outputWidth : Nat)
    (hdiscard : 0 < scaleShiftInt productBP growth outputWidth) :
    selectedQuantizationInt mode productBP growth outputWidth = mode := by
  simp [selectedQuantizationInt, show ¬ scaleShiftInt productBP growth outputWidth ≤ 0 by omega]

/-- Universal `CASPER-065` soundness (including negative signed `productBP` metadata):
forcing `'Truncate'` only at `scaleShiftInt ≤ 0` never alters the numerical
conversion result for any rounding mode, format, growth, or value. -/
theorem selected_quantization_convert_eq (mode : Quantization)
    (productBP : Int) (growth outputWidth : Nat) (x : Int) :
    Casper.PfbFir.Numeric.convert (selectedQuantizationInt mode productBP growth outputWidth)
      outputWidth (scaleShiftInt productBP growth outputWidth) x =
      Casper.PfbFir.Numeric.convert mode outputWidth
        (scaleShiftInt productBP growth outputWidth) x := by
  unfold selectedQuantizationInt
  by_cases hnonpos : scaleShiftInt productBP growth outputWidth ≤ 0
  · simp only [hnonpos, ↓reduceIte]
    unfold Casper.PfbFir.Numeric.convert CasperLean.LastTap.convert
    congr 2
    unfold CasperLean.LastTap.rescale
    by_cases hzero : 0 ≤ scaleShiftInt productBP growth outputWidth
    · have h0 : scaleShiftInt productBP growth outputWidth = 0 := by omega
      simp only [h0, Int.le_refl, ↓reduceIte, Int.toNat_zero]
      have h1 : ∀ m, CasperLean.LastTap.quantize m x 0 = x := by
        intro m
        simpa using CasperLean.LastTap.quantize_exact_multiple m x 0
      rw [h1 .truncate, h1 mode]
    · simp [hzero]
  · simp [hnonpos]

/-- Positive `CASPER-065` concrete witness: at `BP = 8, growth = 2, O = 9`
(`scaleShiftInt = 2 > 0`), fixed selection keeps `.nearestAway` and rounds `7/4`
to `2`; at `O = 11` (`scaleShiftInt = 0`), truncation is forced with no bits discarded. -/
theorem selected_quantization_growth_preserves_rounding_witness :
    selectedQuantizationInt .nearestAway 8 2 9 = .nearestAway ∧
    scaleShiftInt 8 2 9 = 2 ∧
    (Casper.PfbFir.Numeric.convert
      (selectedQuantizationInt .nearestAway 8 2 9) 9 (scaleShiftInt 8 2 9) 7).toInt = 2 ∧
    selectedQuantizationInt .nearestAway 8 2 11 = .truncate ∧
    scaleShiftInt 8 2 11 = 0 ∧
    (Casper.PfbFir.Numeric.convert
      (selectedQuantizationInt .nearestAway 8 2 11) 11 (scaleShiftInt 8 2 11) 7).toInt = 7 := by
  decide

/-- Positive `CASPER-220` distinction: `T = 1` uses the 0-stage `adder_tree` bypass,
so a full-precision product (`4` in 4-bit signed) does not suffer a 3-bit adder wrap. -/
theorem singleton_no_adder_wrap_witness :
    (component 3 1 5 0 4 .truncate 0 (fun _ _ => 4) 0).toInt = 4 ∧
    Casper.PfbFir.Numeric.wrap 3 4 = -4 := by
  rw [component_correct_one]
  decide

theorem sign_and_tie_witness :
    (Casper.PfbFir.Numeric.convert .truncate 8 1 (-3)).toInt = -2 ∧
    (Casper.PfbFir.Numeric.convert .nearestAway 8 1 (-3)).toInt = -2 ∧
    (Casper.PfbFir.Numeric.convert .convergent 8 1 (-5)).toInt = -2 ∧
    (Casper.PfbFir.Numeric.convert .nearestAway 8 1 (-5)).toInt = -3 :=
  Casper.PfbFir.Numeric.sign_and_tie_witness

/-- Restated `CASPER-409` independent latency witness: the single `conv_latency`
parameter controls the final converter independently of `add_latency` in both
multi-tap (`T = 3`, `ceilDepth 3 = 2`, latency `2*1 + 3 = 5` vs `2*1 + 1 = 3` / `4`)
and singleton (`T = 1`, `ceilDepth 1 = 0`, latency `0*2 + 3 = 3`) configurations. -/
theorem independent_latency_witness :
    component 8 3 1 3 8 .truncate 0
      (fun lane _ => if lane = 2 then 7 else 0) 4 = 0 ∧
    (component 8 3 1 3 8 .truncate 0
      (fun lane _ => if lane = 2 then 7 else 0) 5).toInt = 7 ∧
    (component 8 3 1 1 8 .truncate 0
      (fun lane _ => if lane = 2 then 7 else 0) 4).toInt = 7 ∧
    component 8 1 2 3 8 .truncate 0
      (fun _ _ => 7) 2 = 0 ∧
    (component 8 1 2 3 8 .truncate 0
      (fun _ _ => 7) 3).toInt = 7 := by
  have depth : Tree.ceilDepth 3 = 2 := by
    rw [Tree.ceilDepth_step 3 (by decide), Tree.ceilDepth_step 2 (by decide),
      Tree.ceilDepth_small 1 (by decide)]
  rw [component_correct 8 3 1 3 8 (by decide),
    component_correct 8 3 1 3 8 (by decide),
    component_correct 8 3 1 1 8 (by decide),
    component_correct_one 8 2 3 8,
    component_correct_one 8 2 3 8, depth]
  decide

end Casper.PfbFirReal.Numeric
