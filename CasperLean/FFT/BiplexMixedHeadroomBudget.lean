/- Actual mixed-memory source errors under operand-side numeric headroom. -/
import CasperLean.FFT.BiplexOutputHeadroom
import CasperLean.FFT.BiplexMixedSpecial
import CasperLean.FFT.BiplexMixedShiftSchedule

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- The table converter's predecessor-only sufficient headroom at the actual
memory-selected B word and ROM lookup clock. -/
def BiplexMixedTablePredecessorHeadroom (p : BiplexCoreP) (q : BusConvertQuant)
    (o : Ovf) (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : Prop :=
  let sp := biplexCoreStageParams p (k + 1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  let b := biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index
  ‖biplexPackedComplex tp.nInputs tp.inputBitWidth tp.binPtIn b lane‖ ≤
    ((biplexDyadic (tp.binPtIn + tp.coeffBitWidth - 1)
      (((2 : ℤ) ^ tp.inputBitWidth - 2) * (2 : ℤ) ^ (tp.coeffBitWidth - 1))) : ℝ) / 2

/-- Both final-converter components and, where needed, the table converter
are controlled by predecessor operands rather than converter output ranges. -/
def BiplexMixedStageOperandHeadroom (p : BiplexCoreP) (q : BusConvertQuant)
    (o : Ovf) (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : Prop :=
  let sp := biplexCoreStageParams p (k + 1)
  let previous := biplexMixedLocalTrace p q o x y shift t0 k
  BiplexLocalOutputOperandHeadroom sp q o index
    (biplexMixedStageControl p shift t0 k index)
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) lane ∧
  (3 ≤ k + 1 → BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index)

/-- The actual table converter contributes at most one complex output LSB
under a bound solely on the preceding B lane. -/
theorem biplexMixedStageTableError_nearest_of_predecessor_headroom
    (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (hq : q.mode ≠ .truncate)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hB : BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedStageTableError p q o x y shift t0 lane k index‖ ≤
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  let sp := biplexCoreStageParams p (k + 1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  let b := biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index
  have hcoeff : 1 < tp.coeffBitWidth := by
    simp [tp, butterflyTwiddleParams, fftStageNButterfly, sp,
      biplexCoreStageParams, d.coeff_width]
  have htpw : 1 < tp.inputBitWidth := by
    simpa [tp, butterflyTwiddleParams, fftStageNButterfly, sp] using hw
  have htpn : lane < tp.nInputs := by
    simpa [tp, butterflyTwiddleParams, fftStageNButterfly, sp, biplexCoreStageParams] using hl
  have hfit (c : ℕ) (hc : c < 2) : BiplexSignedRange (tp.inputBitWidth + 1)
      (requant q.mode
        (biplexTableInteger tp (biplexTableFrameCoefficient tp sp.FFTStage index).bits b
          (2 * lane + c))
        (tp.binPtIn + tp.coeffBitWidth - 1) tp.binPtIn) := by
    apply biplexTableFrame_noOverflow_of_input_norm tp q (by omega) hcoeff
      sp.FFTStage index b lane c htpn hc
    have hsource : ‖biplexStoredCoefficient tp sp.FFTStage index‖ ≤ 2 :=
      biplexStoredCoefficient_coarse tp sp.FFTStage index (by omega)
    calc
      ‖biplexStoredCoefficient tp sp.FFTStage index‖ *
          ‖biplexPackedComplex tp.nInputs tp.inputBitWidth tp.binPtIn b lane‖ ≤
        2 * ‖biplexPackedComplex tp.nInputs tp.inputBitWidth tp.binPtIn b lane‖ :=
          mul_le_mul_of_nonneg_right hsource (norm_nonneg _)
      _ ≤ _ := by
        dsimp only [BiplexMixedTablePredecessorHeadroom, sp, tp, b] at hB
        linarith
  have h := biplexTableErrorComplex_nearest tp q o
    (biplexTableFrameCoefficient tp sp.FFTStage index).bits b lane hq hfit
  have hbp : tp.binPtIn = biplexCoreBinPt p := by
    simpa [tp, butterflyTwiddleParams, fftStageNButterfly, sp] using
      biplexCore_stage_binpt p (k + 1) d.binpt_nonneg
  change ‖biplexMixedStageTableError p q o x y shift t0 lane k index‖ ≤ _
  simpa [biplexMixedStageTableError, sp, tp, b, hbp] using h

/-- Actual final-converter error is at most one complex output LSB from
the mixed-memory A and twiddled B fields. -/
theorem biplexMixedStageOutputError_nearest_of_operand_headroom
    (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index port : ℕ) (hq : q.mode ≠ .truncate)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hhead : BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖ ≤
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  let sp := biplexCoreStageParams p (k + 1)
  let previous := biplexMixedLocalTrace p q o x y shift t0 k
  have hlocal : BiplexLocalOutputOperandHeadroom sp q o index
      (biplexMixedStageControl p shift t0 k index)
      (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) lane :=
    hhead.1
  have h := biplexLocalOutputError_nearest_of_operand_headroom sp q o index
    (biplexMixedStageControl p shift t0 k index)
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index)
    port lane hw (by simpa [sp, biplexCoreStageParams] using hl) hq hlocal
  have hbp : fftStageNBinPt sp = biplexCoreBinPt p :=
    biplexCore_stage_binpt p (k + 1) d.binpt_nonneg
  change ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖ ≤ _
  simpa [biplexMixedStageOutputError, sp, previous, hbp] using h

/-- The three actual source twiddle mechanisms have distinct numeric terms:
pass-through, the stage-two saturating endpoint, and stored ROM versus root
times the observed predecessor B plus table conversion. -/
noncomputable def biplexMixedTwiddleNumericEnvelope (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (ω : ℂ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)
  else
    let ij := biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1
    ‖biplexStageStoredCoefficient p k index - biplexStageRoot p ω k index‖ *
      ‖biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2‖ +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)

theorem biplexMixedTwiddleNumericEnvelope_nonneg (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (ω : ℂ) :
    0 ≤ biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane k index ω := by
  unfold biplexMixedTwiddleNumericEnvelope
  split_ifs <;> positivity

/-- The local twiddle discrepancy is bounded by actual stored-ROM error,
known table rounding, and the stage-two endpoint, with no ideal-ROM premise. -/
theorem biplexMixedStageTwiddleError_nearest_of_operand_headroom
    (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (hq : q.mode ≠ .truncate)
    (hk : k + 1 ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hhead : BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedStageTwiddleError p q o x y shift t0 lane k index
      (biplexForwardRoot p.FFTSize)‖ ≤
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane k index
        (biplexForwardRoot p.FFTSize) := by
  by_cases h0 : k = 0
  · subst k
    simp [biplexMixedTwiddleNumericEnvelope,
      biplexMixedStageTwiddleError_pass p q o x y shift t0 lane index
        (biplexForwardRoot p.FFTSize) d.binpt_nonneg hl]
  · by_cases h1 : k = 1
    · subst k
      have hstage2 : 0 < (biplexCoreStageParams p 2).inputBitWidth := by
        simpa using (lt_trans (by omega : 0 < 1) hw)
      have he := biplexMixedStageTwiddleError_two_forward p q o x y shift t0 lane index
        d.fft_min hstage2 d.binpt_nonneg hl
      have hb := biplexMixedStageTwoError_bound p q o x y shift t0 lane index hstage2 hl
      have hbp : fftStageNBinPt (biplexCoreStageParams p 2) = biplexCoreBinPt p :=
        biplexCore_stage_binpt p 2 d.binpt_nonneg
      simpa [biplexMixedTwiddleNumericEnvelope, he, hbp] using hb
    · have hstage : 3 ≤ k + 1 := by omega
      let sp := biplexCoreStageParams p (k + 1)
      have hd := biplexCore_sync_stage_domain p d (k + 1) (by omega) hk
      have htable := biplexMixedStageTableError_nearest_of_predecessor_headroom p d
        q o x y shift t0 lane k index hq hw hl (hhead.2 hstage)
      have he := biplexMixedStageTwiddleError_table p q o x y shift t0 lane k index
        (biplexForwardRoot p.FFTSize) hd hstage d.binpt_nonneg hl
      rw [he]
      let P : ℂ := (biplexStageStoredCoefficient p k index -
          biplexStageRoot p (biplexForwardRoot p.FFTSize) k index) *
        biplexMixedObservedComplex p q o x y shift t0 lane k
          (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
          (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2
      let E : ℂ := biplexMixedStageTableError p q o x y shift t0 lane k index
      have htriangle : ‖P + E‖ ≤ ‖P‖ + ‖E‖ := norm_add_le P E
      have hsum : ‖P‖ + ‖E‖ ≤ ‖P‖ + ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) :=
        by simpa [E, add_comm] using (add_le_add_right htable ‖P‖)
      simpa [P, E, biplexMixedTwiddleNumericEnvelope, h0, h1, norm_mul] using
        le_trans htriangle hsum

/-- A source-matched scale leaves only the explicit numeric twiddle term and
one final-converter LSB at the actual selected stage clock. -/
theorem biplexMixedScaledResidual_nearest_headroom_bound
    (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index port : ℕ) (dynamic : ℕ → Bool)
    (hq : q.mode ≠ .truncate) (hk : k + 1 ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs) (hp : port < 2)
    (hscale : biplexMixedStageScale p shift t0 k index =
      biplexSourceGain p dynamic (k + 1))
    (hhead : BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k index) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize)
      (biplexSourceGain p dynamic)
      (biplexMixedObservedComplex p q o x y shift t0 lane) (k + 1) index port‖ ≤
      ‖biplexSourceGain p dynamic (k + 1)‖ *
        biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane k index
          (biplexForwardRoot p.FFTSize) +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  have hbase := biplexMixedStageErrorEnvelope_bound p q o x y shift t0 lane k index port
    (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic)
    (by omega) d.binpt_nonneg hp hl
  rw [biplexMixedStageErrorEnvelope_matching p q o x y shift t0 lane k index port
    (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic) hscale] at hbase
  have ht := biplexMixedStageTwiddleError_nearest_of_operand_headroom p d q o x y shift
    t0 lane k index hq hk hw hl hhead
  have ho := biplexMixedStageOutputError_nearest_of_operand_headroom p d q o x y shift
    t0 lane k index port hq hw hl hhead
  exact le_trans hbase (add_le_add
    (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) ho)

/-- Sum the three explicit source terms across both ports and the finite
selected frame. Table terms retain the actual generated stored coefficient. -/
noncomputable def biplexMixedNumericFrameBudget (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool) : ℝ :=
  ∑ j ∈ range (2 ^ p.FFTSize), ∑ _port ∈ range 2,
    (‖biplexSourceGain p dynamic stage‖ *
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + j) (biplexForwardRoot p.FFTSize) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))

theorem biplexMixedNumericFrameBudget_nonneg (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool) :
    0 ≤ biplexMixedNumericFrameBudget p q o x y shift t0 lane frame stage dynamic := by
  unfold biplexMixedNumericFrameBudget
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro _port _
  have hn := biplexMixedTwiddleNumericEnvelope_nonneg p q o x y shift t0 lane
    (stage - 1) (2 ^ p.FFTSize * frame + j) (biplexForwardRoot p.FFTSize)
  positivity

/-- A selected local error is bounded by the frame sum when its operand
headroom and actual sampled scale match the source reference. -/
theorem biplexMixedNumericFrameBudget_member (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage index port : ℕ)
    (dynamic : ℕ → Bool) (hq : q.mode ≠ .truncate)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p stage).inputBitWidth)
    (hl : lane < p.nInputs) (hp : port < 2)
    (hi : 2 ^ p.FFTSize * frame ≤ index)
    (hi' : index < 2 ^ p.FFTSize * (frame + 1))
    (hscale : biplexMixedStageScale p shift t0 (stage - 1) index =
      biplexSourceGain p dynamic stage)
    (hhead : BiplexMixedStageOperandHeadroom p q o x y shift t0 lane
      (stage - 1) index) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize)
      (biplexSourceGain p dynamic)
      (biplexMixedObservedComplex p q o x y shift t0 lane) stage index port‖ ≤
      biplexMixedNumericFrameBudget p q o x y shift t0 lane frame stage dynamic := by
  have he : stage - 1 + 1 = stage := Nat.sub_add_cancel hs
  have hlocal := biplexMixedScaledResidual_nearest_headroom_bound p d q o x y shift
    t0 lane (stage - 1) index port dynamic hq (by simpa only [he] using hN)
    (by simpa only [he] using hw) hl hp (by simpa only [he] using hscale) hhead
  rw [he] at hlocal
  let j := index - 2 ^ p.FFTSize * frame
  have hj : j < 2 ^ p.FFTSize := by
    dsimp [j]
    have h := hi'
    rw [Nat.mul_add] at h
    omega
  have hjEq : 2 ^ p.FFTSize * frame + j = index := by dsimp [j]; omega
  let f : ℕ → ℕ → ℝ := fun i r =>
    ‖biplexSourceGain p dynamic stage‖ *
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1) i
        (biplexForwardRoot p.FFTSize) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)
  have hfnonneg (i r : ℕ) : 0 ≤ f i r := by
    dsimp [f]
    have hn := biplexMixedTwiddleNumericEnvelope_nonneg p q o x y shift t0 lane
      (stage - 1) i (biplexForwardRoot p.FFTSize)
    positivity
  have hport : f index port ≤ ∑ r ∈ range 2, f index r :=
    single_le_sum (fun r _ => hfnonneg index r) (mem_range.mpr hp)
  have hjSum : (∑ r ∈ range 2, f (2 ^ p.FFTSize * frame + j) r) ≤
      ∑ i ∈ range (2 ^ p.FFTSize), ∑ r ∈ range 2,
        f (2 ^ p.FFTSize * frame + i) r :=
    single_le_sum (f := fun i => ∑ r ∈ range 2, f (2 ^ p.FFTSize * frame + i) r)
      (fun i _ => sum_nonneg fun r _ => hfnonneg _ r) (mem_range.mpr hj)
  have hbudget : f index port ≤
      biplexMixedNumericFrameBudget p q o x y shift t0 lane frame stage dynamic := by
    change f index port ≤ ∑ i ∈ range (2 ^ p.FFTSize), ∑ r ∈ range 2,
      f (2 ^ p.FFTSize * frame + i) r
    exact le_trans hport (by simpa only [hjEq] using hjSum)
  exact le_trans hlocal hbudget

/-- The arithmetic-only source budget used by the physical shift theorems is
bounded by the explicit ROM/root, table-LSB, endpoint, and output-LSB sum. -/
theorem biplexMixedArithmeticBudget_le_numeric_frame (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage : ℕ)
    (dynamic : ℕ → Bool) (hq : q.mode ≠ .truncate)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p stage).inputBitWidth)
    (hl : lane < p.nInputs)
    (hhead : ∀ j < 2 ^ p.FFTSize,
      BiplexMixedStageOperandHeadroom p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + j)) :
    biplexMixedArithmeticBudget p q o x y shift t0 lane frame stage
      (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic) ≤
      biplexMixedNumericFrameBudget p q o x y shift t0 lane frame stage dynamic := by
  have he : stage - 1 + 1 = stage := Nat.sub_add_cancel hs
  unfold biplexMixedArithmeticBudget biplexMixedNumericFrameBudget
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro port hp
  have ht := biplexMixedStageTwiddleError_nearest_of_operand_headroom p d q o x y shift
    t0 lane (stage - 1) (2 ^ p.FFTSize * frame + j) hq
    (by simpa only [he] using hN) (by simpa only [he] using hw) hl
    (hhead j (mem_range.mp hj))
  have ho := biplexMixedStageOutputError_nearest_of_operand_headroom p d q o x y shift
    t0 lane (stage - 1) (2 ^ p.FFTSize * frame + j) port hq
    (by simpa only [he] using hw) hl (hhead j (mem_range.mp hj))
  simpa only [he] using add_le_add (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) ho

/-- Increasing nonnegative per-stage error allowances increases the finite
source propagation budget. -/
theorem biplexScaledBudget_mono_error (γ ε δ : ℕ → ℝ) (N : ℕ)
    (hγ : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ γ k)
    (he : ∀ k, 1 ≤ k → k ≤ N → ε k ≤ δ k) :
    biplexScaledBudget γ ε N ≤ biplexScaledBudget γ δ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [biplexScaledBudget, biplexScaledBudget]
    have hprev := ih (fun k hk hN => hγ k hk (by omega))
      (fun k hk hN => he k hk (by omega))
    have hnow := he (N + 1) (by omega) (by omega)
    have hcoef : 0 ≤ 2 * γ (N + 1) := by
      have := hγ (N + 1) (by omega) (by omega)
      positivity
    exact add_le_add (mul_le_mul_of_nonneg_left hprev hcoef) hnow

end Casper.FFT
