/- Per-stage maxima avoid charging every frame sample to a single FFT output. -/
import CasperLean.FFT.BiplexMixedHeadroomBudget
import CasperLean.FFT.BiplexMixedNatural

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed Finset

/-- Maximum numeric local error over one finite frame. The local bound is the
same for either butterfly port, so no additional port sum is needed. -/
noncomputable def biplexMixedNumericFrameMax (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool) : ℝ :=
  (range (2 ^ p.FFTSize)).sup' (by simp) (fun j =>
    ‖biplexSourceGain p dynamic stage‖ *
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + j) (biplexForwardRoot p.FFTSize) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))

theorem biplexMixedNumericFrameMax_member (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage j : ℕ) (dynamic : ℕ → Bool) (hj : j < 2 ^ p.FFTSize) :
    ‖biplexSourceGain p dynamic stage‖ *
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + j) (biplexForwardRoot p.FFTSize) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) ≤
        biplexMixedNumericFrameMax p q o x y shift t0 lane frame stage dynamic := by
  exact Finset.le_sup' (s := range (2 ^ p.FFTSize))
    (fun i : ℕ => ‖biplexSourceGain p dynamic stage‖ *
      biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + i) (biplexForwardRoot p.FFTSize) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) (mem_range.mpr hj)

theorem biplexMixedNumericFrameMax_nonneg (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool) :
    0 ≤ biplexMixedNumericFrameMax p q o x y shift t0 lane frame stage dynamic := by
  have hm := biplexMixedNumericFrameMax_member p q o x y shift t0 lane frame stage 0
    dynamic (by positivity)
  have hn := biplexMixedTwiddleNumericEnvelope_nonneg p q o x y shift t0 lane
    (stage - 1) (2 ^ p.FFTSize * frame + 0) (biplexForwardRoot p.FFTSize)
  exact le_trans (by positivity) hm

/-- The maximum bound is no larger than the earlier sum over all frame
samples and both ports. This comparison does not require headroom. -/
theorem biplexMixedNumericFrameMax_le_sum (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool) :
    biplexMixedNumericFrameMax p q o x y shift t0 lane frame stage dynamic ≤
      biplexMixedNumericFrameBudget p q o x y shift t0 lane frame stage dynamic := by
  unfold biplexMixedNumericFrameMax biplexMixedNumericFrameBudget
  apply sup'_le
  intro j hj
  let f := fun i : ℕ => ‖biplexSourceGain p dynamic stage‖ *
    biplexMixedTwiddleNumericEnvelope p q o x y shift t0 lane (stage - 1)
      (2 ^ p.FFTSize * frame + i) (biplexForwardRoot p.FFTSize) +
    ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)
  have hn (i : ℕ) : 0 ≤ f i := by
    have h := biplexMixedTwiddleNumericEnvelope_nonneg p q o x y shift t0 lane
      (stage - 1) (2 ^ p.FFTSize * frame + i) (biplexForwardRoot p.FFTSize)
    dsimp [f]
    positivity
  have hp : f j ≤ ∑ _r ∈ range 2, f j :=
    single_le_sum (f := fun _ : ℕ => f j) (fun _ _ => hn j) (by simp : 0 ∈ range 2)
  have hs : (∑ _r ∈ range 2, f j) ≤
      ∑ i ∈ range (2 ^ p.FFTSize), ∑ _r ∈ range 2, f i :=
    single_le_sum (fun i _ => sum_nonneg fun _ _ => hn i) hj
  exact le_trans hp hs

/-- Actual selected-stage residuals are bounded by a frame maximum once
source scaling matches and the true operands have enough headroom. -/
theorem biplexMixedNumericFrameMax_residual (p : BiplexCoreP)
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
      biplexMixedNumericFrameMax p q o x y shift t0 lane frame stage dynamic := by
  have he : stage - 1 + 1 = stage := Nat.sub_add_cancel hs
  have hlocal := biplexMixedScaledResidual_nearest_headroom_bound p d q o x y shift
    t0 lane (stage - 1) index port dynamic hq (by simpa only [he] using hN)
    (by simpa only [he] using hw) hl hp (by simpa only [he] using hscale) hhead
  rw [he] at hlocal
  let j := index - 2 ^ p.FFTSize * frame
  have hj : j < 2 ^ p.FFTSize := by
    dsimp [j]
    rw [Nat.mul_add] at hi'
    omega
  have hjEq : 2 ^ p.FFTSize * frame + j = index := by dsimp [j]; omega
  have hm := biplexMixedNumericFrameMax_member p q o x y shift t0 lane frame stage j
    dynamic hj
  rw [hjEq] at hm
  exact le_trans hlocal hm

/-- Natural-bin algebra with a maximum local error per stage. The proven
residual cone, rather than a frame-wide error sum, controls propagation. -/
theorem biplexMixedUnscrambleFrame_forward_headroom_max (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane s frame bin : ℕ) (out : Bool)
    (hsize : p.FFTSize = s + 1) (hlane : lane < p.nInputs)
    (dynamic : ℕ → Bool) (hb : bin < 2 ^ (s + 1)) (hq : q.mode ≠ .truncate)
    (hhead : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      1 < (biplexCoreStageParams p stage).inputBitWidth ∧
      ∀ j < 2 ^ p.FFTSize,
        BiplexMixedStageOperandHeadroom p q o x y shift t0 lane (stage - 1)
          (2 ^ p.FFTSize * frame + j))
    (hscale : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize → ∀ j < 2 ^ p.FFTSize,
      biplexMixedStageScale p shift t0 (stage - 1) (2 ^ p.FFTSize * frame + j) =
        biplexSourceGain p dynamic stage) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let ω := biplexForwardRoot (s + 1)
    let ε := fun k => biplexMixedNumericFrameMax p q o x y shift t0 lane frame k dynamic
    ‖biplexUnscrambleFrame s M frame bin out -
      (1 / 2 : ℂ) ^ (biplexSourceShiftCount p dynamic (s + 1)) *
        dft (2 ^ (s + 1)) ω (fun n => M 0 (2 ^ (s + 1) * frame + n)
          (if out then 1 else 0)) bin‖ ≤
      biplexScaledBudget (biplexSourceGainBound p dynamic) ε (s + 1) := by
  let M := biplexMixedObservedComplex p q o x y shift t0 lane
  let ω := biplexForwardRoot (s + 1)
  let gain := biplexSourceGain p dynamic
  let ε := fun k => biplexMixedNumericFrameMax p q o x y shift t0 lane frame k dynamic
  have hp : bin / 2 ^ s < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  have hl : (if out then 1 else 0) < 2 := by cases out <;> decide
  have ht := reverseBits_lt s (bin % 2 ^ s)
  have hg : ∀ k, 1 ≤ k → k ≤ s + 1 → ‖gain k‖ ≤ biplexSourceGainBound p dynamic k := by
    intro k _ _
    rw [show gain = biplexSourceGain p dynamic from rfl, biplexSourceGain_norm]
  have hr : ∀ k t r, 1 ≤ k → k ≤ s + 1 → 2 ^ (s + 1) * frame ≤ t →
      t < 2 ^ (s + 1) * (frame + 1) → r < 2 →
      ‖biplexScaledObservedResidual (s + 1) ω gain M k t r‖ ≤ ε k := by
    intro k t r hk hN h0 h1 hport
    have hkN : k ≤ p.FFTSize := by omega
    obtain ⟨hw, hh⟩ := hhead k hk hkN
    let j := t - 2 ^ p.FFTSize * frame
    have hj : j < 2 ^ p.FFTSize := by
      dsimp [j]
      rw [hsize, Nat.mul_add] at *
      omega
    have he : 2 ^ p.FFTSize * frame + j = t := by dsimp [j]; rw [hsize]; omega
    have hscale' := hscale k hk hkN j hj
    have hhead' := hh j hj
    rw [he] at hscale' hhead'
    have h := biplexMixedNumericFrameMax_residual p d q o x y shift t0 lane frame k t r
      dynamic hq hk hkN hw hlane hport (by simpa [hsize] using h0)
      (by simpa [hsize] using h1) hscale' hhead'
    simpa only [hsize] using h
  have h := biplexScaledObserved_dft_error_frame_norm s ω gain M frame (if out then 1 else 0)
    (reverseBits s (bin % 2 ^ s)) (bin / 2 ^ s) (biplexForwardRoot_halfNeg (s + 1))
    (le_of_eq (biplexForwardRoot_norm (s + 1))) hl ht hp
    (biplexSourceGainBound p dynamic) ε hg hr
  dsimp only
  rw [biplexUnscrambleFrame_index s M frame bin hb out]
  simpa only [biplexOutputBin_inverse, show gain = biplexSourceGain p dynamic from rfl,
    biplexSourceGain_product] using h

end Casper.FFT
