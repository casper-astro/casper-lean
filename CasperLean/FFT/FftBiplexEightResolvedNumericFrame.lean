/- Finite-frame predecessor and local-error bounds for the recorded ROM. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericBounds

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def fftBiplexEightResolvedInput (x : Bool → ℕ → ℕ) (odd : Bool) : ℕ → ℕ :=
  fbrPacked fftBiplexEightP (fftBiplexEightValues x) odd

def fftBiplexEightResolvedFrameObserved (x : Bool → ℕ → ℕ) (t0 : ℕ) :=
  fftBiplexEightResolvedObserved (fftBiplexEightResolvedInput x false)
    (fftBiplexEightResolvedInput x true) t0

theorem fftBiplexEightResolvedPairA_decode (x y : ℕ → ℕ) (t0 index : ℕ) :
    fftBiplexEightDecode (fftBiplexEightResolvedPairA x y t0 index) =
      fftBiplexEightResolvedObserved x y t0 2
        (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2 := by
  rw [fftBiplexEightResolvedObserved_before _ _ _ 2 _ _ (by omega)]
  exact biplexMixedComplexPairA (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
    x y (fun _ => 0) t0 0 2 index (by decide) (by decide)

theorem fftBiplexEightResolvedPairB_decode (x y : ℕ → ℕ) (t0 index : ℕ) :
    fftBiplexEightDecode (fftBiplexEightResolvedPairB x y t0 index) =
      fftBiplexEightResolvedObserved x y t0 2
        (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2 := by
  rw [fftBiplexEightResolvedObserved_before _ _ _ 2 _ _ (by omega)]
  exact biplexMixedComplexPairB (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
    x y (fun _ => 0) t0 0 2 index (by decide) (by decide)

/-- The two actual source-selected predecessor words satisfy the existing
stage-two input-only norm bound throughout the selected frame. -/
theorem fftBiplexEightResolved_pair_bounds (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    let X := fftBiplexEightResolvedInput x false
    let Y := fftBiplexEightResolvedInput x true
    ‖fftBiplexEightDecode (fftBiplexEightResolvedPairA X Y t0 index)‖ ≤
      fftBiplexEightResolvedPredecessorBound ∧
    ‖fftBiplexEightDecode (fftBiplexEightResolvedPairB X Y t0 index)‖ ≤
      fftBiplexEightResolvedPredecessorBound := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fftBiplexEightResolvedInput x false
  let Y := fftBiplexEightResolvedInput x true
  have ha := biplexMixedComplexPairA c .roundInf .saturate X Y (fun _ => 0)
    t0 0 2 index (by decide) (by decide)
  have hb := biplexMixedComplexPairB c .roundInf .saturate X Y (fun _ => 0)
    t0 0 2 index (by decide) (by decide)
  change fftBiplexEightDecode (fftBiplexEightResolvedPairA X Y t0 index) =
    biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0 2
      (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2 at ha
  change fftBiplexEightDecode (fftBiplexEightResolvedPairB X Y t0 index) =
    biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0 2
      (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2 at hb
  have hframeA := fftBiplexEight_swap_frame_bounds 2 frame index 0 (by omega) (by omega) hi hi'
  have hframeB := fftBiplexEight_swap_frame_bounds 2 frame index 1 (by omega) (by omega) hi hi'
  change 8*frame ≤ (biplexSwap 1 index 0).1 ∧
    (biplexSwap 1 index 0).1 < 8*(frame+1) at hframeA
  change 8*frame ≤ (biplexSwap 1 index 1).1 ∧
    (biplexSwap 1 index 1).1 < 8*(frame+1) at hframeB
  have hpa : (biplexSwap 1 index 0).2 < 2 := by
    simpa [biplexSwap] using (Nat.mod_lt index (by omega : 0 < 2))
  have hpb : (biplexSwap 1 index 1).2 < 2 := by
    simpa [biplexSwap] using (Nat.mod_lt index (by omega : 0 < 2))
  have hA := fftBiplexEight_stage_two_norm_of_frame_input x t0 frame
    (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2 hfit hnorm hframeA.1 hframeA.2 hpa
  have hB := fftBiplexEight_stage_two_norm_of_frame_input x t0 frame
    (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2 hfit hnorm hframeB.1 hframeB.2 hpb
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0 2
    (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2‖ ≤
      fftBiplexEightResolvedPredecessorBound at hA
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0 2
    (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2‖ ≤
      fftBiplexEightResolvedPredecessorBound at hB
  dsimp only
  rw [ha, hb]
  exact ⟨hA, hB⟩

/-- At the recorded-ROM stage the exact source residual is small on the
selected input frame, with no internal range or ROM approximation premise. -/
theorem fftBiplexEightResolved_stage3_residual (x : Bool → ℕ → ℕ)
    (t0 frame index port : ℕ) (hp : port < 2)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    ‖biplexScaledObservedResidual 3 (biplexForwardRoot 3) (fun _ => (1 / 2 : ℂ))
      (fftBiplexEightResolvedFrameObserved x t0) 3 index port‖ ≤
        fftBiplexEightResolvedPredecessorBound / 131072 + 3 / 262144 := by
  let X := fftBiplexEightResolvedInput x false
  let Y := fftBiplexEightResolvedInput x true
  let A := fftBiplexEightResolvedPairA X Y t0 index
  let B := fftBiplexEightResolvedPairB X Y t0 index
  have hpair := fftBiplexEightResolved_pair_bounds x t0 frame index hfit hnorm hi hi'
  have hb := fftBiplexEightResolvedStage3_residual_bound index A B port hp hpair.1 hpair.2
  have ha := fftBiplexEightResolvedPairA_decode X Y t0 index
  have hc := fftBiplexEightResolvedPairB_decode X Y t0 index
  have hz := fftBiplexEightResolved_observed3 X Y t0 index port
  have hroot : biplexStageRoot (fftBiplexCoreParams fftBiplexEightP) (biplexForwardRoot 3) 2 index =
      (biplexForwardRoot 3) ^ (reverseBits 2 (index % 4)) := by
    simp [biplexStageRoot, fftBiplexCoreParams, fftBiplexEightP]
  dsimp only [A, B, X, Y] at hb ha hc hz
  simpa only [biplexScaledObservedResidual, Nat.reduceSub, Nat.reducePow, pow_zero, one_mul, Nat.div_one,
    fftBiplexEightResolvedFrameObserved, ← hz, ha, hc, hroot] using hb

/-- The first two residuals are those of the original source stages. Their
headroom follows from the same fitted, bounded input frame. -/
theorem fftBiplexEightResolved_early_residual (x : Bool → ℕ → ℕ)
    (t0 frame stage index port : ℕ) (hs : 1 ≤ stage) (hstage : stage ≤ 2) (hp : port < 2)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    ‖biplexScaledObservedResidual 3 (biplexForwardRoot 3) (fun _ => (1 / 2 : ℂ))
      (fftBiplexEightResolvedFrameObserved x t0) stage index port‖ ≤
        if stage = 1 then (1 / 131072 : ℝ) else 3 / 262144 := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fftBiplexEightResolvedInput x false
  let Y := fftBiplexEightResolvedInput x true
  let j := index - 8 * frame
  have hj : j < 8 := by dsimp [j]; omega
  have hjindex : 8 * frame + j = index := by dsimp [j]; omega
  have hhead := fftBiplexEight_numeric_headroom_of_frame_input_norm x t0 frame hfit hnorm
  have hstage3 : stage ≤ c.FFTSize := by change stage ≤ 3; omega
  have ht := hhead stage hs hstage3
  have hoperand := ht.2 j (by change j < 8; exact hj)
  change BiplexMixedStageOperandHeadroom c .roundInf .saturate X Y (fun _ => 0)
    t0 0 (stage - 1) (8 * frame + j) at hoperand
  rw [hjindex] at hoperand
  have hscale := biplexMixedStageScale_eq_reference c (fun _ => false)
    (fun _ => 0) t0 (stage - 1) index (by
      intro _ hh
      change true = false at hh
      contradiction)
  have hN' : stage - 1 + 1 ≤ c.FFTSize := by omega
  have hw' : 1 < (biplexCoreStageParams c (stage - 1 + 1)).inputBitWidth := by
    simpa only [Nat.sub_add_cancel hs] using ht.1
  have hloc := biplexMixedScaledResidual_nearest_headroom_bound c fftBiplexEight_core_domain
    .roundInf .saturate X Y (fun _ => 0) t0 0 (stage - 1) index port (fun _ => false)
    (by decide) hN' hw' (by decide) hp hscale hoperand
  rw [Nat.sub_add_cancel hs] at hloc
  have hg : biplexSourceGain c (fun _ => false) stage = (1 / 2 : ℂ) := by
    have he : stage = 1 ∨ stage = 2 := by omega
    rcases he with rfl | rfl <;> rfl
  have hrepl :
      biplexScaledObservedResidual 3 (biplexForwardRoot 3) (biplexSourceGain c (fun _ => false))
        (biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0)
        stage index port =
      biplexScaledObservedResidual 3 (biplexForwardRoot 3) (fun _ => (1 / 2 : ℂ))
        (fftBiplexEightResolvedObserved X Y t0) stage index port := by
    simp only [biplexScaledObservedResidual,
      fftBiplexEightResolvedObserved_before X Y t0 stage _ _ (by omega),
      fftBiplexEightResolvedObserved_before X Y t0 (stage - 1) _ _ (by omega), hg]
    rfl
  change ‖biplexScaledObservedResidual 3 (biplexForwardRoot 3) (biplexSourceGain c (fun _ => false))
    (biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0) t0 0)
      stage index port‖ ≤ _ at hloc
  rw [hrepl, hg] at hloc
  change ‖biplexScaledObservedResidual 3 (biplexForwardRoot 3) (fun _ => (1 / 2 : ℂ))
    (fftBiplexEightResolvedObserved X Y t0) stage index port‖ ≤ _
  have hlsb : ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) = (1 / 131072 : ℝ) :=
    fftBiplexEight_numeric_lsb
  have he : stage = 1 ∨ stage = 2 := by omega
  rcases he with rfl | rfl
  · simp only [Nat.reduceSub, biplexMixedTwiddleNumericEnvelope, ↓reduceIte] at hloc
    rw [hlsb] at hloc
    norm_num at hloc ⊢
    exact hloc
  · simp only [Nat.reduceSub, biplexMixedTwiddleNumericEnvelope, ↓reduceIte] at hloc
    rw [hlsb] at hloc
    norm_num at hloc ⊢
    exact hloc

end Casper.FFT
