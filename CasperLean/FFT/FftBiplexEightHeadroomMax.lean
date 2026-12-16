/- Eight-point physical FFT using one numeric residual maximum per stage. -/
import CasperLean.FFT.FftBiplexEightHeadroom
import CasperLean.FFT.FftBiplexHeadroomMax

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- The physical source budget with one local maximum per stage, so unrelated
sample/port errors are not charged to one output. -/
noncomputable def fftBiplexEightMaxBudget (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) : ℝ :=
  let p := fftBiplexEightP
  let c := fftBiplexCoreParams p
  let dynamic := fun _ => false
  biplexScaledBudget (biplexSourceGainBound c dynamic)
    (fun k => biplexMixedNumericFrameMax c .roundInf .saturate
      (fbrPacked p (fftBiplexEightValues x) false)
      (fbrPacked p (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame k dynamic) 3

/-- Actual physical eight-point output against the one-eighth forward DFT of
the original fitted input words, under finite-frame operand headroom. -/
theorem fftBiplexEight_sem_forward_dft_numeric_headroom_max
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hhead : FftBiplexEightNumericHeadroom x t0 frame) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val]?)).getD none =
        some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexEightDecode output.bits - (1 / 8 : ℂ) *
        dft 8 (biplexForwardRoot 3)
          (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) j.val‖ ≤
        fftBiplexEightMaxBudget x t0 frame := by
  have hf : FbrInputFrameFit fftBiplexEightP (fftBiplexEightValues x) t0 frame := by
    intro pol k n hk hn
    exact hfit pol n hn
  have hhead' : BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0
      ((0 * (2 * fftBiplexEightP.nInputs) + (if odd then 1 else 0)) / 2) frame := by
    cases odd <;> simpa [FftBiplexEightNumericHeadroom, fftBiplexEightP] using hhead
  have hb := fftBiplex_sem_hardcoded_shift_numeric_headroom_max fftBiplexEightP
    fftBiplexEight_core_domain (by decide) (by decide) rfl (by simp [fftBiplexEightP])
    (by simp [fftBiplexEightP]) .roundInf .saturate (by decide) rfl rfl
    fuel (fftBiplexEightInputs x T t0) T {w := 3} (fftBiplexEightValues x)
    (fun _ => 0) t0 frame j 0 (if odd then 1 else 0)
    (by decide) (by cases odd <;> decide)
    (fftBiplexEight_input_prefix x T t0) fftBiplexEight_shift_domain ht hf hhead'
  dsimp only at hb
  simp only [fftBiplexEight_scale] at hb
  cases odd <;>
    simpa [fftBiplexEightP, fftBiplexEightValues, fftBiplexEightMaxBudget,
      fbrInputWordComplex, fftBiplexEightDecode, fbrOutputDecode,
      fftBiplexOutputBits, fftBiplexBinPt, fftBiplexCoreParams, biplexCoreBinPt,
      Nat.add_assoc] using hb

/-- The largest actual stage-three stored-ROM/root discrepancy weighted by
the observed predecessor B across this one physical eight-sample frame. -/
noncomputable def fftBiplexEightRomDiscrepancyMax
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ) : ℝ :=
  let p := fftBiplexEightP
  let c := fftBiplexCoreParams p
  let X := fbrPacked p (fftBiplexEightValues x) false
  let Y := fbrPacked p (fftBiplexEightValues x) true
  (range 8).sup' (by simp) (fun j =>
    let index := 8 * frame + j
    let ij := biplexSwap 1 index 1
    ‖biplexStageStoredCoefficient c 2 index -
      biplexStageRoot c (biplexForwardRoot 3) 2 index‖ *
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0)
        t0 0 2 ij.1 ij.2‖)

private theorem fftBiplexEight_stage_one_max (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) :
    biplexMixedNumericFrameMax (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame 1 (fun _ => false) ≤ (1 / 131072 : ℝ) := by
  unfold biplexMixedNumericFrameMax
  apply Finset.sup'_le
  intro j hj
  simp [biplexMixedTwiddleNumericEnvelope,
    fftBiplexEightP, fftBiplexCoreParams, biplexCoreBinPt, fftBiplexBinPt]
  norm_num

private theorem fftBiplexEight_stage_two_max (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) :
    biplexMixedNumericFrameMax (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame 2 (fun _ => false) ≤ (3 / 262144 : ℝ) := by
  unfold biplexMixedNumericFrameMax
  apply Finset.sup'_le
  intro j hj
  simp [biplexMixedTwiddleNumericEnvelope, biplexSourceGain_norm,
    biplexSourceGainBound, biplexSourceDown, biplexCoreStageParams,
    biplexCoreStageGrowth, biplexCoreStageDownshift, fftBiplexEightP,
    fftBiplexCoreParams, biplexCoreBinPt, fftBiplexBinPt]
  norm_num

private theorem fftBiplexEight_stage_three_max (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) :
    biplexMixedNumericFrameMax (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame 3 (fun _ => false) ≤
      (1 / 2 : ℝ) * fftBiplexEightRomDiscrepancyMax x t0 frame +
        (3 / 262144 : ℝ) := by
  unfold biplexMixedNumericFrameMax
  apply Finset.sup'_le
  intro j hj
  let F : ℕ → ℝ := fun i =>
    ‖biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2
        (8 * frame + i) -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 (8 * frame + i)‖ *
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2
      (biplexSwap 1 (8 * frame + i) 1).1
      (biplexSwap 1 (8 * frame + i) 1).2‖
  have hrom : F j ≤ fftBiplexEightRomDiscrepancyMax x t0 frame := by
    change F j ≤ (range 8).sup' (by simp) F
    have hj8 : j < 8 := by
      simpa [fftBiplexEightP, fftBiplexCoreParams] using (mem_range.mp hj)
    exact Finset.le_sup' (s := range 8) F (mem_range.mpr hj8)
  change ‖biplexSourceGain (fftBiplexCoreParams fftBiplexEightP)
      (fun _ => false) 3‖ *
      (F j + ((2 : ℚ) ^ (-biplexCoreBinPt (fftBiplexCoreParams fftBiplexEightP)) : ℝ)) +
      ((2 : ℚ) ^ (-biplexCoreBinPt (fftBiplexCoreParams fftBiplexEightP)) : ℝ) ≤
    (1 / 2 : ℝ) * fftBiplexEightRomDiscrepancyMax x t0 frame + 3 / 262144
  have hgain : ‖biplexSourceGain (fftBiplexCoreParams fftBiplexEightP)
      (fun _ => false) 3‖ = (1 / 2 : ℝ) := by
    rw [biplexSourceGain_norm]
    exact fftBiplexEight_gain_bound 3 (by omega) (by omega)
  have hlsb := fftBiplexEight_numeric_lsb
  rw [hgain, hlsb]
  linarith [hrom]

/-- Four complex LSBs are enough for one output's pass, stage-two endpoint,
table conversion, and final conversion. The stage-three ROM discrepancy is
charged only at the largest actual predecessor-B weighted frame address. -/
theorem fftBiplexEightMaxBudget_le_rom_max_plus_lsb
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ) :
    fftBiplexEightMaxBudget x t0 frame ≤
      (1 / 2 : ℝ) * fftBiplexEightRomDiscrepancyMax x t0 frame +
        (1 / 32768 : ℝ) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let dynamic : ℕ → Bool := fun _ => false
  let ε := fun k => biplexMixedNumericFrameMax c .roundInf .saturate
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
    (fun _ => 0) t0 0 frame k dynamic
  have hε1 : ε 1 ≤ (1 / 131072 : ℝ) := fftBiplexEight_stage_one_max x t0 frame
  have hε2 : ε 2 ≤ (3 / 262144 : ℝ) := fftBiplexEight_stage_two_max x t0 frame
  have hε3 : ε 3 ≤ (1 / 2 : ℝ) *
      fftBiplexEightRomDiscrepancyMax x t0 frame + (3 / 262144 : ℝ) :=
    fftBiplexEight_stage_three_max x t0 frame
  have hg1 : biplexSourceGainBound c dynamic 1 = 1 / 2 :=
    fftBiplexEight_gain_bound 1 (by omega) (by omega)
  have hg2 : biplexSourceGainBound c dynamic 2 = 1 / 2 :=
    fftBiplexEight_gain_bound 2 (by omega) (by omega)
  have hg3 : biplexSourceGainBound c dynamic 3 = 1 / 2 :=
    fftBiplexEight_gain_bound 3 (by omega) (by omega)
  change biplexScaledBudget (biplexSourceGainBound c dynamic) ε 3 ≤ _
  simp only [biplexScaledBudget]
  rw [hg1, hg2, hg3]
  norm_num
  linarith

/-- A single natural-order physical output of the generated eight-point FFT
is within four source LSBs plus half the worst actual ROM/root discrepancy
weighted by its observed predecessor B. The fitted input and all actual
source operand headroom obligations remain explicit. -/
theorem fftBiplexEight_sem_forward_dft_rom_max_plus_lsb
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hhead : FftBiplexEightNumericHeadroom x t0 frame) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val]?)).getD none =
        some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexEightDecode output.bits - (1 / 8 : ℂ) *
        dft 8 (biplexForwardRoot 3)
          (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) j.val‖ ≤
        (1 / 2 : ℝ) * fftBiplexEightRomDiscrepancyMax x t0 frame +
          (1 / 32768 : ℝ) := by
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplexEight_sem_forward_dft_numeric_headroom_max fuel T t0 frame x j odd
      hfit ht hhead
  refine ⟨output, houtput, hty, ?_⟩
  exact le_trans hbound (fftBiplexEightMaxBudget_le_rom_max_plus_lsb x t0 frame)

end Casper.FFT
