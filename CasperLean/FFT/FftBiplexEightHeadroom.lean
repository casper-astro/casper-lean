/- Eight-point physical FFT with operand-side numeric headroom. -/
import CasperLean.FFT.FftBiplexEight
import CasperLean.FFT.FftBiplexHeadroomBudget

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- Actual finite-frame headroom at all three source stages and both output
components, including the stage-three generated table conversion. -/
def FftBiplexEightNumericHeadroom (x : Bool → ℕ → ℕ) (t0 frame : ℕ) : Prop :=
  BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams fftBiplexEightP)
    .roundInf .saturate
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
    (fun _ => 0) t0 0 frame

/-- Finite source numeric budget: real stored-ROM/root discrepancy and
known table/output LSBs, with the genuine stage-two endpoint allowance. -/
noncomputable def fftBiplexEightNumericBudget (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) : ℝ :=
  let p := fftBiplexEightP
  let c := fftBiplexCoreParams p
  let dynamic := fun _ => false
  biplexScaledBudget (biplexSourceGainBound c dynamic)
    (fun k => biplexMixedNumericFrameBudget c .roundInf .saturate
      (fbrPacked p (fftBiplexEightValues x) false)
      (fbrPacked p (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame k dynamic) 3

/-- The 18-bit source configuration has binary point 17, so one complex
converter LSB in the budget is exactly 1/131072. -/
theorem fftBiplexEight_numeric_lsb :
    ((2 : ℚ) ^ (-biplexCoreBinPt (fftBiplexCoreParams fftBiplexEightP)) : ℝ) =
      (1 / 131072 : ℝ) := by
  norm_num [biplexCoreBinPt, fftBiplexBinPt, fftBiplexCoreParams,
    fftBiplexEightP]

/-- Under actual finite-frame operand headroom, a generated physical output
approximates the one-eighth forward DFT of the original fitted 36-bit words.
The only unquantified numeric factor is actual stored-ROM/root discrepancy. -/
theorem fftBiplexEight_sem_forward_dft_numeric_headroom_budget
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
        fftBiplexEightNumericBudget x t0 frame := by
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
  have hb := fftBiplex_sem_hardcoded_shift_numeric_headroom_budget fftBiplexEightP
    fftBiplexEight_core_domain (by decide) (by decide) rfl (by simp [fftBiplexEightP])
    (by simp [fftBiplexEightP]) .roundInf .saturate (by decide) rfl rfl
    fuel (fftBiplexEightInputs x T t0) T {w := 3} (fftBiplexEightValues x)
    (fun _ => 0) t0 frame j 0 (if odd then 1 else 0)
    (by decide) (by cases odd <;> decide)
    (fftBiplexEight_input_prefix x T t0) fftBiplexEight_shift_domain ht hf hhead'
  dsimp only at hb
  simp only [fftBiplexEight_scale] at hb
  cases odd <;>
    simpa [fftBiplexEightP, fftBiplexEightValues, fftBiplexEightNumericBudget,
      fbrInputWordComplex, fftBiplexEightDecode, fbrOutputDecode,
      fftBiplexOutputBits, fftBiplexBinPt, fftBiplexCoreParams, biplexCoreBinPt,
      Nat.add_assoc] using hb

/-- Every actual stage of this hardcoded configuration scales by one half. -/
theorem fftBiplexEight_gain_bound (stage : ℕ) (hs : 1 ≤ stage)
    (hN : stage ≤ 3) :
    biplexSourceGainBound (fftBiplexCoreParams fftBiplexEightP)
      (fun _ => false) stage = 1 / 2 := by
  interval_cases stage <;>
    norm_num [biplexSourceGainBound, biplexSourceDown, biplexCoreStageParams,
      biplexCoreStageGrowth, biplexCoreStageDownshift, fftBiplexCoreParams,
      fftBiplexEightP]

/-- The only unconstrained numeric term in the eight-point budget: actual
generated stage-three ROM coefficient minus the forward root, weighted by
the actual mixed-memory predecessor B norm at each frame address. -/
noncomputable def fftBiplexEightRomDiscrepancyBudget
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ) : ℝ :=
  let p := fftBiplexEightP
  let c := fftBiplexCoreParams p
  let X := fbrPacked p (fftBiplexEightValues x) false
  let Y := fbrPacked p (fftBiplexEightValues x) true
  ∑ j ∈ range 8,
    let index := 8 * frame + j
    let ij := biplexSwap (2 ^ (3 - 3)) index 1
    ‖biplexStageStoredCoefficient c 2 index - biplexStageRoot c
      (biplexForwardRoot 3) 2 index‖ *
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y (fun _ => 0)
        t0 0 2 ij.1 ij.2‖

/-- Fixed-point source LSB constants and one-half stage gains leave one
explicit ROM discrepancy sum plus 1/2048 of converter/endpoint allowance. -/
theorem fftBiplexEightNumericBudget_eq_rom_plus_lsb
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ) :
    fftBiplexEightNumericBudget x t0 frame =
      fftBiplexEightRomDiscrepancyBudget x t0 frame + (1 / 2048 : ℝ) := by
  rw [fftBiplexEightNumericBudget]
  simp only [biplexScaledBudget]
  rw [fftBiplexEight_gain_bound 1 (by omega) (by omega),
    fftBiplexEight_gain_bound 2 (by omega) (by omega),
    fftBiplexEight_gain_bound 3 (by omega) (by omega)]
  simp only [zero_add, mul_zero]
  simp [biplexMixedNumericFrameBudget, biplexMixedTwiddleNumericEnvelope,
    fftBiplexEightRomDiscrepancyBudget,
    fftBiplexEightP, fftBiplexCoreParams, biplexCoreBinPt,
    fftBiplexBinPt, Finset.sum_add_distrib]
  norm_num [biplexSourceGainBound, biplexSourceDown, biplexCoreStageParams,
    biplexCoreStageGrowth, biplexCoreStageDownshift, fftBiplexEightP]
  ring_nf
  rw [Finset.sum_add_distrib]
  norm_num
  ring

/-- Concrete physical error bound: one eighth of the eight-point forward DFT,
plus the finite actual stored-ROM/root discrepancy weighted by source B, plus
exactly 1/2048 from all source table/output converter and endpoint allowances.
The headroom premise names actual preceding operands at all three stages. -/
theorem fftBiplexEight_sem_forward_dft_rom_plus_lsb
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
        fftBiplexEightRomDiscrepancyBudget x t0 frame + (1 / 2048 : ℝ) := by
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplexEight_sem_forward_dft_numeric_headroom_budget fuel T t0 frame x j odd
      hfit ht hhead
  refine ⟨output, houtput, hty, ?_⟩
  simpa only [fftBiplexEightNumericBudget_eq_rom_plus_lsb] using hbound

end Casper.FFT
