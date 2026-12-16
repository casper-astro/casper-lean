/- Concrete sixteen-point physical FFT with static source-operation error. -/
import CasperLean.FFT.FftBiplexSixteenSource
import CasperLean.FFT.FftBiplexShiftedRangeCorrectness

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Signed 18-bit real and imaginary interpretation of one source input or
output word at binary point 17. -/
def fftBiplexSixteenDecode (bits : ℕ) : ℂ :=
  biplexPackedComplex 1 18 17 bits 0

/-- Only actual stage-three and stage-four ROM/root discrepancies remain in
this 16-point source budget. The rational constant is the accumulated local
converter and stage-two endpoint allowance, in physical units. -/
noncomputable def fftBiplexSixteenStaticBudget : ℝ :=
  let c := fftBiplexCoreParams fftBiplexSixteenShiftedP
  (9 / 64 + 15 / 1048576 : ℝ) * biplexShiftedCoefficientMax c 3 +
    (27 / 128 + 57 / 2097152 : ℝ) * biplexShiftedCoefficientMax c 4 +
      11 / 262144

private theorem fftBiplexSixteen_inputWord (x : Bool → ℕ → ℕ)
    (t0 sample : ℕ) (odd : Bool) :
    fbrInputWordComplex fftBiplexSixteenShiftedP (fftBiplexSixteenValues x)
      0 t0 (if odd then 1 else 0) sample =
        fftBiplexSixteenDecode (x odd (t0 + 1 + sample)) := by
  cases odd <;>
    simp [fbrInputWordComplex, fftBiplexSixteenDecode, fftBiplexSixteenValues,
      fftBiplexCoreParams, fftBiplexSixteenShiftedP, biplexCoreBinPt,
      fftBiplexBinPt]

private theorem fftBiplexSixteen_budget_eq :
    let c := fftBiplexCoreParams fftBiplexSixteenShiftedP
    ((3 * (fftBiplexSixteenShiftedP.FFTSize : ℝ) - 1) / 2) *
        ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (fftBiplexSixteenShiftedP.FFTSize - 2),
        biplexShiftedCoefficientMax c (k + 3) *
          biplexShiftedRange c (1 / 8 : ℝ) (k + 2) =
      fftBiplexSixteenStaticBudget := by
  norm_num [fftBiplexSixteenStaticBudget, fftBiplexSixteenShiftedP,
    fftBiplexCoreParams, biplexCoreBinPt, fftBiplexBinPt, biplexShiftedRange,
    Finset.sum_range_succ]
  ring

/-- The original generated 16-point FFT, with arbitrary earlier Boolean
sync pulses, produces the one-sixteenth forward DFT of the selected fitted
physical input frame within the explicit static source budget. Its actual
stored ROM coefficients are not assumed accurate; their discrepancies remain
as named finite maxima in the bound. -/
theorem fftBiplexSixteen_sem_forward_dft_static_budget
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (rst : ℕ → Bool)
    (j : Fin 16) (odd : Bool)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t = syncImpulse t0 t)
    (hfit : ∀ pol n, n < 16 →
      x pol (t0 + 1 + 16 * frame + n) < 2 ^ 36)
    (hnorm : ∀ pol n, n < 16 →
      ‖fftBiplexSixteenDecode (x pol (t0 + 1 + 16 * frame + n))‖ ≤ (1 / 8 : ℝ))
    (ht : fbrOutputFrameStart fftBiplexSixteenShiftedP t0 +
      frame * 16 + j.val ≤ T) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexSixteenShiftedP)
        (fftBiplexSixteenInputs x rst T) T)[if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexSixteenShiftedP t0 +
            frame * 16 + j.val]?)).getD none = some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexSixteenDecode output.bits -
        (1 / 16 : ℂ) * dft 16 (biplexForwardRoot 4)
          (fun n => fftBiplexSixteenDecode
            (x odd (t0 + 1 + 16 * frame + n))) j.val‖ ≤
        fftBiplexSixteenStaticBudget := by
  let p := fftBiplexSixteenShiftedP
  let v := fftBiplexSixteenValues x
  have hf : FbrInputFrameFit p v t0 frame := by
    intro pol lane n hl hn
    have hlane : lane = 0 := by change lane < 1 at hl; omega
    subst lane
    simpa [p, v, fftBiplexSixteenValues, fftBiplexSixteenShiftedP] using hfit pol n hn
  have hinput : ∀ k < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v 0 t0 pol (2 ^ p.FFTSize * frame + k)‖ ≤
        (1 / 8 : ℝ) := by
    intro k hk pol hp
    have hpol : pol = 0 ∨ pol = 1 := by omega
    rcases hpol with h0 | h1
    · subst pol
      simpa [p, v, fftBiplexSixteenShiftedP] using
        (show ‖fbrInputWordComplex p v 0 t0 0 (16 * frame + k)‖ ≤
          (1 / 8 : ℝ) from
          (fftBiplexSixteen_inputWord x t0 (16 * frame + k) false) ▸
            (by simpa [Nat.add_assoc] using hnorm false k (by simpa [p, fftBiplexSixteenShiftedP] using hk)))
    · subst pol
      simpa [p, v, fftBiplexSixteenShiftedP] using
        (show ‖fbrInputWordComplex p v 0 t0 1 (16 * frame + k)‖ ≤
          (1 / 8 : ℝ) from
          (fftBiplexSixteen_inputWord x t0 (16 * frame + k) true) ▸
            (by simpa [Nat.add_assoc] using hnorm true k (by simpa [p, fftBiplexSixteenShiftedP] using hk)))
  have hradius :
      (1 / 8 : ℝ) ≤ biplexShiftedInputRadius (fftBiplexCoreParams p) :=
    (biplexShiftedRangeSafe_iff_radius _ _).1 fftBiplexSixteen_shifted_range_safe |>.2.2
  have hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1 := by
    intro stage hs hN
    change stage ≤ 4 at hN
    interval_cases stage <;> decide
  have hb := fftBiplexInitSource_sem_shifted_static_rom_budget p
    fftBiplexSixteen_core_domain fftBiplexSixteenSourcePlan (by decide)
    (by decide) (by decide) (by decide) (by decide) hall
    .roundInf .saturate (by decide) rfl rfl fuel
    (fftBiplexSixteenInputs x rst T) T {w := 4} v (fun _ => 0) rst t0 frame
    ⟨j.val, by simp [p, fftBiplexSixteenShiftedP]⟩
    0 (if odd then 1 else 0) (by decide) (by cases odd <;> decide)
    (fftBiplexSixteen_input_prefix x rst T) fftBiplexSixteen_shift_domain
    (by rw [fftBiplexSixteen_warmup]; omega) hr
    (by simpa [p, fftBiplexSixteenShiftedP] using ht) hf
    (1 / 8 : ℝ) (by norm_num) (by decide) hradius hinput
  obtain ⟨output,houtput,hty,hbound⟩ := hb
  refine ⟨output,?_,?_,?_⟩
  · rw [fftBiplexSixteen_source_eq] at houtput
    cases odd <;> simpa [p, fftBiplexSixteenShiftedP] using houtput
  · simpa [p, fftBiplexSixteenShiftedP, fftBiplexOutputBits] using hty
  · have hscale : (1 / 2 : ℂ) ^ p.FFTSize = 1 / 16 := by
      norm_num [p, fftBiplexSixteenShiftedP]
    rw [hscale] at hbound
    rw [←fftBiplexSixteen_budget_eq]
    cases odd <;>
      simpa [p, v, fftBiplexSixteenShiftedP, fftBiplexSixteenDecode,
        fbrOutputDecode, fbrInputWordComplex, fftBiplexSixteenValues,
        fftBiplexOutputBits, fftBiplexCoreParams, biplexCoreBinPt,
        fftBiplexBinPt, Nat.add_assoc] using hbound

end Casper.FFT
