/- Exact reference gain for fixed-width source stages shifted at every depth. -/
import CasperLean.FFT.FftBiplexShiftedRangeConditions

namespace Casper.FFT
open Casper.Blocks

/-- Each actual source stage chooses its hardcoded half shift, independent of
the unused dynamic reference stream. -/
theorem biplexShiftedGain_down (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (dynamic : ℕ → Bool) (stage : ℕ)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    biplexSourceDown p dynamic stage = true := by
  have hword := hall stage hs hN
  simpa [biplexSourceDown, biplexCoreStageParams, biplexCoreStageGrowth,
    biplexCoreStageDownshift, hfixed, hh] using hword

/-- The reference complex gain and its norm are exactly one half at every
selected stage of the actual hardcoded source schedule. -/
theorem biplexShiftedGain_half (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (dynamic : ℕ → Bool) (stage : ℕ)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    biplexSourceGain p dynamic stage = (1 / 2 : ℂ) ∧
      biplexSourceGainBound p dynamic stage = (1 / 2 : ℝ) := by
  have hd := biplexShiftedGain_down p hfixed hh hall dynamic stage hs hN
  simp [biplexSourceGain, biplexSourceGainBound, hd]

/-- Exactly one source shift is counted at each selected stage. -/
theorem biplexShiftedGain_count (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (dynamic : ℕ → Bool) (N : ℕ) (hN : N ≤ p.FFTSize) :
    biplexSourceShiftCount p dynamic N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [biplexSourceShiftCount, ih (by omega),
      biplexShiftedGain_down p hfixed hh hall dynamic (N + 1) (by omega) hN]
    simp

/-- At an all-shifted depth, the residual propagation factor is one, so the
actual source budget is the finite sum of its per-stage local envelopes. -/
theorem biplexShiftedGain_budget_sum (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (dynamic : ℕ → Bool) (ε : ℕ → ℝ) (N : ℕ) (hN : N ≤ p.FFTSize) :
    biplexScaledBudget (biplexSourceGainBound p dynamic) ε N =
      ∑ k ∈ Finset.range N, ε (k + 1) := by
  induction N with
  | zero => simp [biplexScaledBudget]
  | succ N ih =>
    have hg := (biplexShiftedGain_half p hfixed hh hall dynamic (N + 1)
      (by omega) hN).2
    rw [biplexScaledBudget, hg, ih (by omega), Finset.sum_range_succ]
    ring

end Casper.FFT
