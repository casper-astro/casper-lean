/- Actual stage-one BRAM commutator inputs to the real pass-through butterfly. -/
import CasperLean.Blocks.FftStageNSyncBramPassDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Unlike the table twiddle, the pass-through path does not require fitted
raw A or B words: its arithmetic children perform the physical lane slices. -/
structure FftStageNSyncBramPassPrefix (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))

theorem fsbPass_subSem (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word) :
    subSem (twiddle (fftStageNButterfly p).twiddleType (butterflyTwiddleParams (fftStageNButterfly p))) =
      .ok butterflyPassTwSem := by
  rw [fsbPass_butterfly_type p word d]
  have h := twiddlePassThrough_subSem (butterflyTwiddleParams (fftStageNButterfly p))
    (by simpa [butterflyTwiddleParams,fftStageNButterfly] using d.data.inputsPositive)
  change subSem (twiddle "twiddle_pass_through" (butterflyTwiddleParams (fftStageNButterfly p))) =
    Except.ok (fun ins T => twiddlePassStreams false ins T)
  simpa [butterflyTwiddleParams,fftStageNButterfly,d.data.sync] using h

theorem fsbPass_not_coeff1 (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word) :
    (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by
  rw [fsbPass_butterfly_type p word d]
  decide

/-- The real pass-through child exposes both current BRAM-commutated words. -/
theorem fsbPass_input_prefix (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q o : ℤ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o butterflyPassTwSem (fsbButterflyInputs p ins T) T
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst) where
  aWidth := by rfl
  bWidth := by
    simp only [butterflyArithmeticBWidth,fsbPass_butterfly_type p word d]
    rfl
  aPresent := by
    intro s hs
    rw [butterflyPassTwiddle_sample _ q o _ T s 0 (by omega) hs]
    simpa [fsbButterflyInputs] using fsbDelay1_value p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs
  bPresent := by
    intro s hs
    rw [butterflyPassTwiddle_sample _ q o _ T s 1 (by omega) hs]
    simpa [fsbButterflyInputs] using fsbDmux0_value p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs

/-- Boolean sync comes from the actual cyclic child and stays Boolean through
pass-through framing; overlapping input pulses retain the countdown behavior. -/
theorem fsbPass_sync_prefix (p : FftStageNP) (word : ℕ) (_d : FftStageNSyncBramPassDomain p word)
    (q o : ℤ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) :
    ∀ s≤T, ((butterflyRunTwiddle (fftStageNButterfly p) q o butterflyPassTwSem
      (fsbButterflyInputs p ins T) T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},if fsbSync p rst s then 1 else 0⟩ := by
  intro s hs
  rw [butterflyPassTwiddle_sample _ q o _ T s 2 (by omega) hs]
  simpa [syncTV] using fsbButterflyInputs_sync p ins T rst H.resetPresent s hs

end Casper.Blocks
