/- Boolean-reset and physical-data bridge into the actual stage-two twiddle. -/
import CasperLean.Blocks.FftStageNSyncBramTwoInputs
import CasperLean.Blocks.ButterflyStageTwoResetInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual stage commutator supplies the real stage-two child prefix. -/
theorem fsbTwo_child_prefix (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) :
    ButterflyStageTwoSyncPrefix (fftStageNButterfly p) (fsbButterflyInputs p ins T) T
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbSync p rst) where
  aWidth := rfl
  bWidth := rfl
  aPresent := by intro s hs; exact (fsbTwo_input_values p word d ins T x y rst H s hs).1
  bPresent := by intro s hs; exact (fsbTwo_input_values p word d ins T x y rst H s hs).2.1
  resetPresent := by intro s hs; exact (fsbTwo_input_values p word d ins T x y rst H s hs).2.2

def fsbTwoOperandA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyStageTwoA (fftStageNButterfly p) (fsbDataA p x y rst)

def fsbTwoOperandB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyStageTwoB (fftStageNButterfly p) (fsbDataB p x y rst) (fsbSync p rst)

/-- Actual stage-two rotation and add/sub operand prefixes, with no ideal
coefficient or Boolean/unsigned type equality assumed. -/
theorem fsbTwo_twiddle_prefix (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q o : ℤ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o (butterflyStageTwoTwSem (fftStageNButterfly p))
      (fsbButterflyInputs p ins T) T {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) := by
  exact butterflyStageTwo_syncTV_prefix (fftStageNButterfly p) d.data.sync
    (fsbTwo_coeffs p word d) (fsbTwo_step p word d) d.data.inputsPositive d.data.widthPositive
    d.input_bp d.fft_size d.mca d.alignment q o (fsbButterflyInputs p ins T) T
    {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst)
    (fsbSync p rst) (fsbTwo_child_prefix p word d ins T x y rst H)

/-- Boolean sync retains its actual stage-two latency. -/
theorem fsbTwo_twiddle_sync_prefix (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q o : ℤ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) :
    ∀ s≤T, ((butterflyRunTwiddle (fftStageNButterfly p) q o (butterflyStageTwoTwSem (fftStageNButterfly p))
      (fsbButterflyInputs p ins T) T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst) s⟩ := by
  exact butterflyStageTwo_syncTV_sync_prefix (fftStageNButterfly p) (fsbButterflyInputs p ins T) T
    {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst)
    (fsbSync p rst) (fsbTwo_child_prefix p word d ins T x y rst H) q o

end Casper.Blocks
