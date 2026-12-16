/- Stage-two butterfly inputs, with genuine Boolean reset and unrestricted packed data. -/
import CasperLean.Blocks.FftStageNSyncDistTwoDomain
import CasperLean.Blocks.ButterflyStageTwoResetInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev FftStageNSyncDistTwoPrefix := FftStageNSyncDistPassPrefix

def fsdTwoOperandA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyStageTwoA (fftStageNButterfly p) (fsdDataA p x y rst)
def fsdTwoOperandB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyStageTwoB (fftStageNButterfly p) (fsdDataB p x y rst) (fsdSync p rst)

theorem fsdTwo_source_prefix (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst) :
    ButterflyStageTwoSyncPrefix (fftStageNButterfly p) (fsdButterflyInputs p ins T) T
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsdDataA p x y rst) (fsdDataB p x y rst) (fsdSync p rst) := by
  refine ⟨rfl,rfl,?_,?_,fsdButterflyInputs_sync p ins T rst H.resetPresent⟩
  · intro s hs
    simpa [fsdButterflyInputs] using fsdDelay1_value p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs
  · intro s hs
    simpa [fsdButterflyInputs] using fsdDmux0_value p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs

/-- Every child sample is derived from the actual stage-two generator and runner. -/
theorem fsdTwo_input_prefix (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) (q o : ℤ)
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o (butterflyStageTwoTwSem (fftStageNButterfly p))
      (fsdButterflyInputs p ins T) T {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) :=
  butterflyStageTwo_syncTV_prefix (fftStageNButterfly p) d.synchronous (fsdTwo_coeffs p d) (fsdTwo_step p d)
    d.inputs_pos d.input_width_pos d.input_bp d.fft_min d.mca_pos d.latency_legal q o
    (fsdButterflyInputs p ins T) T _ _ _ _ _ (fsdTwo_source_prefix p d ins T x y rst H)

theorem fsdTwo_sync_prefix (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) (q o : ℤ)
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst) :
    ∀ s ≤ T, ((butterflyRunTwiddle (fftStageNButterfly p) q o
      (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},butterflyStageTwoSync (fftStageNButterfly p) (fsdSync p rst) s⟩ :=
  butterflyStageTwo_syncTV_sync_prefix _ _ _ _ _ _ _ _ (fsdTwo_source_prefix p d ins T x y rst H) q o

end Casper.Blocks
