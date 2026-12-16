/- Finite physical stage prefixes reach the actual table butterfly arithmetic. -/
import CasperLean.Blocks.FftStageNSyncDistTableDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Fixed unsigned packed data and Boolean reset. Only A needs a raw-word fit:
B is masked by the first real bus_delay before either mux uses it. -/
structure FftStageNSyncDistPrefix (p : FftStageNP) (ins : Array FSDStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))
  aFit : ∀ s ≤ T, x s<2^(fsdPackedWidth p)

def fsdPackedA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  ⟨{w:=fsdPackedWidth p},fsdDataA p x y rst t⟩
def fsdPackedB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  ⟨{w:=fsdPackedWidth p},fsdDataB p x y rst t⟩

/-- Counter/commutator/delay and cyclic sync proofs discharge every actual
butterfly input premise; the distinct Boolean reset tag is retained. -/
theorem fsdTable_input_prefix (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst) :
    ButterflyGeneralTableSyncPrefix (fftStageNButterfly p) (fsdButterflyInputs p ins T) T
      (fsdPackedA p x y rst) (fsdPackedB p x y rst) (fsdSync p rst) where
  aWidth := by intros; rfl
  bWidth := by intros; rfl
  sWidth := by intros; rfl
  eWidth := by simp [butterflyTwiddleParams,fftStageNButterfly,d.synchronous]
  aFit := by intro t _; exact fsdDataA_fit p x y rst t
  bFit := by intro t ht; exact fsdDataB_fit p x y rst T t ht H.aFit
  sFit := by intro t _; cases fsdSync p rst t <;> simp [syncTV]
  eFit := by simp [butterflyTwiddleParams,fftStageNButterfly,d.synchronous]
  aPresent := by
    intro t ht
    exact (fsdButterflyInputs_data p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent H.aFit t ht).1
  bPresent := by
    intro t ht
    exact (fsdButterflyInputs_data p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent H.aFit t ht).2.1
  sPresent := fsdButterflyInputs_sync p ins T rst H.resetPresent
  ePresent := by simp [butterflyTwiddleParams,fftStageNButterfly,d.synchronous]

/-- Physical data output selection at the enclosing stage's actual child boundary. -/
theorem fsdTable_data_sample (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_dist_table_sem p d q o hq ho]
  interval_cases port <;> simpa [fftStageNSyncDistStreams] using fsdButterfly_sample p ins T _ t (by omega)

/-- Sync is the fourth physical stage port; it is produced by the real butterfly. -/
theorem fsdTable_sync_sample (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[3]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_dist_table_sem p d q o hq ho]
  simpa [fftStageNSyncDistStreams] using fsdButterfly_sample p ins T 3 t (by omega)

end Casper.Blocks
