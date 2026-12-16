/- Finite physical BRAM-stage prefixes reach the actual table butterfly. -/
import CasperLean.Blocks.FftStageNSyncBramTableDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source A bypass path requires fitted packed data; B is masked by RAM. -/
structure FftStageNSyncBramPrefix (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))
  aFit : ∀ s≤T, x s<2^(fsdPackedWidth p)

def fsbPackedA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩
def fsbPackedB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩

/-- The actual two RAMs, muxes and cyclic sync child discharge every table
butterfly input premise, with the source Boolean reset tag retained. -/
theorem fsbTable_input_prefix (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) :
    ButterflyGeneralTableSyncPrefix (fftStageNButterfly p) (fsbButterflyInputs p ins T) T
      (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst) where
  aWidth := by intros; rfl
  bWidth := by intros; rfl
  sWidth := by intros; rfl
  eWidth := by simp [butterflyTwiddleParams,fftStageNButterfly,d.data.sync]
  aFit := by intro t _; exact fsbDataA_fit p x y rst t
  bFit := by intro t ht; exact fsbDataB_fit p x y rst T t ht H.aFit
  sFit := by intro t _; cases fsbSync p rst t <;> simp [syncTV]
  eFit := by simp [butterflyTwiddleParams,fftStageNButterfly,d.data.sync]
  aPresent := by
    intro t ht
    exact (fsbButterflyInputs_data p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent H.aFit t ht).1
  bPresent := by
    intro t ht
    exact (fsbButterflyInputs_data p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent H.aFit t ht).2.1
  sPresent := fsbButterflyInputs_sync p ins T rst H.resetPresent
  ePresent := by simp [butterflyTwiddleParams,fftStageNButterfly,d.data.sync]

/-- Physical stage data ports are the real butterfly's outputs. -/
theorem fsbTable_data_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[port]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_table_sem p word d q o hq ho]
  interval_cases port <;> simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T _ t (by omega)

/-- The fourth physical output is the actual butterfly sync port. -/
theorem fsbTable_sync_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[3]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_table_sem p word d q o hq ho]
  simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T 3 t (by omega)

end Casper.Blocks
