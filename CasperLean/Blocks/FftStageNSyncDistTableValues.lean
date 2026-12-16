/- Source-initialized distributed FFT stage: complete table-dependent data and sync. -/
import CasperLean.Blocks.FftStageNSyncDistTableInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdTableOperandA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyGeneralTableA (fftStageNButterfly p) (fsdPackedA p x y rst)
def fsdTableOperandB (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyGeneralTableB (fftStageNButterfly p) p.FFTStage q o (fsdPackedB p x y rst) (fsdSync p rst)
def fsdShiftBit (p : FftStageNP) (shift : ℕ → ℕ) (t : ℕ) : ℕ := shift t/2^(p.FFTStage-1)%2

def fsdTableData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fsdShiftBit p shift)
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t

def fsdTableOutputWidth (p : FftStageNP) : ℕ :=
  2*p.nInputs*(p.inputBitWidth+if p.bitgrowth then 1 else 0)
def fsdTableOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsdTableOutputWidth p},field [fsdTableOutputWidth p,fsdTableOutputWidth p]
    (fsdTableData p q o x y shift rst t).bits port⟩

/-- Both original physical data outputs, with source commutator timing, actual
ROM coefficients/startup, the extra internal B bit, and all three shift branches. -/
theorem fftStageN_sync_dist_table_sem_data (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsdTableOutput p q o x y shift rst t port) := by
  rw [fsdTable_data_sample p d q o hq ho fuel T t port ins hport]
  have HI := fsdTable_input_prefix p d ins T x y rst H
  have db := fsdTable_butterfly_domain p d
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hv' := hv hg hh
      have hs : ∀ s ≤ T, ((fsdButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},fsdShiftBit p shift s⟩ := by
        intro s hst
        exact fsdButterflyInputs_shift p ins T tyShift shift (by have := d.stage_lower; omega)
          hsw (hshift hg hh) s hst
      have h := butterflyGeneralTableDynamic_sem_syncTV_data (fftStageNButterfly p) p.FFTStage db hg hh hv'
        q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
        (fsdSync p rst) HI {w:=1,bool:=true} (fsdShiftBit p shift) rfl hs ht port hport
      simpa [fsdTableOutput,fsdTableOutputWidth,fsdTableData,hg,hh,fsdTableOperandA,fsdTableOperandB,
        fftStageNButterfly] using h
    · have h := butterflyGeneralTableStaticShift_sem_syncTV_data (fftStageNButterfly p) p.FFTStage db hg hh
        q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
        (fsdSync p rst) HI ht port hport
      simpa [fsdTableOutput,fsdTableOutputWidth,fsdTableData,hg,hh,fsdTableOperandA,fsdTableOperandB,
        fftStageNButterfly] using h
  · have h := butterflyGeneralTableGrowth_sem_syncTV_data (fftStageNButterfly p) p.FFTStage db hg
      q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
      (fsdSync p rst) HI ht port hport
    simpa [fsdTableOutput,fsdTableOutputWidth,fsdTableData,hg,fsdTableOperandA,fsdTableOperandB,
      fftStageNButterfly] using h

/-- The actual reset countdown followed by the complete table-child and parent
sync pipeline. Arbitrary reloads are retained in `fsdSync`. -/
theorem fftStageN_sync_dist_table_sem_sync (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst) (ht : t ≤ T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableTotalLatency (fftStageNButterfly p)) 0
        (fun s => if fsdSync p rst s then 1 else 0) t⟩ := by
  rw [fsdTable_sync_sample p d q o hq ho fuel T t ins]
  exact butterflyGeneralTable_sem_syncTV_sync (fftStageNButterfly p) p.FFTStage
    (fsdTable_butterfly_domain p d) q o hq ho 64 T t (fsdButterflyInputs p ins T)
    (fsdPackedA p x y rst) (fsdPackedB p x y rst) (fsdSync p rst)
    (fsdTable_input_prefix p d ins T x y rst H) ht

end Casper.Blocks
