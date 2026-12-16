/- Source converter flag predicates and the actual registered incoming-flag merge. -/
import CasperLean.Blocks.FftStageNSyncDistTableValues
import CasperLean.Blocks.FftStageNSyncDistFlags

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdTableRawFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthFlags (fftStageNButterfly p) q o
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftFlags (fftStageNButterfly p) q o
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t
  else butterflyDynamicFlags (fftStageNButterfly p) q o (fsdShiftBit p shift)
    (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t

/-- Source flags include the stock converter predicate and its one-cycle comparison. -/
def fsdTableChildFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (fsdTableRawFlags p q o x y shift rst s).bits i ≠ 0 then 1 else 0) t,1))

/-- The actual butterfly flag port before the enclosing Logical register. -/
theorem fsdTable_child_flags (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (T t : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) :
    ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},fsdTableChildFlags p q o x y shift rst t⟩ := by
  rw [fsdButterfly_sample p ins T 2 t (by omega)]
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
      have h := butterflyGeneralTableDynamic_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage db hg hh hv'
        q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
        (fsdSync p rst) HI {w:=1,bool:=true} (fsdShiftBit p shift) rfl hs ht
      simpa [fsdTableChildFlags,fsdTableRawFlags,hg,hh,fsdTableOperandA,fsdTableOperandB,
        fftStageNButterfly] using h
    · have h := butterflyGeneralTableStaticShift_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage db hg hh
        q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
        (fsdSync p rst) HI ht
      simpa [fsdTableChildFlags,fsdTableRawFlags,hg,hh,fsdTableOperandA,fsdTableOperandB,
        fftStageNButterfly] using h
  · have h := butterflyGeneralTableGrowth_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage db hg
      q o hq ho 64 T t (fsdButterflyInputs p ins T) (fsdPackedA p x y rst) (fsdPackedB p x y rst)
      (fsdSync p rst) HI ht
    simpa [fsdTableChildFlags,fsdTableRawFlags,hg,fsdTableOperandA,fsdTableOperandB,
      fftStageNButterfly] using h

/-- The final flag bus includes the original one-cycle incoming-flag merge. -/
theorem fftStageN_sync_dist_table_sem_flags (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) (x y shift incoming : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (hi : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},incoming s⟩)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0 (fun s => fsdFlagOr p.nInputs
        (fsdTableChildFlags p q o x y shift rst s) (incoming s)) t⟩ := by
  rw [fftStageN_sync_dist_table_sem p d q o hq ho]
  have hf : ∀ s ≤ T, ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nInputs},fsdTableChildFlags p q o x y shift rst s⟩ :=
    fun s hs => fsdTable_child_flags p d q o hq ho T s ins x y shift rst H tyShift hsw hshift hv hs
  simpa [fftStageNSyncDistStreams] using
    fsdLogical_value p ins T (fsdTableChildFlags p q o x y shift rst) incoming hf hi t ht

end Casper.Blocks
