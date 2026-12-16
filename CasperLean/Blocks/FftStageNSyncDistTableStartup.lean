/- Fitted stage outputs and conservative startup guaranteed by the actual table pipeline. -/
import CasperLean.Blocks.FftStageNSyncDistTableFlags
import CasperLean.Blocks.ButterflyGeneralTableTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every extracted physical data field fits its source output width. -/
theorem fsdTableOutput_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) (hp : port<2) :
    (fsdTableOutput p q o x y shift rst t port).bits<2^(fsdTableOutputWidth p) := by
  interval_cases port <;> simp only [fsdTableOutput,field]
  all_goals exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- All three source arithmetic branches have real zero fill, even though their
coefficient ROM may already be emitting nonzero entries during part of startup. -/
theorem fsdTableData_startup (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    (fsdTableData p q o x y shift rst t).bits=0 := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hl := butterflyGeneralTableTotalLatency_dynamic (fftStageNButterfly p) hg hh
      rw [hl] at ht
      have h := butterflyGeneralTableDynamicData_startup (fftStageNButterfly p) p.FFTStage q o (fsdShiftBit p shift)
        (fsdPackedA p x y rst) (fsdPackedB p x y rst) (fsdSync p rst) t ht
      simpa [fsdTableData,hg,hh,fsdTableOperandA,fsdTableOperandB] using h
    · have hl := butterflyGeneralTableTotalLatency_fixed (fftStageNButterfly p) (Or.inr hh)
      rw [hl] at ht
      have h := butterflyGeneralTableStaticShiftData_startup (fftStageNButterfly p) p.FFTStage q o
        (fsdPackedA p x y rst) (fsdPackedB p x y rst) (fsdSync p rst) t ht
      simpa [fsdTableData,hg,hh,fsdTableOperandA,fsdTableOperandB] using h
  · have hl := butterflyGeneralTableTotalLatency_fixed (fftStageNButterfly p) (Or.inl hg)
    rw [hl] at ht
    have h := butterflyGeneralTableGrowthData_startup (fftStageNButterfly p) p.FFTStage q o
      (fsdPackedA p x y rst) (fsdPackedB p x y rst) (fsdSync p rst) t ht
    simpa [fsdTableData,hg,fsdTableOperandA,fsdTableOperandB] using h

/-- Pure output-field startup, reusable with every actual data port theorem. -/
theorem fsdTableOutput_startup (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ)
    (ht : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    fsdTableOutput p q o x y shift rst t port=⟨{w:=fsdTableOutputWidth p},0⟩ := by
  simp [fsdTableOutput,fsdTableData_startup p q o x y shift rst t ht,field]

/-- Source-generated, finite-prefix startup of both physical data ports. This
claims the proven table/butterfly fill interval, not an ideal commutator delay. -/
theorem fftStageN_sync_dist_table_sem_data_startup (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) (hfill : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=fsdTableOutputWidth p},0⟩ := by
  rw [fftStageN_sync_dist_table_sem_data p d q o hq ho fuel T t port ins x y shift rst H
    tyShift hsw hshift hv ht hport,fsdTableOutput_startup p q o x y shift rst t port hfill]

end Casper.Blocks
