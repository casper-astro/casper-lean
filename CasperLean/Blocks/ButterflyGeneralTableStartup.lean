/- Full parent startup consequences for source table-twiddle butterflies. -/
import CasperLean.Blocks.ButterflyGeneralTableTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Complete actual Growth startup, including ROM-frame, multiplier, parent arithmetic and conversion. -/
theorem butterflyGeneralTableGrowth_sem_data_startup (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) (ht : t ≤ T) (port : ℕ) (hport : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ := by
  have htime : t<butterflyGeneralTableFixedLatency p := by simpa only [butterflyGeneralTableTotalLatency_fixed p (Or.inl hg)] using hstart
  rw [butterflyGeneralTableGrowth_sem_data p stage d hg q o hq ho fuel T t ins a b rst H
    ht port hport,
    butterflyGeneralTableGrowthData_startup p stage q o a b rst t htime]
  simp [field]

/-- Complete actual StaticShift startup, including ROM-frame, multiplier, parent arithmetic and conversion. -/
theorem butterflyGeneralTableStaticShift_sem_data_startup (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) (ht : t ≤ T) (port : ℕ) (hport : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  have htime : t<butterflyGeneralTableFixedLatency p := by simpa only [butterflyGeneralTableTotalLatency_fixed p (Or.inr hh)] using hstart
  rw [butterflyGeneralTableStaticShift_sem_data p stage d hg hh q o hq ho fuel T t ins a b rst H
    ht port hport,
    butterflyGeneralTableStaticShiftData_startup p stage q o a b rst t htime]
  simp [field]

/-- Complete actual Dynamic startup, including ROM-frame, multiplier, parent arithmetic and conversion. -/
theorem butterflyGeneralTableDynamic_sem_data_startup (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false) (hv : (butterflyDynamicReplicate p).TreeValid) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst)
    (tyShift : Ty) (shift : ℕ → ℕ) (hshiftW : tyShift.w=1)
    (hshift : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩) (ht : t ≤ T) (port : ℕ) (hport : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  have htime : t<butterflyGeneralTableDynamicLatency p := by simpa only [butterflyGeneralTableTotalLatency_dynamic p hg hh] using hstart
  rw [butterflyGeneralTableDynamic_sem_data p stage d hg hh hv q o hq ho fuel T t ins a b rst H
    tyShift shift hshiftW hshift ht port hport,
    butterflyGeneralTableDynamicData_startup p stage q o shift a b rst t htime]
  simp [field]

/-- Sync remains zero during the complete mode-dependent parent startup. -/
theorem butterflyGeneralTable_sem_sync_startup (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) (ht : t ≤ T)
    (hstart : t<butterflyGeneralTableTotalLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  rw [butterflyGeneralTable_sem_sync p stage d q o hq ho fuel T t ins a b rst H ht,
    delayed_of_lt 0 _ hstart]

end Casper.Blocks
