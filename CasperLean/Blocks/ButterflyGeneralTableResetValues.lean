/- All source butterfly shift branches with genuine Boolean table reset inputs. -/
import CasperLean.Blocks.ButterflyGeneralTableResetInputs
import CasperLean.Blocks.ButterflyGeneralTableOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Both physical data halves of the original Growth branch, with the actual
table ROM coefficient stream and child conversion retained. -/
theorem butterflyGeneralTableGrowth_sem_syncTV_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst)  (ht : t ≤ T)
    (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
        (butterflyGrowthData p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyGrowth_sem_data_value p d.synchronous hg d.table.inputs_pos d.table.input_width_pos d.table.input_bp (by omega)
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) ht port hport

/-- The physical flag bus uses the original stock converter predicate and its
one-cycle comparison register; no ideal-overflow or zero-flag claim is assumed. -/
theorem butterflyGeneralTableGrowth_sem_syncTV_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst)  (ht : t ≤ T) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyGrowthFlags p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyGrowth_sem_flags_value p d.synchronous hg d.table.inputs_pos d.table.input_width_pos d.table.input_bp (by omega)
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) ht


/-- Both physical data halves of the original StaticShift branch, with the actual
table ROM coefficient stream and child conversion retained. -/
theorem butterflyGeneralTableStaticShift_sem_syncTV_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst)  (ht : t ≤ T)
    (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
        (butterflyStaticShiftData p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyStaticShift_sem_data_value p d.synchronous hg hh d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) ht port hport

/-- The physical flag bus uses the original stock converter predicate and its
one-cycle comparison register; no ideal-overflow or zero-flag claim is assumed. -/
theorem butterflyGeneralTableStaticShift_sem_syncTV_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst)  (ht : t ≤ T) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyStaticShift_sem_flags_value p d.synchronous hg hh d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) ht


/-- Both physical data halves of the original Dynamic branch, with the actual
table ROM coefficient stream and child conversion retained. -/
theorem butterflyGeneralTableDynamic_sem_syncTV_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) (tyShift : Ty) (shift : ℕ → ℕ) (hshiftW : tyShift.w=1)
    (hshift : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩) (ht : t ≤ T)
    (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
        (butterflyDynamicData p q o shift (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyDynamic_sem_data_value p d.synchronous hg hh hv d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)} tyShift
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) shift
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) hshiftW hshift ht port hport

/-- The physical flag bus uses the original stock converter predicate and its
one-cycle comparison register; no ideal-overflow or zero-flag claim is assumed. -/
theorem butterflyGeneralTableDynamic_sem_syncTV_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) (tyShift : Ty) (shift : ℕ → ℕ) (hshiftW : tyShift.w=1)
    (hshift : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩) (ht : t ≤ T) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyDynamicFlags p q o shift (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyDynamic_sem_flags_value p d.synchronous hg hh hv d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)} tyShift
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) shift
    (butterflyGeneralTable_syncTV_prefix p stage d plan hp storage q o _ ins T a b rst H) hshiftW hshift ht


/-- Actual parent sync with the Boolean input tag preserved at the child boundary. -/
theorem butterflyGeneralTable_sem_syncTV_sync (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) (ht : t ≤ T) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableTotalLatency p) 0 (fun s => if rst s then 1 else 0) t⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hn : 0<p.nInputs := d.table.inputs_pos
  have hf : 0<p.FFTSize := by have h1:=d.table.stage_lower; have h2:=d.table.stage_upper; change stage ≤ p.FFTSize at h2; omega
  have h := butterfly_sem_sync_value p d.synchronous hn (by omega) (by simp [butterflyGeneralTable_type p stage d])
    (butterflyGeneralTableTwSem p stage plan q o) (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    q.code (butterflyGrowthLane p q o).overflowCode
    (by rw [hq]; exact butterflyGeneralTable_quant q) (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins ht {w:=1,bool:=true}
    (delayed (butterflyGeneralTableLatency p) 0 (fun s => if rst s then 1 else 0))
    (butterflyGeneralTable_syncTV_sync_prefix p stage d plan hp storage q o _ ins T a b rst H)
  rw [h,delayed_delayed,Nat.add_comm (butterflySyncLatency p)]
  rfl

end Casper.Blocks
