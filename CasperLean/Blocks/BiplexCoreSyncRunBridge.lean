/- The original biplex parent runner executes the proved bit-accurate child cascade. -/
import CasperLean.Blocks.BiplexCoreRunProofs
import CasperLean.Blocks.BiplexCoreSyncStageBridge
import CasperLean.Blocks.BiplexCoreSyncLatency

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source physical output order is sync, first data, second data, overflow. -/
def biplexCoreSyncOutputs (p : BiplexCoreP) (ins : Array BcsStream) (T : ℕ) : BcsOutputs :=
  let outs := biplexCoreSyncStageOutputs p ins T p.FFTSize
  #[fsdAt outs T 3,fsdAt outs T 0,fsdAt outs T 1,fsdAt outs T 2]

private theorem bcs_shift_valid (p : BiplexCoreP) (d : BiplexCoreSyncDomain p) :
    (p.hardcodeShifts && p.shiftSchedule.length<p.FFTSize)=false := by
  cases hh : p.hardcodeShifts
  · simp
  · have h := d.shift_schedule hh
    simp [show ¬p.shiftSchedule.length<p.FFTSize by omega]

private theorem bcs_mult_valid (p : BiplexCoreP) (d : BiplexCoreSyncDomain p) :
    (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true := by
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact d.multiplier_codes

/-- Complete actual source execution for arbitrary optional/type-varying inputs.
All child initializers and the parent scheduler are discharged by proved source domains. -/
theorem biplexCore_sync_sem (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) :
    Netlist.sem fuel (biplexCore p) ins T=biplexCoreSyncOutputs p ins T := by
  obtain ⟨children,hchild⟩ := biplexCore_sync_children p d q o hq ho
  rw [biplexCore_sem p children d.inputs_pos d.fft_min d.synchronous
    (bcs_shift_valid p d) (bcs_mult_valid p d) d.bram_text hchild,
    bcsStageOutputs_eq_sync p d q o hq ho children hchild ins T p.FFTSize
      (by have := d.fft_min; omega) (Nat.le_refl _)]
  rfl

/-- Exact source port permutation, including absent samples. -/
theorem biplexCoreSyncOutputs_sample (p : BiplexCoreP) (ins : Array BcsStream)
    (T port t : ℕ) (hp : port<4) :
    ((biplexCoreSyncOutputs p ins T)[port]?.bind (·[t]?)).getD none=
      ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[if port=0 then 3 else port-1]?.bind
        (·[t]?)).getD none := by
  interval_cases port <;> simp [biplexCoreSyncOutputs,fsdAt_sample]

/-- The entire original generated parent, through its actual scheduler and nested
children, has the proved bit-accurate data, Boolean sync and overflow values. -/
theorem biplexCore_sync_sem_values (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (biplexCore p) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).a t⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).b t⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},(biplexCoreSyncTrace p q o x y shift rst p.FFTSize).flags t⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV ((biplexCoreSyncTrace p q o x y shift rst p.FFTSize).sync t)) := by
  rw [biplexCore_sync_sem p d q o hq ho]
  simpa only [biplexCoreSyncOutputs_sample p ins T 1 t (by omega),
    biplexCoreSyncOutputs_sample p ins T 2 t (by omega),
    biplexCoreSyncOutputs_sample p ins T 3 t (by omega),
    biplexCoreSyncOutputs_sample p ins T 0 t (by omega),Nat.reduceEqDiff,↓reduceIte,Nat.reduceSub] using
    biplexCore_sync_final_values p d q o hq ho ins T tyShift x y shift rst H G t ht

/-- The actual parent emits an isolated sync after the complete source stage-delay sum. -/
theorem biplexCore_sync_sem_impulse (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (biplexCore p) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t=t0+biplexCoreSyncLatency p p.FFTSize))) := by
  rw [biplexCore_sync_sem p d q o hq ho,biplexCoreSyncOutputs_sample p ins T 0 t (by omega)]
  exact biplexCore_sync_final_impulse p d q o hq ho ins T tyShift x y shift t0 H G t ht

end Casper.Blocks
