/- Physical `out` contract of the complete original synchronous biplex core. -/
import CasperLean.Blocks.BiplexCoreSyncRunBridge

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexCoreSyncOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array BcsStream :=
  (List.range 4).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem bcs_inports (p : BiplexCoreP) (children : ℕ → Netlist FSN) :
    (bcsRaw p children).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)=[1,2,3,4] := by
  simp [bcsRaw,bcsKeys,bcsPrim,List.filterMap_map,Function.comp_def]

/-- The generated parent's original physical `out` API uses exactly its four
source inputs and agrees with the proved library execution at that cycle. -/
theorem biplexCore_sync_out_eq_sem (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BiplexNode) (hg : biplexCore p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t=
      ((Netlist.sem fuel (biplexCore p) (biplexCoreSyncOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  obtain ⟨children,hchild⟩ := biplexCore_sync_children p d q o hq ho
  have hs : (p.hardcodeShifts && p.shiftSchedule.length<p.FFTSize)=false := by
    cases hh : p.hardcodeShifts
    · simp
    · have h := d.shift_schedule hh
      simp [show ¬p.shiftSchedule.length<p.FFTSize by omega]
  have hm : (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true := by
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact d.multiplier_codes
  have hc := biplexCore_generate_clean p children d.inputs_pos d.fft_min hs hm d.bram_text hchild
  have hnl : nl=bcsRaw p children := by
    rw [bcsRaw_eq p children d.synchronous]
    exact Except.ok.inj (hg.symm.trans hc)
  rw [hg]
  change nl.out inp fuel port t=((nl.run (biplexCoreSyncOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none
  rw [hnl]
  have hnin : ((bcsRaw p children).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0=4 := by
    rw [bcs_inports p children]
    rfl
  exact congrArg (fun n : ℕ =>
    (((bcsRaw p children).run
      ((List.range n).toArray.map fun k =>
        (List.range (t+1)).toArray.map fun s => inp (k+1) s) t)[port-1]?.bind
      (·[t]?)).getD none) hnin

theorem biplexCoreSyncOutInputs_sample (inp : ℕ → ℕ → Option TV) (T k t : ℕ)
    (hk : k<4) (ht : t≤T) :
    ((biplexCoreSyncOutInputs inp T)[k]?.bind (·[t]?)).getD none=inp (k+1) t := by
  simp [biplexCoreSyncOutInputs,hk,show t<T+1 by omega]

/-- Present packed source ports and Boolean sync; only used dynamic shift inputs
need presence, and no raw data-fit assumption is imposed at the parent input. -/
structure BiplexCoreSyncPhysicalPrefix (p : BiplexCoreP) (inp : ℕ → ℕ → Option TV)
    (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, inp 3 s=some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p 1)},x s⟩
  bPresent : ∀ s≤T, inp 4 s=some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p 1)},y s⟩
  resetPresent : ∀ s≤T, inp 1 s=some (syncTV (rst s))
  shiftPresent : ∀ k, 1≤k → k≤p.FFTSize → biplexCoreStageGrowth p k=false →
    p.hardcodeShifts=false → ∀ s≤T, inp 2 s=some ⟨tyShift,shift s⟩

theorem biplexCore_sync_physical_prefix (p : BiplexCoreP) (inp : ℕ → ℕ → Option TV)
    (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncPhysicalPrefix p inp T tyShift x y shift rst) :
    BiplexCoreSyncInputPrefix p (biplexCoreSyncOutInputs inp T) T tyShift x y shift rst where
  aPresent := by
    intro s hs
    simpa [biplexCoreSyncOutInputs_sample inp T 2 s (by omega) hs] using H.aPresent s hs
  bPresent := by
    intro s hs
    simpa [biplexCoreSyncOutInputs_sample inp T 3 s (by omega) hs] using H.bPresent s hs
  resetPresent := by
    intro s hs
    simpa [biplexCoreSyncOutInputs_sample inp T 0 s (by omega) hs] using H.resetPresent s hs
  shiftPresent := by
    intro k hk hN hg hh s hs
    simpa [biplexCoreSyncOutInputs_sample inp T 1 s (by omega) hs] using H.shiftPresent k hk hN hg hh s hs

/-- The original source drawing's physical data, overflow and sync outputs after
all actual stages. Neither parent execution nor intermediate arithmetic is assumed. -/
theorem biplexCore_sync_out_values (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BiplexNode) (hg : biplexCore p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncPhysicalPrefix p inp t tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) :
    nl.out inp fuel 2 t=some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
      (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).a t⟩ ∧
    nl.out inp fuel 3 t=some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
      (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).b t⟩ ∧
    nl.out inp fuel 4 t=some ⟨{w:=p.nInputs},(biplexCoreSyncTrace p q o x y shift rst p.FFTSize).flags t⟩ ∧
    nl.out inp fuel 1 t=some (syncTV ((biplexCoreSyncTrace p q o x y shift rst p.FFTSize).sync t)) := by
  simp only [biplexCore_sync_out_eq_sem p d q o hq ho nl hg inp fuel,Nat.reduceSub]
  exact biplexCore_sync_sem_values p d q o hq ho fuel (biplexCoreSyncOutInputs inp t) t tyShift
    x y shift rst (biplexCore_sync_physical_prefix p inp t tyShift x y shift rst H) G t (Nat.le_refl _)

/-- Exact isolated-sync timing on the source parent's physical output port. -/
theorem biplexCore_sync_out_impulse (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BiplexNode) (hg : biplexCore p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 : ℕ)
    (H : BiplexCoreSyncPhysicalPrefix p inp t tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift) :
    nl.out inp fuel 1 t=some (syncTV (decide (t=t0+biplexCoreSyncLatency p p.FFTSize))) := by
  rw [biplexCore_sync_out_eq_sem p d q o hq ho nl hg inp fuel 1 t]
  exact biplexCore_sync_sem_impulse p d q o hq ho fuel (biplexCoreSyncOutInputs inp t) t tyShift
    x y shift t0 (biplexCore_sync_physical_prefix p inp t tyShift x y shift (syncImpulse t0) H) G t (Nat.le_refl _)

end Casper.Blocks
