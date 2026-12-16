/- Actual enclosing butterfly source/runner and shared sync/physical-port interface. -/
import CasperLean.Blocks.ButterflyGeneralTableInputs
import CasperLean.Blocks.ButterflyGeneralStaticOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem butterflyGeneralTable_quant (q : BusConvertQuant) :
    butterflyQuantCode (twiddleGeneralQuantString q)=.ok q.code := by cases q <;> rfl

theorem butterflyGeneralTable_overflow (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    butterflyOverflowCode (twiddleGeneralOverflowString o)=.ok (butterflyGrowthLane p q o).overflowCode := by
  cases o <;> rfl

def butterflyGeneralTableTotalLatency (p : ButterflyP) : ℕ :=
  butterflyGeneralTableLatency p+butterflySyncLatency p

/-- The original source graph, including all three shift branches, cleanup,
and its actual default stage-table child. -/
theorem butterflyGeneralTable_generate (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    butterfly p=.ok (butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyGeneralTableTwSem p stage plan q o)) := by
  have hn : 0<p.nInputs := d.table.inputs_pos
  have hf : 0<p.FFTSize := by have h1:=d.table.stage_lower; have h2:=d.table.stage_upper; change stage ≤ p.FFTSize at h2; omega
  exact butterfly_generate_clean p d.synchronous (by omega) (by omega)
    (by simp [butterflyGeneralTable_type p stage d]) (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho) q.code (butterflyGrowthLane p q o).overflowCode
    (by rw [hq]; exact butterflyGeneralTable_quant q) (by rw [ho]; exact butterflyGeneralTable_overflow p q o)

/-- Exact optional/type-varying enclosing runner, with no twiddle oracle. -/
theorem butterflyGeneralTable_sem (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array TGStream) :
    Netlist.sem fuel (butterfly p) ins T=
      butterflyRunStreams p q.code (butterflyGrowthLane p q o).overflowCode
        (butterflyGeneralTableTwSem p stage plan q o) ins T := by
  rw [butterflyGeneralTable_generate p stage d plan hp q o hq ho]
  exact butterflyRaw_run _ _ _ _ _ _

/-- The initializer succeeds without assuming a successful plan or child semantics. -/
theorem butterflyGeneralTable_generate_exists (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ plan, butterfly p=.ok (butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyGeneralTableTwSem p stage plan q o)) := by
  obtain ⟨plan,hp,_⟩ := butterflyGeneralTable_plan p stage d
  exact ⟨plan,butterflyGeneralTable_generate p stage d plan hp q o hq ho⟩

/-- The actual physical `out` API is the same enclosing runner on its normalized prefix. -/
theorem butterflyGeneralTable_out (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hg : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t=
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  obtain ⟨plan,hp,_⟩ := butterflyGeneralTable_plan p stage d
  have heq := butterflyGeneralTable_generate p stage d plan hp q o hq ho
  rw [heq] at hg
  cases Except.ok.inj hg
  rw [butterflyRaw_out,heq]
  change _=(((butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
    (butterflyGeneralTableTwSem p stage plan q o)).run (butterflyRunOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none
  rw [butterflyRaw_run]

/-- Physical data tags may vary; source reset is a present unsigned one-bit control. -/
abbrev ButterflyGeneralTablePhysicalPrefix (p : ButterflyP) (inp : ℕ → ℕ → Option TV)
    (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool) :=
  ButterflyGeneralStaticPhysicalPrefix p inp T a b (fun s => twiddleStageTwoControl (rst s))

theorem butterflyGeneralTable_physical_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (inp : ℕ → ℕ → Option TV) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePhysicalPrefix p inp T a b rst) :
    ButterflyGeneralTablePrefix p (butterflyRunOutInputs inp T) T a b rst := by
  have h := butterflyGeneralStatic_physical_prefix p d.synchronous inp T a b _ H
  refine ⟨h.aWidth,h.bWidth,h.sWidth,?_,h.aFit,h.bFit,h.sFit,?_,h.aPresent,h.bPresent,h.sPresent,?_⟩
  all_goals intro s hs he; simp [butterflyTwiddleParams,d.synchronous] at he

/-- All parent branches retain the true child sync followed by the original parent delay. -/
theorem butterflyGeneralTable_sem_sync (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) (ht : t ≤ T) :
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
    (butterflyGeneralTable_sync_prefix p stage d plan hp storage q o _ ins T a b rst H)
  rw [h,delayed_delayed,Nat.add_comm (butterflySyncLatency p)]
  rfl

theorem butterflyGeneralTable_out_sync (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hg : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst) :
    nl.out inp fuel 4 t=some ⟨{w:=1,bool:=true},
      delayed (butterflyGeneralTableTotalLatency p) 0 (fun s => if rst s then 1 else 0) t⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hg inp fuel 4 t]
  exact butterflyGeneralTable_sem_sync p stage d q o hq ho fuel t t (butterflyRunOutInputs inp t) a b rst
    (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H) (Nat.le_refl t)

end Casper.Blocks
