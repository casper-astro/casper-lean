/- Public source-generated FFT-stage table twiddle: exact data and control outputs. -/
import CasperLean.Blocks.TwiddleGeneralTableControls
import CasperLean.Blocks.TwiddleGeneralOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source planning succeeds in the stock shared/decimated stage domain. -/
theorem twiddleGeneralTableStage_plan (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage) :
    ∃ plan, coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan ∧
      CoeffGenStageDefaultStorage plan :=
  coeffGenStage_default_plan_storage (twiddleGeneralCoeffParams p) stage d.stage_lower d.stage_upper
    d.coeff_width d.coeff_limit d.sharing d.decimation

/-- All child-generator binds and cleanup of the original stage table twiddle. -/
theorem twiddleGeneralTableStage_generate (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    twiddleGeneral (twiddleGeneralTableStageP p stage) none=.ok (tgTableStageContext p stage plan q o).graph := by
  have hf : 0<p.FFTSize := by have := d.stage_lower; have := d.stage_upper; omega
  have hc : 0<p.coeffBitWidth := by rw [d.coeff_width]; omega
  exact twiddleGeneralTable_generate (twiddleGeneralTableStageP p stage) plan d.inputs_pos hf d.input_width_pos
    hc d.input_bp d.fanout_pos d.fixed_point (coeffGenStageCoeffs_length stage (by have := d.stage_lower; omega)).2
    hp q o hq ho

/-- Actual enclosing runner, with arbitrary optional and type-varying traces. -/
theorem twiddleGeneralTableStage_sem (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array TGStream) :
    Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T=
      twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T := by
  rw [twiddleGeneralTableStage_generate p stage d plan hp q o hq ho]
  exact twiddleGeneralRaw_run _ _ _

/-- No source-plan witness or coefficient oracle is assumed: the original stage
initializer computes its actual table and every nested runner. -/
theorem twiddleGeneralTableStage_generate_exists (p : TwiddleP) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ plan, coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan ∧
      twiddleGeneral (twiddleGeneralTableStageP p stage) none=.ok (tgTableStageContext p stage plan q o).graph := by
  obtain ⟨plan,hp,_⟩ := twiddleGeneralTableStage_plan p stage d
  exact ⟨plan,hp,twiddleGeneralTableStage_generate p stage d plan hp q o hq ho⟩

/-- Actual library semantics available to the FFT butterfly. -/
theorem twiddleGeneralTableStage_subSem (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    subSem (twiddleGeneral (twiddleGeneralTableStageP p stage) none)=
      .ok (twiddleGeneralRunStreams (tgTableStageContext p stage plan q o)) := by
  rw [twiddleGeneralTableStage_generate p stage d plan hp q o hq ho]
  change Except.ok (fun ins T => (tgTableStageContext p stage plan q o).graph.run ins T)=_
  congr 1
  funext ins T
  exact twiddleGeneralRaw_run _ _ _

/-- Actual B output: ROM-selected complex coefficient, delayed data, timed
multiplier, then the configured rounding/overflow conversion. -/
theorem twiddleGeneralTableStage_sem_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[1]?.bind (·[t]?)).getD none=
      some (tgTableOutput p stage q o b rst en t) := by
  obtain ⟨plan,hp,storage⟩ := twiddleGeneralTableStage_plan p stage d
  rw [twiddleGeneralTableStage_sem p stage d plan hp q o hq ho]
  have h := tgConvertTable_value p stage d plan hp storage q o ins T t a b rst en ht H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha] using h

/-- Actual A/sync/valid outputs use ordinary total latency in both async modes. -/
theorem twiddleGeneralTableStage_sem_controls (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fun s => (a s).bits) t⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (rst s)).bits) t⟩ ∧
    (p.async=true → ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (en s)).bits) t⟩) := by
  obtain ⟨plan,hp,storage⟩ := twiddleGeneralTableStage_plan p stage d
  rw [twiddleGeneralTableStage_sem p stage d plan hp q o hq ho]
  have h := tgExpand1Table_controls p stage d plan hp storage q o ins T t a b rst en ht H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha] using h

/-- The original physical B port, using exactly the normalized finite input prefix. -/
theorem twiddleGeneralTableStage_out_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool)
    (H : TwiddleGeneralTablePrefix p (tgOutInputs p inp t) t a b rst en)
    (nl : Netlist TW) (hg : twiddleGeneral (twiddleGeneralTableStageP p stage) none=.ok nl) :
    nl.out inp fuel 2 t=some (tgTableOutput p stage q o b rst en t) := by
  obtain ⟨plan,hp,storage⟩ := twiddleGeneralTableStage_plan p stage d
  rw [twiddleGeneralTableStage_generate p stage d plan hp q o hq ho] at hg
  cases Except.ok.inj hg
  rw [twiddleGeneralRaw_out]
  have h := tgConvertTable_value p stage d plan hp storage q o (tgOutInputs p inp t) t t a b rst en (Nat.le_refl t) H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,tgOutInputs,ha] using h

end Casper.Blocks
