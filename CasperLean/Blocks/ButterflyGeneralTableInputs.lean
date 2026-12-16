/- Actual source stage-table twiddle inside butterfly_direct. -/
import CasperLean.Blocks.ButterflyGeneralStaticInputs
import CasperLean.Blocks.TwiddleGeneralTableOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original synchronous stock table-stage mask and legal datapath domain. -/
structure ButterflyGeneralTableDomain (p : ButterflyP) (stage : ℕ) : Prop where
  table : TwiddleGeneralTableDomain (butterflyTwiddleParams p) stage
  synchronous : p.async=false
  coeffs : p.coeffs=coeffGenStageCoeffs stage
  step : p.stepPeriod=((p.FFTSize-stage : ℕ) : ℤ)

def butterflyGeneralTableTwSem (p : ButterflyP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) : Array TGStream → ℕ → Array TGStream :=
  twiddleGeneralRunStreams (tgTableStageContext (butterflyTwiddleParams p) stage plan q o)

def butterflyGeneralTableLatency (p : ButterflyP) : ℕ := tgTableLatency (butterflyTwiddleParams p)

def butterflyGeneralTableA (p : ButterflyP) (a : ℕ → TV) : ℕ → ℕ :=
  delayed (butterflyGeneralTableLatency p) 0 (fun s => (a s).bits)

def butterflyGeneralTableB (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  (tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t).bits

abbrev ButterflyGeneralTablePrefix (p : ButterflyP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) :=
  TwiddleGeneralTablePrefix (butterflyTwiddleParams p) ins T a b rst (fun _ => false)

/-- A stage from three onward has at least four coefficients, hence genuinely
selects the original general twiddle instead of a special-case child. -/
theorem butterflyGeneralTable_type (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage) :
    p.twiddleType="twiddle_general" := by
  have hs := d.table.stage_lower
  have hpow : 4 ≤ (2:ℕ)^(stage-1) := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 2 ≤ stage-1 by omega)
    simpa using h
  have hl : 2<p.coeffs.length := by
    rw [d.coeffs,(coeffGenStageCoeffs_length stage (by omega)).1]
    omega
  rcases hc : p.coeffs with _ | ⟨a,cs⟩
  · simp [hc] at hl
  rcases cs with _ | ⟨b,cs⟩
  · simp [hc] at hl
  rcases cs with _ | ⟨c,cs⟩
  · simp [hc] at hl
  simp [ButterflyP.twiddleType,hc]

theorem butterflyGeneralTable_stage_eq (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage) :
    twiddleGeneralTableStageP (butterflyTwiddleParams p) stage=butterflyTwiddleParams p := by
  apply twiddleGeneralTableStageP_eq _ stage d.coeffs
  simp [butterflyTwiddleParams,d.step]

/-- Actual table planning supplies the source-selected child layout. -/
theorem butterflyGeneralTable_plan (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage) :
    ∃ plan, coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan ∧
      CoeffGenStageDefaultStorage plan := twiddleGeneralTableStage_plan _ stage d.table

/-- Exact default child binding; all nested ROM and arithmetic runners are real. -/
theorem butterflyGeneralTable_subSem (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    subSem (twiddle p.twiddleType (butterflyTwiddleParams p))=.ok (butterflyGeneralTableTwSem p stage plan q o) := by
  rw [butterflyGeneralTable_type p stage d]
  change subSem (twiddleGeneral (butterflyTwiddleParams p) none)=_
  unfold butterflyGeneralTableTwSem
  have h := twiddleGeneralTableStage_subSem (butterflyTwiddleParams p) stage d.table plan hp q o hq ho
  rw [butterflyGeneralTable_stage_eq p stage d] at h
  exact h

/-- Horizon normalization preserves the original physical data/control prefix. -/
theorem butterflyGeneralTable_input_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) :
    ButterflyGeneralTablePrefix p (butterflyTwiddleInputs ins T) T a b rst :=
  butterflyGeneralStatic_input_prefix p d.synchronous ins T a b _ _ H

theorem butterflyGeneralTableB_ty (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) :
    (tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t).ty=
      {w:=2*p.nInputs*(p.inputBitWidth+1)} := by
  have hw : (tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t).ty.w=
      2*p.nInputs*(p.inputBitWidth+1) := by
    unfold tgTableOutput
    rw [busConvertOutput_width,busConvertUniform_output_widths]
    simp [butterflyTwiddleParams,Nat.mul_comm,Nat.mul_left_comm]
  have hty : (tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t).ty=
      {w:=(tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t).ty.w} := rfl
  rw [hty,hw]

/-- Both actual child data streams, including B's extra component bit and all
ROM startup phases, at the parent's arithmetic boundary. -/
theorem butterflyGeneralTable_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) :
    ButterflyTwiddlePrefix p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T
      {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) := by
  have HI := butterflyGeneralTable_input_prefix p stage d ins T a b rst H
  refine ⟨rfl,by simp [butterflyArithmeticBWidth,butterflyGeneralTable_type p stage d],?_,?_⟩
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 0 u (by omega)]
    have h := (tgExpand1Table_controls (butterflyTwiddleParams p) stage d.table plan hp storage q o
      (butterflyTwiddleInputs ins T) T u a b rst (fun _ => false) hu HI).1
    simpa [butterflyGeneralTableTwSem,twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,butterflyTwiddleParams,d.synchronous,tgDataWidth,
      butterflyGeneralTableA,butterflyGeneralTableLatency] using h
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 1 u (by omega)]
    have h := tgConvertTable_value (butterflyTwiddleParams p) stage d.table plan hp storage q o
      (butterflyTwiddleInputs ins T) T u a b rst (fun _ => false) hu HI
    have hv : tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) u=
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},butterflyGeneralTableB p stage q o b rst u⟩ := by
      rw [←butterflyGeneralTableB_ty p stage q o b rst u]
      rfl
    rw [hv] at h
    simpa [butterflyGeneralTableTwSem,twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,butterflyTwiddleParams,d.synchronous] using h

/-- Actual child sync has ordinary full table-twiddle latency and a Boolean tag. -/
theorem butterflyGeneralTable_sync_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst) :
    ∀ u ≤ T, ((butterflyRunTwiddle p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T)[2]?.bind (·[u]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableLatency p) 0 (fun s => if rst s then 1 else 0) u⟩ := by
  intro u hu
  have HI := butterflyGeneralTable_input_prefix p stage d ins T a b rst H
  rw [butterflyRunTwiddle_sample p _ _ _ ins T 2 u (by omega)]
  have h := (tgExpand1Table_controls (butterflyTwiddleParams p) stage d.table plan hp storage q o
    (butterflyTwiddleInputs ins T) T u a b rst (fun _ => false) hu HI).2.1
  simpa [butterflyGeneralTableTwSem,twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,butterflyTwiddleParams,d.synchronous,butterflyGeneralTableLatency,
    twiddleStageTwoControl] using h

end Casper.Blocks
