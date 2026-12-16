/- The real Boolean-tagged stage reset at the table butterfly boundary. -/
import CasperLean.Blocks.ButterflyGeneralTableInputs
import CasperLean.Blocks.TwiddleGeneralTableResetValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev ButterflyGeneralTableSyncPrefix (p : ButterflyP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) :=
  TwiddleGeneralTableSyncPrefix (butterflyTwiddleParams p) ins T a b rst

/-- The actual child receives the same Boolean reset after prefix extraction. -/
theorem butterflyGeneralTable_syncTV_input_prefix (p : ButterflyP) (stage : ℕ)
    (d : ButterflyGeneralTableDomain p stage) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) :
    ButterflyGeneralTableSyncPrefix p (butterflyTwiddleInputs ins T) T a b rst :=
  butterflyGeneralStatic_input_prefix p d.synchronous ins T a b _ _ H

/-- Both actual table child outputs, with the genuine Boolean reset domain. -/
theorem butterflyGeneralTable_syncTV_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) :
    ButterflyTwiddlePrefix p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T
      {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) := by
  have HI := butterflyGeneralTable_syncTV_input_prefix p stage d ins T a b rst H
  refine ⟨rfl,by simp [butterflyArithmeticBWidth,butterflyGeneralTable_type p stage d],?_,?_⟩
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 0 u (by omega)]
    have h := (tgtStageRun_syncTV_controls (butterflyTwiddleParams p) d.synchronous stage d.table plan hp storage q o
      (butterflyTwiddleInputs ins T) T u a b rst hu HI).1
    simpa [butterflyGeneralTableTwSem,butterflyTwiddleParams,tgDataWidth,
      butterflyGeneralTableA,butterflyGeneralTableLatency] using h
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 1 u (by omega)]
    have h := tgtStageRun_syncTV_value (butterflyTwiddleParams p) d.synchronous stage d.table plan hp storage q o
      (butterflyTwiddleInputs ins T) T u a b rst hu HI
    have hv : tgTableOutput (butterflyTwiddleParams p) stage q o b rst (fun _ => false) u=
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},butterflyGeneralTableB p stage q o b rst u⟩ := by
      rw [←butterflyGeneralTableB_ty p stage q o b rst u]
      rfl
    rw [hv] at h
    exact h

/-- Sync is Boolean at both the real input and the real final splitter output. -/
theorem butterflyGeneralTable_syncTV_sync_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTableSyncPrefix p ins T a b rst) :
    ∀ u ≤ T, ((butterflyRunTwiddle p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T)[2]?.bind (·[u]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableLatency p) 0 (fun s => if rst s then 1 else 0) u⟩ := by
  intro u hu
  have HI := butterflyGeneralTable_syncTV_input_prefix p stage d ins T a b rst H
  rw [butterflyRunTwiddle_sample p _ _ _ ins T 2 u (by omega)]
  exact (tgtStageRun_syncTV_controls (butterflyTwiddleParams p) d.synchronous stage d.table plan hp storage q o
    (butterflyTwiddleInputs ins T) T u a b rst hu HI).2

end Casper.Blocks
