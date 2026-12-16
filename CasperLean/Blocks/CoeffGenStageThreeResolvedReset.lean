/- Boolean-tagged reset transport for the resolved source coefficient table. -/
import CasperLean.Blocks.CoeffGenStageThreeResolved
import CasperLean.Blocks.CoeffGenTableResetOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Only the low reset bit controls the source table counter. The resolved
    coefficient child and all misc data are unchanged by retagging reset. -/
theorem coeffGenStageResolved_sem_reset_congr (p : CoeffGenP) (stage : ℕ)
    (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins ins' : Array CGTableStream) (fuel T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2))
    (hm : p.misc=true → cgtInput ins T 1 = cgtInput ins' T 1) :
    Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins T =
    Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins' T := by
  rw [coeffGenStage_sem p stage hs hf
      (coeffGenStageResolvedOverride p stage dist words) plan hp,
    coeffGenStage_sem p stage hs hf
      (coeffGenStageResolvedOverride p stage dist words) plan hp]
  apply coeffGenTableRunStreams_sync_reset_congr
    (coeffGenStageResolvedContext p stage plan dist words)
  · simpa [coeffGenStageResolvedContext,coeffGenStageParams] using ha
  · exact hr
  · simpa [coeffGenStageResolvedContext,coeffGenStageParams] using hm

/-- A present reset with matching low bit gives the actual resolved packed
    coefficient, independent of reset metadata. -/
theorem coeffGenStageResolved_sem_reset_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        some (if rst s then 1 else 0))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins T)[0]?.bind
        (·[t]?)).getD none =
      some (coeffGenStageResolvedCanonicalValue p stage dist words rst
        (fun _ => true) t) := by
  let ins' := coeffGenTableResetInputs ins T rst
  have heq := coeffGenStageResolved_sem_reset_congr p stage (by omega) hf ha
    plan hp dist words ins ins' fuel T
    (by
      intro s hst
      rw [show ((ins'[0]?.bind (·[s]?)).getD none) =
          some (twiddleStageTwoControl (rst s)) from
        coeffGenTableResetInputs_reset ins T rst s hst,hr s hst]
      cases rst s <;> simp [twiddleStageTwoControl])
    (fun _ => (coeffGenTableResetInputs_misc ins T rst).symm)
  rw [heq]
  let controls : CoeffGenStageControls p ins' T :=
    { rst := rst, en := fun _ => true
      reset_input := coeffGenTableResetInputs_reset ins T rst
      enable_input := by simp [ha] }
  have h := coeffGenStageResolved_sem_value p stage hs hf plan hp dist words
    ins' T controls fuel t ht
  rw [coeffGenStageResolvedValue_eq_canonical p stage hs hf plan hp dist words]
    at h
  exact h

/-- The actual Boolean sync-delay output is a valid resolved coefficient reset. -/
theorem coeffGenStageResolved_sem_syncTV (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some (syncTV (rst s)))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins T)[0]?.bind
        (·[t]?)).getD none =
      some (coeffGenStageResolvedCanonicalValue p stage dist words rst
        (fun _ => true) t) := by
  apply coeffGenStageResolved_sem_reset_value p stage hs hf ha plan hp dist words
    ins T rst (fun s hst => ?_) fuel t ht
  rw [hr s hst]
  cases rst s <;> simp [syncTV]

end Casper.Blocks
