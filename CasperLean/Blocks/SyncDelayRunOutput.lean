/- Public full-stream and physical-port contracts for the generated sync_delay. -/
import CasperLean.Blocks.SyncDelayRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Actual generated library semantics, preserving every absent or type-varying sample. -/
theorem syncDelay_sem (D fuel T : ℕ) (ins : Array SDRStream) :
    Netlist.sem fuel (syncDelay "sync_delay" D) ins T =
      #[sdrComputed T (sdrMuxTrace D (sdrStageInput ins T))] := by
  rw [syncDelay_eq]
  exact syncDelayDrawing_run D ins T

def syncDelayOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array SDRStream :=
  #[(List.range (T+1)).toArray.map fun t => inp 1 t]

/-- The physical output uses the real runner even for optional, varying-type input. -/
theorem syncDelay_out (D fuel t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (syncDelayDrawing D).out inp fuel 1 t =
      sdrMuxTrace D (sdrStageInput (syncDelayOutInputs inp t) t) t := by
  have h : (syncDelayDrawing D).out inp fuel 1 t =
      ((Netlist.sem fuel (syncDelay "sync_delay" D) (syncDelayOutInputs inp t) t)[0]?.bind
        (·[t]?)).getD none := by
    simp [Netlist.out,syncDelayDrawing,syncDelayOutInputs,syncDelay_eq,Netlist.sem]
  rw [h]
  exact syncDelay_sem_sample D fuel t t (syncDelayOutInputs inp t) (le_refl t)

/-- Physical output for a present finite Boolean prefix. -/
theorem syncDelay_out_value (D fuel t : ℕ) (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool)
    (hs : ∀ u≤t, inp 1 u = some (syncTV (s u))) :
    (syncDelayDrawing D).out inp fuel 1 t = some (syncTV (syncOutput D s t)) := by
  rw [syncDelay_out]
  apply sdrMuxTrace_bool D t t (sdrStageInput (syncDelayOutInputs inp t) t) s
  · intro u hu
    simpa [sdrStageInput,sdrInput,syncDelayOutInputs,show u<t+1 by omega] using hs u hu
  · rfl

/-- A single input pulse appears after precisely D cycles. -/
theorem syncDelay_out_impulse (D fuel t t0 : ℕ) (inp : ℕ → ℕ → Option TV)
    (hs : ∀ u≤t, inp 1 u = some (syncTV (syncImpulse t0 u))) :
    (syncDelayDrawing D).out inp fuel 1 t = some (syncTV (decide (t=t0+D))) := by
  rw [syncDelay_out_value D fuel t inp (syncImpulse t0) hs,syncOutput_impulse]

/-- Any successful source generator yields the same physical output contract. -/
theorem syncDelay_out_value_generated (D fuel t : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool)
    (hs : ∀ u≤t, inp 1 u = some (syncTV (s u))) :
    nl.out inp fuel 1 t = some (syncTV (syncOutput D s t)) := by
  have h : nl = syncDelayDrawing D := Except.ok.inj (hgen.symm.trans (syncDelay_eq D))
  subst nl
  exact syncDelay_out_value D fuel t inp s hs

end Casper.Blocks
