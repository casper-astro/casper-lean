/- Source-generated coefficient values with Boolean or otherwise retagged reset inputs. -/
import CasperLean.Blocks.CoeffGenTableResetStreams
import CasperLean.Blocks.CoeffGenStageDefaultOutput
import CasperLean.Blocks.SyncDelayProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Replace reset with its unsigned Boolean encoding and retain the physical misc
prefix. Only these two input ports exist in a synchronous table drawing. -/
def coeffGenTableResetInputs (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool) :
    Array CGTableStream :=
  #[(List.range (T+1)).toArray.map (fun s => some (twiddleStageTwoControl (rst s))),
    cgtInput ins T 1]

/-- The normalized reset has the exact unsigned metadata expected by the original
typed coefficient contracts. -/
theorem coeffGenTableResetInputs_reset (ins : Array CGTableStream) (T : ℕ)
    (rst : ℕ → Bool) (s : ℕ) (hs : s≤T) :
    ((coeffGenTableResetInputs ins T rst)[0]?.bind (·[s]?)).getD none =
      some (twiddleStageTwoControl (rst s)) := by
  simp [coeffGenTableResetInputs,show s<T+1 by omega]

/-- Normalization preserves every optional misc sample, including changing types. -/
theorem coeffGenTableResetInputs_misc (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool) :
    cgtInput (coeffGenTableResetInputs ins T rst) T 1 = cgtInput ins T 1 := by
  apply Array.ext
  · simp [cgtInput]
  · intro i hi hj
    have hit : i<T+1 := by simpa [cgtInput] using hi
    simp [cgtInput,coeffGenTableResetInputs,hit]

/-- Every successful source table initializer preserves its complete output arrays
when reset presence and low bits agree. Other physical ports retain their streams. -/
theorem coeffGenTable_sem_sync_reset_congr (p : CoeffGenP) (ha : p.async=false)
    (a b : ℤ) (cs : List ℤ) (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan p=.ok plan)
    (ins ins' : Array CGTableStream) (fuel T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2))
    (hm : p.misc=true → cgtInput ins T 1 = cgtInput ins' T 1) :
    Netlist.sem fuel (coeffGen p none) ins T = Netlist.sem fuel (coeffGen p none) ins' T := by
  rw [coeffGenTable_sem p a b cs hfft hcs none plan hp,
    coeffGenTable_sem p a b cs hfft hcs none plan hp]
  exact coeffGenTableRunStreams_sync_reset_congr ⟨p,plan,none⟩ ha ins ins' T hr hm

/-- Legal synchronous stage tables have the same reset congruence without a
successful-plan hypothesis; the actual source planner supplies that witness. -/
theorem coeffGenStage_sem_sync_reset_congr (p : CoeffGenP) (stage : ℕ)
    (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (ins ins' : Array CGTableStream) (fuel T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2))
    (hm : p.misc=true → cgtInput ins T 1 = cgtInput ins' T 1) :
    Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T =
      Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins' T := by
  obtain ⟨plan,hp,_⟩ := coeffGenStage_plan p stage hs hf
  rw [coeffGenStage_sem p stage hs hf none plan hp,
    coeffGenStage_sem p stage hs hf none plan hp]
  apply coeffGenTableRunStreams_sync_reset_congr
    ⟨coeffGenStageParams p stage,plan,none⟩
  · simpa [coeffGenStageParams] using ha
  · exact hr
  · simpa [coeffGenStageParams] using hm

/-- Stock synchronous coefficient values require a present reset low bit; no reset
width, binary point, signedness or Boolean-tag assumption is needed. -/
theorem coeffGenStage_default_sem_reset_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        some (if rst s then 1 else 0))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageDefaultValue p stage rst (fun _ => true) t) := by
  let ins' := coeffGenTableResetInputs ins T rst
  have heq := coeffGenStage_sem_sync_reset_congr p stage (by omega) hf ha ins ins' fuel T
    (by
      intro s hst
      rw [show ((ins'[0]?.bind (·[s]?)).getD none) = some (twiddleStageTwoControl (rst s)) from
        coeffGenTableResetInputs_reset ins T rst s hst,hr s hst]
      cases rst s <;> simp [twiddleStageTwoControl])
    (fun _ => (coeffGenTableResetInputs_misc ins T rst).symm)
  rw [heq]
  let controls : CoeffGenStageControls p ins' T :=
    { rst := rst, en := fun _ => true
      reset_input := coeffGenTableResetInputs_reset ins T rst
      enable_input := by simp [ha] }
  exact coeffGenStage_default_sem_value p stage hs hf hwidth hlimit hshare hdec ins' T controls fuel t ht

/-- In particular, the Boolean-tagged output of the actual sync-delay block is a
valid reset for the stock coefficient table, with its exact source ROM values. -/
theorem coeffGenStage_default_sem_syncTV (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize) (ha : p.async=false)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some (syncTV (rst s)))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageDefaultValue p stage rst (fun _ => true) t) := by
  apply coeffGenStage_default_sem_reset_value p stage hs hf ha hwidth hlimit hshare hdec ins T rst
    (fun s hst => ?_) fuel t ht
  rw [hr s hst]
  cases rst s <;> simp [syncTV]

end Casper.Blocks
