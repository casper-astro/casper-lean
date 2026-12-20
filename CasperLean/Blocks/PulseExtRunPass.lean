/- Exact time steps of the pulse_ext residual scheduler. -/
import CasperLean.Blocks.PulseExtRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def pulseExtRelStepTrace (w L : ℕ) (edge act : ℕ → Option TV) (t : ℕ) : Option TV := do
  let c ← pulseExtCountStepTrace w L edge act t
  let k ← (pulseExtConstant w L).evalComb []
  (Prim.relational "a!=b" 0).evalComb [c,k]

/-- The outer `some` records scheduler completion, even for an absent value. -/
def perExpected (w L : ℕ) (edge act : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z], #[z], #[z], #[sdrPast T t (pulseExtCountStepTrace w L edge act)],
    #[z], #[z], #[sdrPast T t (pulseExtRelStepTrace w L edge act)],
    #[sdrPast T t (pulseExtOutputStepTrace w L edge act)],
    #[sdrPast T t (pulseExtOutputStepTrace w L edge act)]]

theorem perExpected_initial (w L : ℕ) (edge act : ℕ → Option TV) (T : ℕ) :
    sdrInitialTrace 9 (runPrim (pulseExtDrawing w L)) T = perExpected w L edge act T 0 := by
  simp [sdrInitialTrace, per_prim, perPrims, perExpected, pulseExtEdge,
    pulseExtConstant, pulseExtCounter, pulseExtOne, pulseExtActive, pulseExtGate,
    Prim.outPorts, List.range_succ]

private theorem perPast_set_zero (T : ℕ) (f : ℕ → Option TV) :
    (Array.replicate (T+1) none).setIfInBounds 0 (some (f 0)) = sdrPast T 1 f := by
  have h : (Array.replicate (T+1) none).set! 0 (some (f 0)) = sdrPast T 1 f := by
    simpa only [sdrPast_zero] using sdrPast_set T 0 f (by omega)
  exact h

private theorem perHead_repeat {α : Type} (n : ℕ) (v : α) (xs : List α) :
    (List.replicate n v ++ v::xs)[0]'(by simp) = v := by
  cases n <;> simp

private theorem perIndex_repeat {α : Type} (n k : ℕ) (v : α) (hk : k ≤ n) :
    (List.replicate n v ++ [v])[k]'(by simp; omega) = v := by
  by_cases h : k < n
  · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
  · have hk' : k = n := by omega
    subst k
    simp [List.getElem_append_right]

private theorem perPast_setIf (T t : ℕ) (f : ℕ → Option TV) (ht : t ≤ T) :
    (sdrPast T t f).setIfInBounds t (some (f t)) = sdrPast T (t+1) f := by
  exact sdrPast_set T t f ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- The first residual scan initializes the counter and computes comparator/gate/output. -/
theorem perPass_first_zero (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive 0
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T 0) =
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T 1, true) := by
  simp [sdrPass, sdrVisit, per_prim, per_drivers, perPrims, perActive, perStart, perExpected,
    sdrPast_zero, ← perPast_set_zero, perHead_repeat, pulseExtCountStepTrace,
    pulseExtRelStepTrace, pulseExtOutputStepTrace, perStageActive,
    pulseExtCounter, pulseExtConstant, pulseExtEdge, pulseExtOne, pulseExtActive, pulseExtGate,
    Option.bind_assoc, Prim.arity, Prim.initNeeds, Prim.initState, Prim.outPorts,
    Prim.stateful, Prim.latency, pure, Id.run, bind, Bind.bind, runBlockStreams,
    List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- A successor-cycle scan executes the counter transition before comparator/gate/output. -/
theorem perPass_first_succ (w L : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1 ≤ T) :
    sdrPass 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive (u+1)
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (u+1)) =
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (u+2), true) := by
  unfold perExpected
  rw [← perPast_setIf T (u+1) (pulseExtCountStepTrace w L (perStageEdge ins T) (perStageActive ins T)) hu,
    ← perPast_setIf T (u+1) (pulseExtRelStepTrace w L (perStageEdge ins T) (perStageActive ins T)) hu,
    ← perPast_setIf T (u+1) (pulseExtOutputStepTrace w L (perStageEdge ins T) (perStageActive ins T)) hu]
  simp [sdrPass, sdrVisit, per_prim, per_drivers, perPrims, perActive, perStart,
    sdrPast, pulseExtCountStepTrace, pulseExtRelStepTrace, pulseExtOutputStepTrace,
    pulseExtCounter, pulseExtConstant, pulseExtEdge, pulseExtOne, pulseExtActive, pulseExtGate,
    perStageEdge, perStageActive, perIndex_repeat, Option.bind_assoc,
    Prim.arity, Prim.outPorts, Prim.stateful, Prim.latency, pure, Id.run, bind, Bind.bind,
    runBlockStreams, List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    show u < T+1 by omega, show u+1 < T+1 by omega, hu]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- A second scan is inert because all four residual values are already computed. -/
theorem perPass_second (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    sdrPass 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive t
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (t+1)) =
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (t+1), false) := by
  simp [sdrPass, sdrVisit, perActive, perExpected, sdrPast, show t < T+1 by omega,
    pure, Id.run, bind, Bind.bind, List.range_succ,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

theorem perPass_first (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    sdrPass 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive t
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T t) =
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (t+1), true) := by
  cases t with
  | zero => exact perPass_first_zero w L ins T
  | succ u => exact perPass_first_succ w L ins T u ht

end Casper.Blocks
