/- Exact time steps of the original pulse_ext residual scheduler. -/
import CasperLean.Blocks.PulseExtRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The outer `some` records scheduler completion, even for an absent value. -/
def perExpected (w L : ℕ) (edge : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z], #[z], #[z], #[sdrPast T t (pulseExtCountTrace w L edge)],
    #[sdrPast T t (pulseExtOutputTrace w L edge)],
    #[sdrPast T t (pulseExtOutputTrace w L edge)]]

theorem perExpected_initial (w L : ℕ) (edge : ℕ → Option TV) (T : ℕ) :
    sdrInitialTrace 6 (runPrim (pulseExtDrawing w L)) T = perExpected w L edge T 0 := by
  simp [sdrInitialTrace, per_prim, perPrims, perExpected, pulseExtEdge,
    pulseExtConstant, pulseExtCounter, Prim.outPorts, List.range_succ]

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
/-- The first residual scan initializes the counter and computes comparator/output. -/
theorem perPass_first_zero (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive 0 (perExpected w L (perStageEdge ins T) T 0) =
      (perExpected w L (perStageEdge ins T) T 1, true) := by
  simp [sdrPass, sdrVisit, per_prim, per_drivers, perPrims, perActive, perStart, perExpected,
    sdrPast_zero, ← perPast_set_zero, perHead_repeat, pulseExtCountTrace, pulseExtOutputTrace,
    pulseExtCounter, pulseExtConstant, pulseExtEdge, Option.bind_assoc,
    Prim.arity, Prim.initNeeds, Prim.initState, Prim.outPorts, Prim.stateful, Prim.latency,
    pure, Id.run, bind, Bind.bind, runBlockStreams,
    List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- A successor-cycle scan executes the real counter transition before the comparator. -/
theorem perPass_first_succ (w L : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1 ≤ T) :
    sdrPass 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive (u+1) (perExpected w L (perStageEdge ins T) T (u+1)) =
      (perExpected w L (perStageEdge ins T) T (u+2), true) := by
  have huT : u ≤ T := by omega
  unfold perExpected
  rw [← perPast_setIf T (u+1) (pulseExtCountTrace w L (perStageEdge ins T)) hu,
    ← perPast_setIf T (u+1) (pulseExtOutputTrace w L (perStageEdge ins T)) hu]
  simp [sdrPass, sdrVisit, per_prim, per_drivers, perPrims, perActive, perStart,
    sdrPast, pulseExtCountTrace, pulseExtOutputTrace, pulseExtCounter, pulseExtConstant,
    pulseExtEdge, perStageEdge, perIndex_repeat, Option.bind_assoc,
    Prim.arity, Prim.outPorts, Prim.stateful, Prim.latency, pure, Id.run, bind, Bind.bind,
    runBlockStreams, List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    show u < T+1 by omega, show u+1 < T+1 by omega, hu, huT]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- A second scan is inert because all three residual values are already computed. -/
theorem perPass_second (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    sdrPass 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive t (perExpected w L (perStageEdge ins T) T (t+1)) =
      (perExpected w L (perStageEdge ins T) T (t+1), false) := by
  simp [sdrPass, sdrVisit, perActive, perExpected, sdrPast, show t < T+1 by omega,
    pure, Id.run, bind, Bind.bind, List.range_succ,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

theorem perPass_first (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    sdrPass 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive t (perExpected w L (perStageEdge ins T) T t) =
      (perExpected w L (perStageEdge ins T) T (t+1), true) := by
  cases t with
  | zero => exact perPass_first_zero w L ins T
  | succ u => exact perPass_first_succ w L ins T u ht

end Casper.Blocks
