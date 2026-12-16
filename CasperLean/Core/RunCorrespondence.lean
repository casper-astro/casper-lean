import CasperLean.Core.EvalLemmas

namespace Casper.HW.Netlist

/-- A three-block acyclic delay, in topological block order. -/
def delayCircuit (L : ℕ) : Netlist ℕ where
  blocks := [(0, .inport 1), (1, .delay L true), (2, .outport 1)]
  wires := [⟨0, 1, 1, 1⟩, ⟨1, 1, 2, 1⟩]
  name := fun _ => ""

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem delayCircuit_run_shape (L T : ℕ) (ins : Array (Array (Option TV))) :
    (delayCircuit L).run ins T =
      #[let xs := (List.range (T + 1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
        (List.range (T + 1)).toArray.map fun t => do
        let now ← xs[t]?.getD none
        if L ≤ t then xs[t - L]?.getD none
        else pure { now with bits := 0 }] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false, false, false][i] = false := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  simp [hf, run, delayCircuit, driver, Prim.arity, Prim.outPorts, List.range_succ, List.findIdx?_cons, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

/-- Exact optimized-run output for every horizon and arbitrary (possibly partial or
varying-type) input arrays. This unfolds the existing scheduler, without a new simulator. -/
theorem delayCircuit_run (L T : ℕ) (ins : Array (Array (Option TV))) :
    (delayCircuit L).run ins T =
      #[(List.range (T + 1)).toArray.map fun t => do
        let now ← (ins[0]?.bind (·[t]?)).getD none
        if L ≤ t then (ins[0]?.bind (·[t - L]?)).getD none
        else pure { now with bits := 0 }] := by
  rw [delayCircuit_run_shape]
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T + 1 := by simpa using ht
  have hp : t - L < T + 1 := by omega
  simp [ht', hp]

/-- The reference evaluator on the same circuit, with sufficient path fuel. -/
theorem delayCircuit_eval (L f t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (delayCircuit L).eval inp (f + 3) t 2 1 =
      ((inp 1 t).bind fun now =>
        if L ≤ t then inp 1 (t - L) else some { now with bits := 0 }) := by
  have po : (delayCircuit L).prim 2 = some (.outport 1) := by simp [delayCircuit, prim]
  have pd : (delayCircuit L).prim 1 = some (.delay L true) := by simp [delayCircuit, prim]
  have pi : (delayCircuit L).prim 0 = some (.inport 1) := by simp [delayCircuit, prim]
  have wo : (delayCircuit L).driver 2 1 = some (1, 1) := by simp [delayCircuit, driver]
  have wd : (delayCircuit L).driver 1 1 = some (0, 1) := by simp [delayCircuit, driver]
  rw [eval_outport _ _ po wo, eval_delay _ _ pd wd]
  simp only [eval_inport _ _ pi]

/-- Actual optimized runner/reference evaluator correspondence, universally over
latency, horizon, observed cycle, and input arrays, including missing values. -/
theorem delayCircuit_run_eq_eval (L T t f : ℕ) (ins : Array (Array (Option TV)))
    (ht : t ≤ T) :
    (((delayCircuit L).run ins T)[0]?.bind (·[t]?)).getD none =
      (delayCircuit L).eval
        (fun port s => (ins[port - 1]?.bind (·[s]?)).getD none) (f + 3) t 2 1 := by
  rw [delayCircuit_run, delayCircuit_eval]
  simp [show t < T + 1 by omega]

/-- The public `out` interface agrees with `eval` for the acyclic delay family.
The `out` fuel argument is intentionally arbitrary: that interface does not use it. -/
theorem delayCircuit_out_eq_eval (L f fuel t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (delayCircuit L).out inp fuel 1 t = (delayCircuit L).eval inp (f + 3) t 2 1 := by
  unfold out
  dsimp only
  rw [delayCircuit_run, delayCircuit_eval]
  simp [delayCircuit, show t - L < t + 1 by omega]

/-- For a total stream of one type, the public optimized output has the usual
zero-filled delay semantics, at every cycle and every latency. -/
theorem delayCircuit_out_delayed (L fuel t : ℕ) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hx : ∀ s, inp 1 s = some ⟨ty, x s⟩) :
    (delayCircuit L).out inp fuel 1 t = some ⟨ty, delayed L 0 x t⟩ := by
  rw [delayCircuit_out_eq_eval L 0, delayCircuit_eval]
  simp only [hx, Option.bind_some]
  unfold delayed
  split_ifs <;> rfl

end Casper.HW.Netlist
