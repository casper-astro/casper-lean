import CasperLean.Blocks.DelayBramValueProofs

namespace Casper.Blocks
open Casper.HW

inductive DelaySlrV | din | dly | dout deriving DecidableEq, Repr

/-- Resolved synchronous delay_slr child used by delay_complex. Its library mask
has async=off, overriding the init function's fallback default. Zero deletes all
ports; it is not a wire. -/
def delaySlrSync (D : ℕ) : Netlist DelaySlrV :=
  if D = 0 then Netlist.mk [] [] (fun _ => "") else
  Netlist.mk [(.din,.inport 1),(.dly,.delay D true),(.dout,.outport 1)]
    [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩]
    (fun | .din => "din" | .dly => "dly" | .dout => "dout")

def delaySlrPrefix (D : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let src := (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
  (List.range (T+1)).toArray.map fun t => do
    let now ← src[t]?.getD none
    if D ≤ t then src[t-D]?.getD none else some {now with bits := 0}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem delaySlrSync_run (D : ℕ) (hD : D ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrSync D).run ins T = #[delaySlrPrefix D ins T] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp [hf,Netlist.run,delaySlrSync,hD,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,delaySlrPrefix]

@[simp] theorem delaySlrSync_zero (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrSync 0).run ins T = #[] := by
  simp [delaySlrSync,Netlist.run]

/-- Present fixed-type input gives exact zero startup and D-cycle history. -/
theorem delaySlrSync_value (D : ℕ) (hD : D ≠ 0)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) :
    (((delaySlrSync D).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed D 0 x t⟩ := by
  rw [delaySlrSync_run D hD]
  simp only [Array.getElem?_singleton,Option.bind_some]
  simp [delaySlrPrefix,show t < T+1 by omega,show t-D < T+1 by omega,hx t ht]
  split <;> rename_i h
  · rw [hx (t-D) (by omega), delayed_of_le 0 x h]
  · rw [delayed_of_lt 0 x (by omega)]

end Casper.Blocks
