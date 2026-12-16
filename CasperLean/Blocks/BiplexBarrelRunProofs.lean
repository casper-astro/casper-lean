/- Complete original barrel execution, with source physical port order. -/
import CasperLean.Blocks.BiplexBarrelRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem biplexBarrel_schedule (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    runSchedule (biplexBarrelRaw async) ins T=bcbScanThree async ins T := by
  let states : ℕ → RunState := fun k => if k=0 then bcbScanInitial async
    else if k=1 then bcbScanOne async ins T
    else if k=2 then bcbScanTwo async ins T else bcbScanThree async ins T
  have h := runSchedule_of_scans (biplexBarrelRaw async) ins T 3 states
    (by rw [bcbRaw_length]; cases async <;> simp)
    (by simp [states,bcbScanInitial,bcbRaw_length])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using bcbScan_first async ins T
      · simpa [states] using bcbScan_second async ins T
      · simpa [states] using bcbScan_third async ins T)
    (by cases async <;> simp [states,bcbScanThree,bcbRaw_length])
    (by
      intro i hi
      rw [bcbRaw_length] at hi
      cases async <;> simp only [Bool.false_eq_true,↓reduceIte] at hi
      all_goals interval_cases i <;> simp [states,bcbScanThree])
  simpa [states] using h

set_option maxRecDepth 10000 in
private theorem bcb_collect (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    runCollect (biplexBarrelRaw async) T (bcbScanThree async ins T)=bcbOutputs async ins T := by
  cases async <;> simp [runCollect,biplexBarrelRaw,bcbScanThree,bcbOutputs,bcbAt,
    List.range_succ,List.findIdx?_cons]

/-- Exact optional streams through the original three-scan scheduler. -/
theorem biplexBarrelRaw_run (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    (biplexBarrelRaw async).run ins T=bcbOutputs async ins T := by
  rw [run_eq_schedule,biplexBarrel_schedule,bcb_collect]

/-- Actual generated child semantics, with no assumptions on sample presence or type. -/
theorem biplexBarrel_sem (async : Bool) (fuel : ℕ) (ins : Array BcbStream) (T : ℕ) :
    Netlist.sem fuel (biplexBarrel async) ins T=bcbOutputs async ins T := by
  rw [biplexBarrel_generate]
  exact biplexBarrelRaw_run async ins T

theorem biplexBarrel_sem_size (async : Bool) (fuel : ℕ) (ins : Array BcbStream) (T : ℕ) :
    (Netlist.sem fuel (biplexBarrel async) ins T).size=(if async then 4 else 3) := by
  rw [biplexBarrel_sem]
  cases async <;> simp [bcbOutputs]

def biplexBarrelOutInputs (async : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array BcbStream :=
  (List.range (if async then 5 else 4)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

/-- Sampling the original physical API is sampling its actual generated semantics. -/
theorem biplexBarrel_out_eq_sem (async : Bool) (inp : ℕ → ℕ → Option TV)
    (fuel port t : ℕ) :
    (biplexBarrelRaw async).out inp fuel port t=
      ((Netlist.sem fuel (biplexBarrel async) (biplexBarrelOutInputs async inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  rw [biplexBarrel_generate]
  have hnin : ((biplexBarrelRaw async).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0=(if async then 5 else 4) := by
    cases async <;> rfl
  exact congrArg (fun n : ℕ =>
    (((biplexBarrelRaw async).run
      ((List.range n).toArray.map fun k =>
        (List.range (t+1)).toArray.map fun s => inp (k+1) s) t)[port-1]?.bind
      (·[t]?)).getD none) hnin

theorem biplexBarrelOutInputs_sample (async : Bool) (inp : ℕ → ℕ → Option TV)
    (T k t : ℕ) (hk : k<(if async then 5 else 4)) (ht : t≤T) :
    ((biplexBarrelOutInputs async inp T)[k]?.bind (·[t]?)).getD none=inp (k+1) t := by
  simp [biplexBarrelOutInputs,hk,show t<T+1 by omega]

end Casper.Blocks
