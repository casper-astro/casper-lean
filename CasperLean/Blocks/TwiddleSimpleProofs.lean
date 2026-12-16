/- Actual pass-through twiddle, retaining source cleanup and optional streams. -/
import CasperLean.Blocks.Twiddle
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The exact nonempty pass-through source drawing. -/
def twiddlePassDrawing (async : Bool) : Netlist TW where
  blocks := [(.ai,.inport 1),(.bi,.inport 2),(.syncIn,.inport 3),
    (.ao,.outport 1),(.bwo,.outport 2),(.syncOut,.outport 3)] ++
    (if async then [(.dvi,.inport 4),(.dvo,.outport 4)] else [])
  wires := [⟨.ai,1,.ao,1⟩,⟨.syncIn,1,.syncOut,1⟩,⟨.bi,1,.bwo,1⟩] ++
    (if async then [⟨.dvi,1,.dvo,1⟩] else [])
  name := twName

theorem twiddlePassDrawing_clean (async : Bool) :
    (twiddlePassDrawing async).clean = twiddlePassDrawing async := by
  cases async <;> rfl

/-- Actual initializer and cleanup for every positive input-lane count. -/
theorem twiddlePassThrough_generate (p : TwiddleP) (hn : 0 < p.nInputs) :
    twiddlePassThrough p = .ok (twiddlePassDrawing p.async) := by
  have h : p.nInputs ≠ 0 := by omega
  simp only [twiddlePassThrough,h,↓reduceIte]
  change Except.ok (twiddlePassDrawing p.async).clean = _
  rw [twiddlePassDrawing_clean]

/-- The empty source mask produces no physical outputs. -/
theorem twiddlePassThrough_zero (p : TwiddleP) (hz : p.nInputs = 0) :
    twiddlePassThrough p = .ok ⟨[],[],twName⟩ := by
  simp only [twiddlePassThrough,hz,↓reduceIte]
  rfl

/-- Physical input prefix, preserving missing samples and per-cycle types. -/
def twiddleSimpleInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def twiddlePassStreams (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  if async then #[twiddleSimpleInput ins T 0,twiddleSimpleInput ins T 1,
    twiddleSimpleInput ins T 2,twiddleSimpleInput ins T 3]
  else #[twiddleSimpleInput ins T 0,twiddleSimpleInput ins T 1,twiddleSimpleInput ins T 2]

private def tpState (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  if async then #[some #[twiddleSimpleInput ins T 0],some #[twiddleSimpleInput ins T 1],
    some #[twiddleSimpleInput ins T 2],some #[twiddleSimpleInput ins T 0],
    some #[twiddleSimpleInput ins T 1],some #[twiddleSimpleInput ins T 2],
    some #[twiddleSimpleInput ins T 3],some #[twiddleSimpleInput ins T 3]]
  else #[some #[twiddleSimpleInput ins T 0],some #[twiddleSimpleInput ins T 1],
    some #[twiddleSimpleInput ins T 2],some #[twiddleSimpleInput ins T 0],
    some #[twiddleSimpleInput ins T 1],some #[twiddleSimpleInput ins T 2]]

private theorem tp_scan (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (twiddlePassDrawing async) ins T
      (Array.replicate (twiddlePassDrawing async).blocks.length none) =
        (tpState async ins T,true) := by
  rw [runScan_eq_foldl]
  cases async <;>
    simp [twiddlePassDrawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
      Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,twiddleSimpleInput,tpState,
      show (Array.replicate 6 none : RunState) = #[none,none,none,none,none,none] from rfl,
      show (Array.replicate 8 none : RunState) = #[none,none,none,none,none,none,none,none] from rfl]

private theorem tp_schedule (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (twiddlePassDrawing async) ins T = tpState async ins T := by
  let states := fun k => if k = 0 then Array.replicate (twiddlePassDrawing async).blocks.length none
    else tpState async ins T
  have h := runSchedule_of_scans (twiddlePassDrawing async) ins T 1 states (by omega)
    (by simp [states]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using tp_scan async ins T)
    (by cases async <;> simp [states,tpState,twiddlePassDrawing])
    (by
      intro i hi
      cases async <;> simp [twiddlePassDrawing] at hi
      · interval_cases i <;> simp [states,tpState]
      · interval_cases i <;> simp [states,tpState])
  simpa [states] using h

/-- Actual source scheduler and output collection for all optional input streams. -/
theorem twiddlePassDrawing_run (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddlePassDrawing async).run ins T = twiddlePassStreams async ins T := by
  rw [run_eq_schedule,tp_schedule]
  cases async <;> simp [runCollect,twiddlePassDrawing,tpState,twiddlePassStreams,
    List.findIdx?_cons,List.range_succ]

/-- Actual generated library semantics, with data, sync and optional valid passing through. -/
theorem twiddlePassThrough_sem (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (twiddlePassThrough p) ins T = twiddlePassStreams p.async ins T := by
  rw [twiddlePassThrough_generate p hn]
  exact twiddlePassDrawing_run p.async ins T

/-- Each generated output equals its physical input, including an absent sample. -/
theorem twiddlePassThrough_sem_sample (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV)))
    (hk : k < if p.async then 4 else 3) (ht : t ≤ T) :
    ((Netlist.sem fuel (twiddlePassThrough p) ins T)[k]?.bind (·[t]?)).getD none =
      (ins[k]?.bind (·[t]?)).getD none := by
  rw [twiddlePassThrough_sem p hn]
  cases ha : p.async <;> simp only [ha,Bool.false_eq_true,↓reduceIte] at hk
  · interval_cases k <;> simp [twiddlePassStreams,twiddleSimpleInput,show t < T+1 by omega]
  · interval_cases k <;> simp [twiddlePassStreams,twiddleSimpleInput,show t < T+1 by omega]

/-- Source-empty masks have no output streams. -/
theorem twiddlePassThrough_zero_sem (p : TwiddleP) (hz : p.nInputs = 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (twiddlePassThrough p) ins T = #[] := by
  rw [twiddlePassThrough_zero p hz]
  change (Netlist.mk [] [] twName).run ins T = _
  rw [run_eq_schedule]
  simp [runCollect]

/-- The dispatch and sub-library constructor used by butterfly select the proved actual runner. -/
theorem twiddlePassThrough_subSem (p : TwiddleP) (hn : 0 < p.nInputs) :
    subSem (twiddle "twiddle_pass_through" p) =
      .ok (fun ins T => twiddlePassStreams p.async ins T) := by
  change subSem (twiddlePassThrough p) = _
  rw [twiddlePassThrough_generate p hn]
  change Except.ok (fun ins T => (twiddlePassDrawing p.async).run ins T) = _
  simp only [twiddlePassDrawing_run]

end Casper.Blocks
