/- Actual three-pass runner of the source's fixed convert circuit. -/
import CasperLean.Blocks.ConvertRunStreams
import CasperLean.Blocks.ConvertRunStructure
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

private theorem cvrInput_eq (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.inport 1) [] = #[cvRunInput ins T] := by
  simp only [cvRunInput]
  simp [cvRunPort,runBlockStreams]

private theorem cvrReint_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.reinterpret .unsigned 0) [cvRunInput ins T] = #[cvRunReint p ins T] := by
  simp only [cvRunReint]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrConcat_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.concat 2) [cvRunReint p ins T,cvRunTweak p ins T] = #[cvRunConcat p ins T] := by
  simp only [cvRunConcat]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrOne_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.constant {w:=1} 1 "1") [] = #[cvRunOne p ins T] := by
  simp only [cvRunOne]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrAdder_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency) [cvRunForce1 p ins T,cvRunForce2 p ins T] = #[cvRunAdder p ins T] := by
  simp only [cvRunAdder]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrAlmostHalf_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.constant {w:=(p.binPtIn+1).toNat} (almostHalf (cvQuant p) (cvChop p)) (almostHalf (cvQuant p) (cvChop p)).repr) [] = #[cvRunAlmostHalf p ins T] := by
  simp only [cvRunAlmostHalf]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrBit_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false (cvMsb (cvQuant p))) [cvRunInput ins T] = #[cvRunBit p ins T] := by
  simp only [cvRunBit]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrForce1_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.reinterpret .signed (p.binPtIn+1)) [cvRunConcat p ins T] = #[cvRunForce1 p ins T] := by
  simp only [cvRunForce1]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrForce2_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.reinterpretBp (p.binPtIn+1)) [cvRunAlmostHalf p ins T] = #[cvRunForce2 p ins T] := by
  simp only [cvRunForce2]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private theorem cvrTweak_eq (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.logical (cvFn (cvQuant p)) 2 0) [cvRunBit p ins T,cvRunOne p ins T] = #[cvRunTweak p ins T] := by
  simp only [cvRunTweak]
  simp [cvRunPort,runBlockStreams,Prim.stateful]

private def cvrState (p : ConvertP) (ins : Array (Array (Option TV))) (T k : ℕ) : RunState :=
  #[some #[cvRunInput ins T],some #[cvRunReint p ins T],
    if 1 ≤ k then some #[cvRunConcat p ins T] else none,
    some #[cvRunOne p ins T],
    if 2 ≤ k then some #[cvRunAdder p ins T] else none,
    some #[cvRunAlmostHalf p ins T],some #[cvRunBit p ins T],
    if 1 ≤ k then some #[cvRunForce1 p ins T] else none,
    some #[cvRunForce2 p ins T],some #[cvRunTweak p ins T],
    if 2 ≤ k then some #[cvRunAdder p ins T] else none]

private theorem cvr_scan0 (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (convertDrawing p) ins T (Array.replicate 11 none) = (cvrState p ins T 0,true) := by
  rw [runScan_eq_foldl,cvr_length]
  simp [runStep,runInputs,cvr_prim,cvr_drivers,Prim.arity,cvrState,
    cvrPrims,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cvrInput_eq ins T,
    cvrReint_eq p ins T,
    cvrOne_eq p ins T,
    cvrAlmostHalf_eq p ins T,
    cvrBit_eq p ins T,
    cvrForce2_eq p ins T,
    cvrTweak_eq p ins T,
    show (Array.replicate 11 none : RunState) =
      #[none,none,none,none,none,none,none,none,none,none,none] from rfl]

private theorem cvr_scan1 (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (convertDrawing p) ins T (cvrState p ins T 0) = (cvrState p ins T 1,true) := by
  rw [runScan_eq_foldl,cvr_length]
  simp [runStep,runInputs,cvr_prim,cvr_drivers,Prim.arity,cvrState,
    cvrPrims,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cvrConcat_eq p ins T,
    cvrForce1_eq p ins T]

private theorem cvr_scan2 (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (convertDrawing p) ins T (cvrState p ins T 1) = (cvrState p ins T 2,true) := by
  rw [runScan_eq_foldl,cvr_length]
  have hout : ∀ xs : List (Array (Option TV)),
      runBlockStreams ins T (.outport 1) xs = #[xs.headD (Array.replicate (T+1) none)] := by
    intro xs
    rfl
  simp [runStep,runInputs,cvr_prim,cvr_drivers,Prim.arity,cvrState,
    cvrPrims,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hout,
    cvrAdder_eq p ins T]

private theorem cvr_schedule (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (convertDrawing p) ins T = cvrState p ins T 2 := by
  let states := fun k => if k = 0 then Array.replicate 11 none else cvrState p ins T (k-1)
  have h := runSchedule_of_scans (convertDrawing p) ins T 3 states
    (by simp [cvr_length]) (by simp [states,cvr_length]) (by
      intro i hi
      interval_cases i
      · simpa [states] using cvr_scan0 p ins T
      · simpa [states] using cvr_scan1 p ins T
      · simpa [states] using cvr_scan2 p ins T)
    (by simp [states,cvrState,cvr_length]) (by
      intro i hi
      rw [cvr_length] at hi
      interval_cases i <;> simp [states,cvrState])
  simpa [states] using h

/-- Actual source-order execution needs three forward scans. Missing inputs,
changing types, failed slices and clipped source constants remain unchanged. -/
theorem convertDrawing_run (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (convertDrawing p).run ins T = #[cvRunAdder p ins T] := by
  rw [run_eq_schedule,cvr_schedule,cvr_collect]
  simp [cvrState]

/-- Full actual library semantics on the source's successful nonnegative-chop
branch, with arbitrary primitive overflow mode and latency. -/
theorem convert_sem (p : ConvertP) (h : p.binPtOut ≤ p.binPtIn) (fuel : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (convertNl p) ins T = #[cvRunAdder p ins T] := by
  rw [convert_eq p h]
  exact convertDrawing_run p ins T

/-- The source physical output sample is exactly the executed registered adder
sample. No typing, input-presence or slice-validity assumption is needed. -/
theorem convert_sem_sample (p : ConvertP) (h : p.binPtOut ≤ p.binPtIn) (fuel : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    ((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none =
      (cvRunAdder p ins T)[t]?.getD none := by
  rw [convert_sem p h]
  simp

end Casper.Convert
