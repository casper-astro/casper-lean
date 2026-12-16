/- The actual pulse_ext runner's fixed graph and forward-scan boundary.
The two historical sync_delay runner modules are imported (not for their
theorems) so that the generic scheduler equation helpers they already
serialize are reused. pulse_ext then emits only its own declarations, and their
owning module cannot depend on another family's import order. -/
import CasperLean.Blocks.PulseExt
import CasperLean.Blocks.SyncDelayRunTrace
import CasperLean.Blocks.SyncDelayRunPass
import CasperLean.Blocks.SyncDelayRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def perPrims (w L : ℕ) : Array Prim :=
  #[.inport 1, pulseExtEdge, pulseExtConstant w L, pulseExtCounter w,
    .relational "a!=b" 0, .outport 1]

theorem per_length (w L : ℕ) : (pulseExtDrawing w L).blocks.length = 6 := rfl

theorem per_prim (w L i : ℕ) :
    runPrim (pulseExtDrawing w L) i = (perPrims w L)[i]?.getD (.inport 0) := by
  simp [runPrim, pulseExtDrawing, perPrims]

theorem per_drivers (w L : ℕ) :
    runDrivers (pulseExtDrawing w L) =
      #[#[], #[some (0,1)], #[], #[some (1,1), some (4,1)],
        #[some (3,1), some (2,1)], #[some (4,1)]] := by
  simp [runDrivers, pulseExtDrawing, Netlist.driver, pulseExtEdge,
    pulseExtConstant, pulseExtCounter, Prim.arity, List.findIdx?_cons,
    List.find?_cons, List.range_succ]

/-- The actual child interpreter is run on the input stream computed by the
parent's first scheduling pass. Missing samples retain the repository convention. -/
def perEdgeOutputs (ins : Array SDRStream) (T : ℕ) : SDROutputs :=
  runBlockStreams ins T pulseExtEdge [sdrInput ins T]

def perStageEdge (ins : Array SDRStream) (T t : ℕ) : Option TV :=
  ((perEdgeOutputs ins T)[0]?.getD (Array.replicate (T+1) none))[t]?.getD none

def perStart (w L : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  #[some #[sdrInput ins T], some (perEdgeOutputs ins T),
    some (runBlockStreams ins T (pulseExtConstant w L) []), none, none, none]

/-- The first scan executes input, edge detector and constant. The counter and
its comparator form the residual feedback component. -/
theorem per_scan0 (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (pulseExtDrawing w L) ins T (Array.replicate 6 none) =
      (perStart w L ins T, true) := by
  have hin : runBlockStreams ins T (.inport 1) [] = #[sdrInput ins T] := rfl
  rw [runScan_eq_foldl, per_length]
  simp [runStep, runInputs, per_prim, per_drivers, perPrims, Prim.arity,
    pulseExtEdge, pulseExtConstant, pulseExtCounter, perStart, perEdgeOutputs, hin,
    List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    show (Array.replicate 6 none : RunState) = #[none,none,none,none,none,none] from rfl]

theorem per_scan1 (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (pulseExtDrawing w L) ins T (perStart w L ins T) =
      (perStart w L ins T, false) := by
  rw [runScan_eq_foldl, per_length]
  simp [runStep, runInputs, per_prim, per_drivers, perPrims, Prim.arity,
    pulseExtEdge, pulseExtConstant, pulseExtCounter, perStart,
    List.range_succ, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

def perActive : Array Bool := #[false,false,false,true,true,true]

private theorem per_forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x ∈ xs, f x s = .yield s) :
    forIn xs s f = (pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

/-- The feedback replay retains exactly counter, comparator, and output. -/
theorem perPrune_start (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPrune 6 (runDrivers (pulseExtDrawing w L)) (perStart w L ins T) =
      perActive := by
  let st := perStart w L ins T
  let drv := runDrivers (pulseExtDrawing w L)
  have hzero : (List.range 6).toArray.map (fun i => (st[i]!).isNone) = perActive := by
    apply Array.ext
    · simp [perActive]
    · intro i hi hj
      have hi6 : i < 6 := by simpa using hi
      interval_cases i <;>
        simp [st, perStart, perActive, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  let scan := fun R : Array Bool =>
    forIn (List.range 6) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((drv[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true)) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hscan : scan perActive = (pure (perActive,false) : Id (Array Bool × Bool)) := by
    apply per_forIn_fixed
    intro i hi
    have hi6 : i < 6 := List.mem_range.mp hi
    interval_cases i <;> simp [drv, st, perActive, perStart, per_drivers, pure]
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool)))
    else pure (.yield acc.1)
  have htrim : forIn (List.range 7) perActive step = (pure perActive : Id (Array Bool)) := by
    rw [List.range_succ_eq_map, List.forIn_cons]
    simp [step, hscan]
  change (forIn (List.range 7)
    ((List.range 6).toArray.map (fun i => (st[i]!).isNone)) step : Id (Array Bool)) = _
  rw [hzero, htrim]
  rfl

theorem perResidual_start (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runResidual (pulseExtDrawing w L) ins T (perStart w L ins T) =
      .yield (sdrCommit 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
        (perStart w L ins T) perActive
        (sdrReplay 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
          (perStart w L ins T) perActive)) := by
  rw [sdrResidualFactor_eq]
  unfold sdrResidualFactor
  simp only [show (pulseExtDrawing w L).blocks.toArray.size = 6 by simp [per_length],
    perPrune_start]
  simp [perActive]

end Casper.Blocks
