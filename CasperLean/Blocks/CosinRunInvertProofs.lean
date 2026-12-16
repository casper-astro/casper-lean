/- Actual optional-stream runner of the cosin invert child. -/
import CasperLean.Blocks.CosinRunDirectValues
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunInvertControl : Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay p.negLatency true) [cosinRunInput ins T 0]
def cosinRunInvertData : Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay p.negLatency true) [cosinRunInput ins T 1]
def cosinRunInvertNeg : Array (Array (Option TV)) :=
  runBlockStreams ins T (.negate p.nBits p.binPt .saturate p.negLatency) [cosinRunInput ins T 1]
def cosinRunInvertMux : Array (Array (Option TV)) :=
  runBlockStreams ins T (.mux 2 p.muxLatency)
    [cosinRunAt (cosinRunInvertControl p ins T) T 0,
     cosinRunAt (cosinRunInvertData p ins T) T 0,cosinRunAt (cosinRunInvertNeg p ins T) T 0]
def cosinRunInvertMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay (p.muxLatency+p.negLatency) true) [cosinRunInput ins T 2]
def cosinRunInvertStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunInvertMux p ins T) T 0,cosinRunAt (cosinRunInvertMisc p ins T) T 0]

private def csiTable : Array (Array (Array (Option TV))) :=
  #[#[cosinRunInput ins T 0],#[cosinRunInput ins T 1],#[cosinRunInput ins T 2],
    cosinRunInvertControl p ins T,cosinRunInvertData p ins T,cosinRunInvertNeg p ins T,
    cosinRunInvertMux p ins T,cosinRunInvertMisc p ins T,
    #[cosinRunAt (cosinRunInvertMux p ins T) T 0],#[cosinRunAt (cosinRunInvertMisc p ins T) T 0]]

private theorem csi_drivers : runDrivers (invertNl p) =
    #[#[],#[],#[],#[some (0,1)],#[some (1,1)],#[some (1,1)],
      #[some (3,1),some (4,1),some (5,1)],#[some (2,1)],#[some (6,1)],#[some (7,1)]] := by
  simp [runDrivers,invertNl,Netlist.driver,Prim.arity,List.findIdx?_cons,List.range_succ]

private theorem csi_topological : RunTopological (invertNl p) := by
  intro i hi j hj src port hd
  have hi10 : i<10 := hi
  have hj3 : j<3 := by
    interval_cases i <;> simp [runPrim,invertNl,Prim.arity] at hj <;> omega
  interval_cases i <;> interval_cases j <;> simp [csi_drivers] at hd <;> omega

private theorem csi_equations : RunEquations (invertNl p) ins T (csiTable p ins T) := by
  intro i hi
  have hi10 : i<10 := hi
  interval_cases i
  · refine ⟨[], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,Prim.arity]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc,cosinRunInput,runBlockStreams]
  · refine ⟨[], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,Prim.arity]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc,cosinRunInput,runBlockStreams]
  · refine ⟨[], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,Prim.arity]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc,cosinRunInput,runBlockStreams]
  · refine ⟨[cosinRunInput ins T 0], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc]
  · refine ⟨[cosinRunInput ins T 1], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc]
  · refine ⟨[cosinRunInput ins T 1], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc]
  · refine ⟨[cosinRunAt (cosinRunInvertControl p ins T) T 0,cosinRunAt (cosinRunInvertData p ins T) T 0,cosinRunAt (cosinRunInvertNeg p ins T) T 0], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc]
  · refine ⟨[cosinRunInput ins T 2], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc]
  · refine ⟨[cosinRunAt (cosinRunInvertMux p ins T) T 0], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc,cosinRunInput,runBlockStreams]
  · refine ⟨[cosinRunAt (cosinRunInvertMisc p ins T) T 0], ?_, ?_⟩
    · simp only [runInputs,csi_drivers]
      simp [runPrim,invertNl,csiTable,Prim.arity,cosinRunAt,List.range_succ]
    · simp [runPrim,invertNl,csiTable,cosinRunInvertControl,cosinRunInvertData,
        cosinRunInvertNeg,cosinRunInvertMux,cosinRunInvertMisc,cosinRunInput,runBlockStreams]

private theorem csi_schedule : runSchedule (invertNl p) ins T=(csiTable p ins T).map some := by
  let table := csiTable p ins T
  let states : ℕ → RunState := fun k => if k=0 then Array.replicate 10 none else table.map some
  have h := runSchedule_of_scans (invertNl p) ins T 1 states (by simp [invertNl])
    (by simp [states,invertNl])
    (by
      intro k hk
      have h0 : k=0 := by omega
      subst k
      simpa [states,table,csiTable,invertNl] using
        runScan_of_topological (invertNl p) ins T table rfl (csi_topological p)
          (csi_equations p ins T) (by simp [invertNl]))
    (by simp [states,table,csiTable,invertNl])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa [table,csiTable,invertNl] using hi)]
      simp)
  simpa [states,table] using h

private theorem csi_collect (st : RunState) : runCollect (invertNl p) T st =
    #[(st[8]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
      (st[9]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,invertNl,List.findIdx?_cons,List.range_succ]

/-- The source invert drawing's complete optional streams, including both mux data inputs. -/
theorem cosinRunInvert_run : (invertNl p).run ins T=cosinRunInvertStreams p ins T := by
  rw [run_eq_schedule,csi_schedule,csi_collect]
  simp [csiTable,cosinRunInvertStreams]

end Casper.Blocks
