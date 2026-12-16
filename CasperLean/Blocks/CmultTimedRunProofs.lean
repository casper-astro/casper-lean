/- Actual optimized runner for synchronous behavioral cmult with all source latencies. -/
import CasperLean.Blocks.CmultTimedProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Zero-based physical output selection with the runner's missing-port fallback. -/
def cmultTimedStreamAt (outs : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  outs[k]?.getD (Array.replicate (T+1) none)

def cmultTimedInputStream (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def cmultTimedRepOutputs (I : ℕ) (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cmultTimedRep I) [cmultTimedInputStream ins T k]

def cmultTimedRepStream (I : ℕ) (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  cmultTimedStreamAt (cmultTimedRepOutputs I ins T k) T 0

def cmultTimedExpandedStreams (w : ℕ) (bp : ℤ) (I : ℕ)
    (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cmultTimedExp w bp) [cmultTimedRepStream I ins T k]

/-- Product indices are rere, imim, imre, reim, in the exact emitted wire order. -/
def cmultTimedProductOutputs (c : CmultSyncCfg) (I M : ℕ)
    (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Array (Option TV)) :=
  let aq := if q = 0 then 0 else if q = 1 then 1 else if q = 2 then 3 else 2
  let bq := if q = 0 then 0 else if q = 1 then 1 else if q = 2 then 2 else 3
  runBlockStreams ins T (.mult M true false)
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T aq,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T bq]

def cmultTimedProductStream (c : CmultSyncCfg) (I M : ℕ)
    (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  cmultTimedStreamAt (cmultTimedProductOutputs c I M ins T q) T 0

def cmultTimedAddOutputs (c : CmultSyncCfg) (I M A : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (imag : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.addFull (if imag then c.conj else !c.conj) A)
    [cmultTimedProductStream c I M ins T (if imag then 2 else 0),
     cmultTimedProductStream c I M ins T (if imag then 3 else 1)]

def cmultTimedAddStream (c : CmultSyncCfg) (I M A : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (imag : Bool) : Array (Option TV) :=
  cmultTimedStreamAt (cmultTimedAddOutputs c I M A ins T imag) T 0

def cmultTimedConvertOutputs (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (imag : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.xconvert .signed c.wo c.bpo c.q c.o C)
    [cmultTimedAddStream c I M A ins T imag]

def cmultTimedConvertStream (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (imag : Bool) : Array (Option TV) :=
  cmultTimedStreamAt (cmultTimedConvertOutputs c I M A C ins T imag) T 0

def cmultTimedPackedOutputs (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T cmultTimedPack
    [cmultTimedConvertStream c I M A C ins T false,cmultTimedConvertStream c I M A C ins T true]

/-- Exact optional output through the actual replication, expansion and packing
libraries and the emitted registered arithmetic primitives. -/
def cmultTimedRunStream (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cmultTimedStreamAt (cmultTimedPackedOutputs c I M A C ins T) T 0

private def cmtrTable (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  #[#[cmultTimedInputStream ins T 0],#[cmultTimedInputStream ins T 1],
    cmultTimedRepOutputs I ins T 0,cmultTimedRepOutputs I ins T 1,
    cmultTimedExpandedStreams c.wa c.bpa I ins T 0,cmultTimedExpandedStreams c.wb c.bpb I ins T 1,
    cmultTimedProductOutputs c I M ins T 0,cmultTimedProductOutputs c I M ins T 1,
    cmultTimedProductOutputs c I M ins T 2,cmultTimedProductOutputs c I M ins T 3,
    cmultTimedAddOutputs c I M A ins T false,cmultTimedAddOutputs c I M A ins T true,
    cmultTimedConvertOutputs c I M A C ins T false,cmultTimedConvertOutputs c I M A C ins T true,
    cmultTimedPackedOutputs c I M A C ins T,#[cmultTimedRunStream c I M A C ins T]]

private theorem cmtr_len (c : CmultSyncCfg) (I M A C : ℕ) :
    (cmultTimedRaw c I M A C).blocks.length = 16 := rfl

private theorem cmtr_prim (c : CmultSyncCfg) (I M A C i : ℕ) :
    runPrim (cmultTimedRaw c I M A C) i =
      #[.inport 1,.inport 2,cmultTimedRep I,cmultTimedRep I,
        cmultTimedExp c.wa c.bpa,cmultTimedExp c.wb c.bpb,
        .mult M true false,.mult M true false,.mult M true false,.mult M true false,
        .addFull (!c.conj) A,.addFull c.conj A,
        .xconvert .signed c.wo c.bpo c.q c.o C,.xconvert .signed c.wo c.bpo c.q c.o C,
        cmultTimedPack,.outport 1][i]?.getD (.inport 0) := by
  simp [runPrim,cmultTimedRaw]

set_option maxRecDepth 4096 in
private theorem cmtr_drivers (c : CmultSyncCfg) (I M A C : ℕ) :
    runDrivers (cmultTimedRaw c I M A C) =
      #[#[],#[],#[some (0,1)],#[some (1,1)],#[some (2,1)],#[some (3,1)],
        #[some (4,1),some (5,1)],#[some (4,2),some (5,2)],
        #[some (4,4),some (5,3)],#[some (4,3),some (5,4)],
        #[some (6,1),some (7,1)],#[some (8,1),some (9,1)],
        #[some (10,1)],#[some (11,1)],#[some (12,1),some (13,1)],#[some (14,1)]] := by
  simp [runDrivers,cmultTimedRaw,Netlist.driver,Prim.arity,cmultTimedRep,cmultTimedExp,
    cmultTimedPack,List.findIdx?_cons,List.find?_cons,List.range_succ]

private theorem cmtr_topological (c : CmultSyncCfg) (I M A C : ℕ) :
    RunTopological (cmultTimedRaw c I M A C) := by
  intro i hi j hj src port hd
  have hi16 : i < 16 := by simpa [cmtr_len] using hi
  have hj2 : j < 2 := by
    rw [cmtr_prim] at hj
    interval_cases i <;> simp [cmultTimedRep,cmultTimedExp,cmultTimedPack,Prim.arity] at hj <;> omega
  interval_cases i <;> interval_cases j <;> simp [cmtr_drivers] at hd <;> omega

private theorem cmtrBlock_in (ins : Array (Array (Option TV))) (T k : ℕ) :
    runBlockStreams ins T (.inport (k+1)) [] = #[cmultTimedInputStream ins T k] := by
  simp [runBlockStreams,cmultTimedInputStream]

private theorem cmtrBlock_out (ins : Array (Array (Option TV))) (T : ℕ) (xs : Array (Option TV)) :
    runBlockStreams ins T (.outport 1) [xs] = #[xs] := rfl

private def cmtrSources (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T i : ℕ) : List (Array (Option TV)) :=
  #[[],[],[cmultTimedInputStream ins T 0],[cmultTimedInputStream ins T 1],
    [cmultTimedRepStream I ins T 0],[cmultTimedRepStream I ins T 1],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T 0,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T 0],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T 1,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T 1],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T 3,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T 2],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T 2,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T 3],
    [cmultTimedProductStream c I M ins T 0,cmultTimedProductStream c I M ins T 1],
    [cmultTimedProductStream c I M ins T 2,cmultTimedProductStream c I M ins T 3],
    [cmultTimedAddStream c I M A ins T false],[cmultTimedAddStream c I M A ins T true],
    [cmultTimedConvertStream c I M A C ins T false,cmultTimedConvertStream c I M A C ins T true],
    [cmultTimedRunStream c I M A C ins T]][i]!

private theorem cmtr_equations (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cmultTimedRaw c I M A C) ins T (cmtrTable c I M A C ins T) := by
  intro i hi
  have hi16 : i < 16 := by simpa [cmtrTable] using hi
  refine ⟨cmtrSources c I M A C ins T i,?_,?_⟩
  all_goals interval_cases i
  all_goals simp [cmtrSources,runInputs,cmtr_prim,cmtr_drivers,cmultTimedRep,cmultTimedExp,cmultTimedPack,
    Prim.arity,cmtrTable,List.range_succ,cmultTimedStreamAt,cmultTimedRepStream,
    cmultTimedProductStream,cmultTimedAddStream,cmultTimedConvertStream,cmultTimedRunStream]
  all_goals rfl

private theorem cmtr_schedule (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cmultTimedRaw c I M A C) ins T = (cmtrTable c I M A C ins T).map some := by
  let table := cmtrTable c I M A C ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (cmultTimedRaw c I M A C).blocks.length none else table.map some
  have hs := runSchedule_of_scans (cmultTimedRaw c I M A C) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (cmultTimedRaw c I M A C) ins T table
        (by rfl) (cmtr_topological c I M A C) (cmtr_equations c I M A C ins T) (by simp [cmtr_len]))
    (by simp [states,table,cmtrTable,cmtr_len])
    (by
      intro i hi
      have hi16 : i < 16 := by simpa [cmtr_len] using hi
      interval_cases i <;> simp [states,table,cmtrTable])
  simpa [states,table] using hs

private theorem cmtr_collect (c : CmultSyncCfg) (I M A C T : ℕ) (st : RunState) :
    runCollect (cmultTimedRaw c I M A C) T st =
      #[((st[15]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,cmultTimedRaw,cmultTimedRep,cmultTimedExp,cmultTimedPack,List.findIdx?_cons]

/-- The actual emitted sixteen-node graph is computed by one topological scan,
with no restrictions on optional input samples, changing formats, or latencies. -/
theorem cmultTimedRaw_run (c : CmultSyncCfg) (I M A C : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (cmultTimedRaw c I M A C).run ins T = #[cmultTimedRunStream c I M A C ins T] := by
  rw [run_eq_schedule,cmtr_schedule,cmtr_collect]
  simp [cmtrTable]

/-- Full optional-stream semantics of the actual successful timed initializer. -/
theorem cmultTimed_sem (c : CmultSyncCfg) (I M A C : ℕ)
    (ha : 0 < c.wa) (hb : 0 < c.wb) (hba : c.bpa ≤ c.wa)
    (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (cmult (cmultTimedP c I M A C)) ins T =
      #[cmultTimedRunStream c I M A C ins T] := by
  rw [cmultTimed_eq c I M A C ha hb hba hbb hbo]
  exact cmultTimedRaw_run c I M A C ins T

def cmultTimedOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (inp 1),(List.range (T+1)).toArray.map (inp 2)]

/-- Output-port semantics of the actual runner with the two physical input prefixes. -/
theorem cmultTimed_out (c : CmultSyncCfg) (I M A C : ℕ)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    (cmultTimedRaw c I M A C).out inp fuel 1 t =
      ((cmultTimedRunStream c I M A C (cmultTimedOutInputs inp t) t)[t]?).getD none := by
  have h : (cmultTimedRaw c I M A C).out inp fuel 1 t =
      (((cmultTimedRaw c I M A C).run (cmultTimedOutInputs inp t) t)[0]?.bind (·[t]?)).getD none := by
    simp [Netlist.out,cmultTimedRaw,cmultTimedRep,cmultTimedExp,cmultTimedPack,
      cmultTimedOutInputs,show Array.range 2 = #[0,1] from rfl]
  rw [h,cmultTimedRaw_run]
  simp

end Casper.Blocks
