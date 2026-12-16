/- Actual optimized child runner for all source-selected cmult implementations. -/
import CasperLean.Blocks.BusMultComplexImplGraph
import CasperLean.Blocks.CmultTimedRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def bmciTable (c : CmultSyncCfg) (L : BusMultComplexLatency) (_impl : BusMultImpl)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  #[#[cmultTimedInputStream ins T 0],#[cmultTimedInputStream ins T 1],
    cmultTimedRepOutputs 0 ins T 0,cmultTimedRepOutputs 0 ins T 1,
    cmultTimedExpandedStreams c.wa c.bpa 0 ins T 0,cmultTimedExpandedStreams c.wb c.bpb 0 ins T 1,
    cmultTimedProductOutputs c 0 L.mult ins T 0,cmultTimedProductOutputs c 0 L.mult ins T 1,
    cmultTimedProductOutputs c 0 L.mult ins T 2,cmultTimedProductOutputs c 0 L.mult ins T 3,
    cmultTimedAddOutputs c 0 L.mult L.add ins T false,cmultTimedAddOutputs c 0 L.mult L.add ins T true,
    cmultTimedConvertOutputs c 0 L.mult L.add L.conv ins T false,cmultTimedConvertOutputs c 0 L.mult L.add L.conv ins T true,
    cmultTimedPackedOutputs c 0 L.mult L.add L.conv ins T,#[cmultTimedRunStream c 0 L.mult L.add L.conv ins T]]

private theorem bmci_len (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl) :
    (busMultComplexCmultRaw c L impl).blocks.length = 16 := rfl

private theorem bmci_prim (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl) (i : ℕ) :
    runPrim (busMultComplexCmultRaw c L impl) i =
      #[.inport 1,.inport 2,cmultTimedRep 0,cmultTimedRep 0,
        cmultTimedExp c.wa c.bpa,cmultTimedExp c.wb c.bpb,
        .mult L.mult impl.usesBehavioral impl.usesEmbedded,.mult L.mult impl.usesBehavioral impl.usesEmbedded,.mult L.mult impl.usesBehavioral impl.usesEmbedded,.mult L.mult impl.usesBehavioral impl.usesEmbedded,
        .addFull (!c.conj) L.add,.addFull c.conj L.add,
        .xconvert .signed c.wo c.bpo c.q c.o L.conv,.xconvert .signed c.wo c.bpo c.q c.o L.conv,
        cmultTimedPack,.outport 1][i]?.getD (.inport 0) := by
  simp [runPrim,busMultComplexCmultRaw,cmultTimedRaw,cmultTimedRep,cmultTimedExp,cmultTimedPack]

set_option maxRecDepth 4096 in
private theorem bmci_drivers (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl) :
    runDrivers (busMultComplexCmultRaw c L impl) =
      #[#[],#[],#[some (0,1)],#[some (1,1)],#[some (2,1)],#[some (3,1)],
        #[some (4,1),some (5,1)],#[some (4,2),some (5,2)],
        #[some (4,4),some (5,3)],#[some (4,3),some (5,4)],
        #[some (6,1),some (7,1)],#[some (8,1),some (9,1)],
        #[some (10,1)],#[some (11,1)],#[some (12,1),some (13,1)],#[some (14,1)]] := by
  simp [runDrivers,busMultComplexCmultRaw,cmultTimedRaw,Netlist.driver,Prim.arity,cmultTimedRep,cmultTimedExp,
    cmultTimedPack,List.findIdx?_cons,List.find?_cons,List.range_succ]

private theorem bmci_topological (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl) :
    RunTopological (busMultComplexCmultRaw c L impl) := by
  intro i hi j hj src port hd
  have hi16 : i < 16 := by simpa [bmci_len] using hi
  have hj2 : j < 2 := by
    rw [bmci_prim] at hj
    interval_cases i <;> simp [cmultTimedRep,cmultTimedExp,cmultTimedPack,Prim.arity] at hj <;> omega
  interval_cases i <;> interval_cases j <;> simp [bmci_drivers] at hd <;> omega

private theorem bmciBlock_in (ins : Array (Array (Option TV))) (T k : ℕ) :
    runBlockStreams ins T (.inport (k+1)) [] = #[cmultTimedInputStream ins T k] := by
  simp [runBlockStreams,cmultTimedInputStream]

private theorem bmciBlock_out (ins : Array (Array (Option TV))) (T : ℕ) (xs : Array (Option TV)) :
    runBlockStreams ins T (.outport 1) [xs] = #[xs] := rfl

private theorem bmci_mult_comb (M : ℕ) (beh emb : Bool) (xs : List TV) :
    Prim.evalComb (.mult M beh emb) xs = Prim.evalComb (.mult M true false) xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y xs => cases xs <;> rfl

private theorem bmci_mult_run (ins : Array (Array (Option TV))) (T M : ℕ)
    (beh emb : Bool) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T (.mult M beh emb) srcs = runBlockStreams ins T (.mult M true false) srcs := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,bmci_mult_comb]

private def bmciSources (c : CmultSyncCfg) (L : BusMultComplexLatency) (_impl : BusMultImpl)
    (ins : Array (Array (Option TV))) (T i : ℕ) : List (Array (Option TV)) :=
  #[[],[],[cmultTimedInputStream ins T 0],[cmultTimedInputStream ins T 1],
    [cmultTimedRepStream 0 ins T 0],[cmultTimedRepStream 0 ins T 1],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa 0 ins T 0) T 0,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb 0 ins T 1) T 0],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa 0 ins T 0) T 1,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb 0 ins T 1) T 1],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa 0 ins T 0) T 3,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb 0 ins T 1) T 2],
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa 0 ins T 0) T 2,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb 0 ins T 1) T 3],
    [cmultTimedProductStream c 0 L.mult ins T 0,cmultTimedProductStream c 0 L.mult ins T 1],
    [cmultTimedProductStream c 0 L.mult ins T 2,cmultTimedProductStream c 0 L.mult ins T 3],
    [cmultTimedAddStream c 0 L.mult L.add ins T false],[cmultTimedAddStream c 0 L.mult L.add ins T true],
    [cmultTimedConvertStream c 0 L.mult L.add L.conv ins T false,cmultTimedConvertStream c 0 L.mult L.add L.conv ins T true],
    [cmultTimedRunStream c 0 L.mult L.add L.conv ins T]][i]!

private theorem bmci_equations (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (busMultComplexCmultRaw c L impl) ins T (bmciTable c L impl ins T) := by
  intro i hi
  have hi16 : i < 16 := by simpa [bmciTable] using hi
  refine ⟨bmciSources c L impl ins T i,?_,?_⟩
  all_goals interval_cases i
  all_goals simp [bmciSources,runInputs,bmci_prim,bmci_drivers,cmultTimedRep,cmultTimedExp,cmultTimedPack,
    Prim.arity,bmciTable,List.range_succ,cmultTimedStreamAt,cmultTimedRepStream,
    cmultTimedProductStream,cmultTimedAddStream,cmultTimedConvertStream,cmultTimedRunStream]
  all_goals try simp [cmultTimedProductOutputs,cmultTimedStreamAt,bmci_mult_run]
  all_goals rfl

private theorem bmci_schedule (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (busMultComplexCmultRaw c L impl) ins T = (bmciTable c L impl ins T).map some := by
  let table := bmciTable c L impl ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busMultComplexCmultRaw c L impl).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busMultComplexCmultRaw c L impl) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busMultComplexCmultRaw c L impl) ins T table
        (by rfl) (bmci_topological c L impl) (bmci_equations c L impl ins T) (by simp [bmci_len]))
    (by simp [states,table,bmciTable,bmci_len])
    (by
      intro i hi
      have hi16 : i < 16 := by simpa [bmci_len] using hi
      interval_cases i <;> simp [states,table,bmciTable])
  simpa [states,table] using hs

private theorem bmci_collect (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl) (T : ℕ) (st : RunState) :
    runCollect (busMultComplexCmultRaw c L impl) T st =
      #[((st[15]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,busMultComplexCmultRaw,cmultTimedRaw,cmultTimedRep,cmultTimedExp,cmultTimedPack,List.findIdx?_cons]

/-- The actual emitted sixteen-node graph is computed by one topological scan,
with no restrictions on optional input samples, changing formats, or latencies. The
selected Mult masks have identical modeled arithmetic to the behavioral flags. -/
theorem busMultComplexCmultRaw_run (c : CmultSyncCfg) (L : BusMultComplexLatency) (impl : BusMultImpl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMultComplexCmultRaw c L impl).run ins T = #[cmultTimedRunStream c 0 L.mult L.add L.conv ins T] := by
  rw [run_eq_schedule,bmci_schedule,bmci_collect]
  simp [bmciTable]


end Casper.Blocks
