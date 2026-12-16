/- Pinned m2025a casper_library_misc/negedge, SLX subsystem SID 71.
   This is a static drawing: its callback only displays a deprecation warning. -/
import CasperLean.Blocks.EdgeDetectRunValues
import CasperLean.Core.RunScheduleLemmas

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Casper.Blocks.Negedge
open Casper.HW Casper.HW.Netlist

/-- The source's five blocks, exact names and exact logical-input order.
In particular Delay drives Logical/1; Inverter drives Logical/2. -/
def circuit : Netlist EdgeV where
  blocks := [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
    (.edgeOp, .logical .and 2 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
    ⟨.delay, 1, .edgeOp, 1⟩, ⟨.inverter, 1, .edgeOp, 2⟩,
    ⟨.edgeOp, 1, .out, 1⟩]
  name
    | .inp => "In" | .delay => "Delay" | .inverter => "Inverter"
    | .edgeOp => "Logical" | .out => "Out"

/-- There are no mask parameters or initializer validation branches. -/
def generate : Except String (Netlist EdgeV) := .ok circuit

theorem generated : generate = .ok circuit := rfl

theorem structure_complete :
    circuit.blocks = [(.inp, .inport 1), (.delay, .delay 1 false),
      (.inverter, .inverter 0), (.edgeOp, .logical .and 2 0), (.out, .outport 1)] ∧
    circuit.wires = [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
      ⟨.delay, 1, .edgeOp, 1⟩, ⟨.inverter, 1, .edgeOp, 2⟩,
      ⟨.edgeOp, 1, .out, 1⟩] ∧
    [circuit.name .inp, circuit.name .delay, circuit.name .inverter,
      circuit.name .edgeOp, circuit.name .out] = ["In", "Delay", "Inverter", "Logical", "Out"] :=
  ⟨rfl, rfl, rfl⟩

theorem ids_nodup : (circuit.blocks.map Prod.fst).Nodup := by simp [circuit]

theorem wire_order (w : Wire EdgeV) (hw : w ∈ circuit.wires) :
    (circuit.blocks.map Prod.fst).idxOf w.src < (circuit.blocks.map Prod.fst).idxOf w.dst := by
  simp [circuit] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [circuit]

theorem ports :
    circuit.blocks.filterMap (fun v => match v.2 with | .inport n => some n | _ => none) = [1] ∧
    circuit.blocks.filterMap (fun v => match v.2 with | .outport n => some n | _ => none) = [1] :=
  ⟨rfl, rfl⟩

theorem clean_preserves : circuit.clean = circuit := by rfl

/-- Reuse the already proved primitive stream computations, with no assumed child contract. -/
abbrev inputStream := edgeDetectRunInput
abbrev delayStream := edgeDetectRunDelay
abbrev inverterStream := edgeDetectRunInvert

def logicStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical .and 2 0)
    [delayStream ins T, inverterStream ins T])[0]?.getD (Array.replicate (T+1) none)

def nodeStreams (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[inputStream ins T], some #[delayStream ins T],
    some #[inverterStream ins T], some #[logicStream ins T], some #[logicStream ins T]]

private theorem scan (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan circuit ins T (Array.replicate 5 none) = (nodeStreams ins T, true) := by
  rw [runScan_eq_foldl]
  simp [circuit, runStep, runInputs, runPrim, runDrivers, Netlist.driver,
    Prim.arity, List.findIdx?_cons, List.range_succ, runBlockStreams,
    Prim.stateful, Prim.latency, edgeDetectRunInput, edgeDetectRunDelay,
    edgeDetectRunInvert, logicStream, nodeStreams,
    show (Array.replicate 5 none : RunState) = #[none,none,none,none,none] from rfl]

/-- All five nodes are resolved in one forward scan, for every optional typed history. -/
theorem schedule_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule circuit ins T = nodeStreams ins T := by
  let states := fun k => if k = 0 then Array.replicate 5 none else nodeStreams ins T
  have h := runSchedule_of_scans circuit ins T 1 states
    (by simp [circuit]) (by simp [states, circuit]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using scan ins T)
    (by simp [states, nodeStreams, circuit]) (by
      intro i hi
      change i < 5 at hi
      interval_cases i <;> simp [states, nodeStreams])
  simpa [states] using h

/-- This theorem is about the repository's optimized Netlist.run itself. -/
theorem run_stream (ins : Array (Array (Option TV))) (T : ℕ) :
    circuit.run ins T = #[logicStream ins T] := by
  rw [run_eq_schedule, schedule_complete]
  simp [runCollect, circuit, nodeStreams, List.findIdx?_cons, List.range_succ]

theorem sem_run (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel generate ins T = circuit.run ins T := rfl

end Casper.Blocks.Negedge
