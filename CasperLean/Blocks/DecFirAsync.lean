import CasperLean.Blocks.DecFirAsyncStructure
import CasperLean.Blocks.DecFirAsyncOutput
import CasperLean.Core.Ports

/-!
# Clocked, source-shaped decimating FIR composition

The forward register chain followed by the reflected backward register chain
is acyclic when unfolded into its individual registers. `wirePort` executes
those registers. `wireSpec` instead indexes the input service history. Both
packed recoding and scalar wires are explicit at every column boundary.

The column arithmetic and outer reduction compose the accepted FIR-column
interpreter. The marker and sum share the arithmetic enable.
The final conversion runs every clock.
-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync
open CasperLean.FirColAsync

abbrev LaneFrame := Nat → Pair

structure WireSample where
  lanes : LaneFrame
  origin : Option Nat

structure WirePort where
  lanes : LaneFrame
  bits : Nat
  origin : Option Nat

structure Input where
  sync : Bool
  dv : Bool
  lanes : LaneFrame
  bits : Nat

def inputPort (input : Nat → Input) (t : Nat) : WirePort :=
  ⟨(input t).lanes, (input t).bits, some t⟩

def activeEnable (c : Config) (dv : Nat → Bool) (t : Nat) : Bool :=
  !c.asyncOps || dv t

def toColumnInput (front back : WirePort) : ColumnInput :=
  ⟨front.lanes, back.lanes, front.bits, back.bits⟩

def decodePort (c : ColumnConfig) (port : WirePort) : WireSample :=
  ⟨fun i => inputPair c (toColumnInput port port) false i, port.origin⟩

def encodePort (c : ColumnConfig) (sample : WireSample) : WirePort :=
  ⟨sample.lanes,
    packedPairs c.inputFormat ((List.range c.size).map sample.lanes), sample.origin⟩

/-- Forward stages 0..C-1, then backward stages C..2*C-1 in reverse column order. -/
def stageColumn (c : Config) (stage : Nat) : Nat :=
  if stage < c.columnCount then stage else 2 * c.columnCount - 1 - stage

def backwardStage (c : Config) (j : Nat) : Nat := 2 * c.columnCount - 1 - j

def wireInitial (initial : Nat → PipeState LaneFrame) (stage : Nat) :
    PipeState WireSample := fun k => ⟨initial stage k, none⟩

def wirePort (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) : Nat → Nat → WirePort
  | 0, t => inputPort input t
  | k + 1, t =>
      let child := columnConfig c (stageColumn c k)
      encodePort child (pipeOut 1 (wireInitial initial k) (activeEnable c dv)
        (fun u => decodePort child (wirePort c initial dv input k u)) t)

/-- Independent service-history specification. It never calls `wirePort`,
`pipeOut`, `pipeState`, or any arithmetic execution function. -/
def wireSpec (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) : Nat → Nat → WirePort
  | 0, t => inputPort input t
  | k + 1, t =>
      let child := columnConfig c (stageColumn c k)
      encodePort child (pipeSpec 1 (wireInitial initial k) (activeEnable c dv)
        (fun u => decodePort child (wireSpec c initial dv input k u)) t)

theorem wire_contract (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t : Nat) :
    wirePort c initial dv input stage t = wireSpec c initial dv input stage t := by
  induction stage generalizing t with
  | zero => rfl
  | succ k ih =>
      have hs : wirePort c initial dv input k = wireSpec c initial dv input k :=
        funext ih
      simp only [wirePort, wireSpec, hs, pipeOut_contract]

theorem stageColumn_front (c : Config) (j : Nat) (h : j < c.columnCount) :
    stageColumn c j = j := by simp [stageColumn, h]

theorem stageColumn_back (c : Config) (j : Nat) (h : j < c.columnCount) :
    stageColumn c (backwardStage c j) = j := by
  have hnot : ¬ backwardStage c j < c.columnCount := by
    unfold backwardStage
    omega
  unfold stageColumn
  rw [ite_eq_right hnot]
  unfold backwardStage
  omega

theorem folded_last_feedback (c : Config) (h : 0 < c.columnCount) :
    backwardStage c (c.columnCount - 1) = c.columnCount := by
  unfold backwardStage
  omega

theorem folded_adjacent_feedback (c : Config) (j : Nat)
    (h : j + 1 < c.columnCount) :
    backwardStage c j = backwardStage c (j + 1) + 1 := by
  unfold backwardStage
  omega

structure FamilyInitial where
  transport : Nat → PipeState LaneFrame
  adders : Nat → Nat → PipeState Pair
  multipliers : Nat → Nat → PipeState Pair
  columnTrees : Nat → TreeSite → PipeState Pair
  outerTree : TreeSite → PipeState Pair
  syncFirst : PipeState Bool
  syncTree : PipeState Bool
  filled : PipeState Bool
  advance : PipeState Bool
  syncConvert : PipeState Bool
  validity : PipeState Bool
  output : OutputInitial

def columnInitial (c : Config) (initial : FamilyInitial) (j : Nat) : ColumnInitial :=
  { taps := fun i =>
      { bypass := fun k =>
          let front := initial.transport j k i
          let back := initial.transport (backwardStage c j) k
            (reverseLane (columnConfig c j).size i)
          ⟨front.real, front.imag, back.real, back.imag⟩
        adder := initial.adders j i
        multiplier := initial.multipliers j i }
    tree := initial.columnTrees j }

def columnSignals (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (j t : Nat) : ColumnInput :=
  toColumnInput (wirePort c initial.transport dv input j t)
    (wirePort c initial.transport dv input (backwardStage c j) t)

def columnSignalSpec (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (j t : Nat) : ColumnInput :=
  toColumnInput (wireSpec c initial.transport dv input j t)
    (wireSpec c initial.transport dv input (backwardStage c j) t)

theorem column_signal_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) :
    columnSignals c initial dv input = columnSignalSpec c initial dv input := by
  funext j t
  simp only [columnSignals, columnSignalSpec, wire_contract]

def executeColumns (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (j t : Nat) : ColumnOutput :=
  executeColumn (columnConfig c j) (columnInitial c initial j) dv
    (columnSignals c initial dv input j) t

def specifyColumns (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (j t : Nat) : ColumnOutput :=
  specColumn (columnConfig c j) (columnInitial c initial j) dv
    (columnSignalSpec c initial dv input j) t

theorem columns_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) :
    executeColumns c initial dv input = specifyColumns c initial dv input := by
  funext j t
  simp only [executeColumns, specifyColumns, column_contract, column_signal_contract]

def executeSum (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (t : Nat) : Pair :=
  executeTree c.addLatency initial.outerTree (sumPair (outerTreeConfig c))
    (activeEnable c dv) (fun j u => (executeColumns c initial dv input j u).sum)
    (makeTree c.columnCount) t

def specifySum (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (t : Nat) : Pair :=
  treeSpec c.addLatency initial.outerTree (specSumPair (outerTreeConfig c))
    (activeEnable c dv) (fun j u => (specifyColumns c initial dv input j u).sum)
    (makeTree c.columnCount) t

theorem sum_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) :
    executeSum c initial dv input = specifySum c initial dv input := by
  funext t
  simp only [executeSum, specifySum, executeTree_contract, sumPair_eq_spec,
    columns_contract]

def outputConfig (c : Config) : OutputConfig :=
  ⟨c.outputFormat.width, c.outputFormat.point, c.lshift, c.convLatency, c.menu.mode⟩

theorem pipeline_function_contract {α : Type} (depth : Nat) (initial : PipeState α)
    (enable : Nat → Bool) (input : Nat → α) :
    pipeOut depth initial enable input = pipeSpec depth initial enable input :=
  funext (fun t => pipeOut_contract depth initial enable input t)

def convertValid (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (t : Nat) : Bool :=
  if arithmeticLatency c = 0 then dv t
  else pipeOut (arithmeticLatency c) i.filled dv dv t &&
    pipeOut 1 i.advance (fun _ => true) dv t

def validSpec (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (t : Nat) : Bool :=
  if arithmeticLatency c = 0 then dv t
  else pipeSpec (arithmeticLatency c) i.filled dv dv t &&
    pipeSpec 1 i.advance (fun _ => true) dv t

theorem ready_contract (c : Config) (i : FamilyInitial) (dv : Nat → Bool) :
    convertValid c i dv = validSpec c i dv := by
  funext t
  simp only [convertValid, validSpec, pipeOut_contract]

def marker (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) : Bool :=
  let en := activeEnable c dv
  let held := pipeOut (outerTreeLatency c) i.syncTree en
    (pipeOut (syncInputLatency c) i.syncFirst en (fun u => (x u).sync)) t
  held && (!c.asyncOps || convertValid c i dv t)

def markerSpec (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) : Bool :=
  let en := activeEnable c dv
  let held := pipeSpec (outerTreeLatency c) i.syncTree en
    (pipeSpec (syncInputLatency c) i.syncFirst en (fun u => (x u).sync)) t
  held && (!c.asyncOps || validSpec c i dv t)

theorem marker_contract (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) :
    marker c i dv x = markerSpec c i dv x := by
  funext t
  simp only [marker, markerSpec, pipeline_function_contract, ready_contract]

def executeSync (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) : Bool :=
  pipeOut c.convLatency i.syncConvert (fun _ => true) (marker c i dv x) t

def specifySync (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) : Bool :=
  pipeSpec c.convLatency i.syncConvert (fun _ => true) (markerSpec c i dv x) t

theorem sync_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (t : Nat) :
    executeSync c initial dv input t = specifySync c initial dv input t := by
  simp only [executeSync, specifySync, marker_contract, pipeOut_contract]

structure NamedOutput where
  sync : Bool
  data : OutputValue
  valid : Option Bool
  deriving DecidableEq, Repr

def executeNamed (c : Config) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : NamedOutput :=
  { sync := executeSync c initial (fun u => (input u).dv) input t
    data := executeOutput (outputConfig c) p initial.output
      (executeSum c initial (fun u => (input u).dv) input) t
    valid := if c.asyncOps then some
      (pipeOut c.convLatency initial.validity (fun _ => true)
        (convertValid c initial (fun u => (input u).dv)) t) else none }

def specification (c : Config) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : NamedOutput :=
  { sync := specifySync c initial (fun u => (input u).dv) input t
    data := specOutput (outputConfig c) p initial.output
      (specifySum c initial (fun u => (input u).dv) input) t
    valid := if c.asyncOps then some
      (pipeSpec c.convLatency initial.validity (fun _ => true)
        (validSpec c initial (fun u => (input u).dv)) t) else none }

/-- All named outputs, all initial states and arbitrary unbounded input/dv
histories. There are no child-correctness or output-behavior hypotheses. -/
theorem complete_named_contract (c : Config) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    executeNamed c p initial input t = specification c p initial input t := by
  simp only [executeNamed, specification, sync_contract, output_stage_contract,
    sum_contract, ready_contract, pipeOut_contract]

inductive FamilyOutput where
  | empty
  | named (output : NamedOutput)
  deriving DecidableEq, Repr

def runFamily (resolved : Resolved) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : FamilyOutput :=
  match resolved with
  | .empty => .empty
  | .active c => .named (executeNamed c p initial input t)

def familySpec (resolved : Resolved) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : FamilyOutput :=
  match resolved with
  | .empty => .empty
  | .active c => .named (specification c p initial input t)

theorem complete_family_contract (resolved : Resolved) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    runFamily resolved p initial input t = familySpec resolved p initial input t := by
  cases resolved <;> simp only [runFamily, familySpec, complete_named_contract]

theorem empty_family_contract (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : runFamily .empty p initial input t = .empty := rfl

theorem legal_family_named_output (c : Config) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    runFamily (.active c) p initial input t = .named (executeNamed c p initial input t) := rfl

/-- Executable register inventories include all transport and arithmetic state.
Only slots below a configured finite depth correspond to actual registers. -/
structure FamilyState where
  transport : List (PipeState WireSample)
  columns : List ColumnState
  outer : List (Nat → Option Pair)
  syncFirst : PipeState Bool
  syncTree : PipeState Bool
  syncConvert : PipeState Bool
  fillStages : Option (PipeState Bool × PipeState Bool)
  validity : Option (PipeState Bool)
  output : OutputState

def transportCount (c : Config) : Nat :=
  if c.folded then 2 * c.columnCount else c.columnCount

def transportState (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (stage t : Nat) : PipeState WireSample :=
  pipeState (wireInitial initial.transport stage) (activeEnable c dv)
    (fun u => decodePort (columnConfig c (stageColumn c stage))
      (wirePort c initial.transport dv input stage u)) t

def transportStateSpec (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) (stage t : Nat) : PipeState WireSample :=
  fun k => historyRead (wireInitial initial.transport stage)
    (fun u => decodePort (columnConfig c (stageColumn c stage))
      (wireSpec c initial.transport dv input stage u))
    (serviceHistory (activeEnable c dv) t) k

theorem transport_state_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (stage t : Nat) :
    transportState c initial dv input stage t =
      transportStateSpec c initial dv input stage t := by
  funext k
  simp only [transportState, transportStateSpec, pipeState_contract, wire_contract]

def executeState (c : Config) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : FamilyState :=
  { transport := (List.range (transportCount c)).map fun k =>
      transportState c initial (fun u => (input u).dv) input k t
    columns := (List.range c.columnCount).map fun j =>
      columnState (columnConfig c j) (columnInitial c initial j)
        (fun u => (input u).dv) (columnSignals c initial (fun u => (input u).dv) input j) t
    outer := (makeTree c.columnCount).internalNodes.map fun tree =>
      nodeState c.addLatency initial.outerTree (sumPair (outerTreeConfig c))
        (activeEnable c (fun u => (input u).dv))
        (fun j u => (executeColumns c initial (fun v => (input v).dv) input j u).sum) tree t
    syncFirst := pipeState initial.syncFirst (activeEnable c (fun u => (input u).dv))
      (fun u => (input u).sync) t
    syncTree := pipeState initial.syncTree (activeEnable c (fun u => (input u).dv))
      (pipeOut (syncInputLatency c) initial.syncFirst (activeEnable c (fun u => (input u).dv))
        (fun u => (input u).sync)) t
    syncConvert := pipeState initial.syncConvert (fun _ => true)
      (marker c initial (fun u => (input u).dv) input) t
    fillStages := if c.asyncOps && arithmeticLatency c > 0 then some
      (pipeState initial.filled (fun u => (input u).dv) (fun u => (input u).dv) t,
       pipeState initial.advance (fun _ => true) (fun u => (input u).dv) t) else none
    validity := if c.asyncOps then some
      (pipeState initial.validity (fun _ => true) (convertValid c initial (fun u => (input u).dv)) t) else none
    output := executeOutputState (outputConfig c) p initial.output
      (executeSum c initial (fun u => (input u).dv) input) t }

def specificationState (c : Config) (p : OutputPolicies) (initial : FamilyInitial)
    (input : Nat → Input) (t : Nat) : FamilyState :=
  { transport := (List.range (transportCount c)).map fun k =>
      transportStateSpec c initial (fun u => (input u).dv) input k t
    columns := (List.range c.columnCount).map fun j =>
      columnStateSpec (columnConfig c j) (columnInitial c initial j)
        (fun u => (input u).dv) (columnSignalSpec c initial (fun u => (input u).dv) input j) t
    outer := (makeTree c.columnCount).internalNodes.map fun tree =>
      nodeStateSpec c.addLatency initial.outerTree (specSumPair (outerTreeConfig c))
        (activeEnable c (fun u => (input u).dv))
        (fun j u => (specifyColumns c initial (fun v => (input v).dv) input j u).sum) tree t
    syncFirst := fun k => historyRead initial.syncFirst (fun u => (input u).sync)
      (serviceHistory (activeEnable c (fun u => (input u).dv)) t) k
    syncTree := fun k => historyRead initial.syncTree
      (pipeSpec (syncInputLatency c) initial.syncFirst (activeEnable c (fun u => (input u).dv))
        (fun u => (input u).sync)) (serviceHistory (activeEnable c (fun u => (input u).dv)) t) k
    syncConvert := historyRead initial.syncConvert (markerSpec c initial (fun u => (input u).dv) input)
      (serviceHistory (fun _ => true) t)
    fillStages := if c.asyncOps && arithmeticLatency c > 0 then some
      (historyRead initial.filled (fun u => (input u).dv) (serviceHistory (fun u => (input u).dv) t),
       historyRead initial.advance (fun u => (input u).dv) (serviceHistory (fun _ => true) t)) else none
    validity := if c.asyncOps then some (historyRead initial.validity
      (validSpec c initial (fun u => (input u).dv)) (serviceHistory (fun _ => true) t)) else none
    output := specOutputState (outputConfig c) p initial.output
      (specifySum c initial (fun u => (input u).dv) input) t }

theorem complete_state_contract (c : Config) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    executeState c p initial input t = specificationState c p initial input t := by
  have ps (s : PipeState Bool) (e : Nat → Bool) (x : Nat → Bool) :
      pipeState s e x t = fun k => historyRead s x (serviceHistory e t) k :=
    funext (pipeState_contract s e x t)
  have ns (latency : Nat) (s : TreeSite → PipeState Pair)
      (op : TreeSite → Pair → Pair → Pair) (e : Nat → Bool)
      (x : Nat → Nat → Pair) (tree : ReductionTree) :
      nodeState latency s op e x tree t = nodeStateSpec latency s op e x tree t :=
    funext (nodeState_contract latency s op e x tree t)
  simp only [executeState, specificationState, transport_state_contract,
    column_state_contract, column_signal_contract, ns, sumPair_eq_spec,
    columns_contract, ps, marker_contract, ready_contract, pipeline_function_contract, output_state_contract, sum_contract]

end CasperLean.DecFirAsync

namespace CasperLean.DecFirAsync
namespace Simulink
open Casper.Simulink

open CasperLean.FirTapAsync CasperLean.FirColAsync

def dataCount (c : Config) : Nat := if c.busInput then 1 else 2 * c.nInputs

def inputs (c : Config) : Ports :=
  let data := if c.busInput then packed (2 * c.nInputs * c.inputFormat.width)
    else CasperLean.FirTapAsync.Simulink.pin c.inputFormat
  join (bus (Fin c.asyncOps.toNat) flagTy) (bus (Fin (dataCount c)) data)

def outputs (c : Config) : Ports :=
  join (single (packed (2 * c.outputFormat.width))) (bus (Fin (1 + c.asyncOps.toNat)) flagTy)

def encode {c : Config} (x : Stream (inputs c)) (t : Nat) : Input :=
  let raw := fun i => if h : i < dataCount c then ((x t).data (.inr ⟨i, h⟩)).toNat else 0
  let field := fun i => decodeField c.inputFormat (raw i)
  let dv := if h : c.asyncOps then ((x t).data (.inl ⟨0, by simp [h]⟩)).getLsbD 0 else true
  ⟨(x t).sync, dv, fun i => ⟨field (2*i), field (2*i+1)⟩, raw 0⟩

/-- The resolved drawing chooses which flag follows dout. Overflow
is always present, and dv_out is present only for enabled operation. -/
def frame (c : Config) (y : NamedOutput) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => BitVec.ofNat _ y.data.packed)
    (fun i => BitVec.ofBool (if c.asyncOps && ((i.val == 0) == c.validFirst)
      then y.valid.getD false else y.data.overflow)), y.sync⟩

def block (c : Config) (p : OutputPolicies) (i : FamilyInitial) :
    SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (executeNamed c p i (encode x) t)⟩

theorem spec (c : Config) (p : OutputPolicies) (i : FamilyInitial) :
    Spec (block c p i) (fun x t => frame c (specification c p i (encode x) t)) := by
  intro x
  funext t
  exact congrArg (frame c) (complete_named_contract c p i (encode x) t)

/-- Only the free-running configuration with a cleared marker pipeline
has a fixed delay in wall-clock cycles. -/
theorem sync (c : Config) (p : OutputPolicies) (i : FamilyInitial) (h : c.asyncOps = false)
    (first : i.syncFirst = fun _ => false) (tree : i.syncTree = fun _ => false)
    (conv : i.syncConvert = fun _ => false) : SyncContract (block c p i) (nominalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  let dv := fun t => (encode x t).dv
  change pipeOut c.convLatency i.syncConvert (fun _ => true) (marker c i dv (encode x)) = _
  have hm : marker c i dv (encode x) = shift (arithmeticLatency c) false (pulses x) := by
    have he : activeEnable c dv = fun _ => true := by funext t; simp [activeEnable, h]
    funext t
    simp only [marker, he, h, first, tree, Bool.not_false, Bool.true_or, Bool.and_true,
      CasperLean.FirTapAsync.Simulink.pipe_shift, shift_add]
    rfl
  rw [conv, hm, CasperLean.FirTapAsync.Simulink.pipe_shift, shift_add]
  rfl

end Simulink
end CasperLean.DecFirAsync
