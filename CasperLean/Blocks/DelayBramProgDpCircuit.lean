import CasperLean.Blocks.DelayBramProgDpProofs
import CasperLean.Blocks.DelayBramProgDpStructure

/-!
# Executing the represented source graph

This is a partial interpreter for the primitive roles emitted by this family.
It consumes the actual graph's unique node records, explicit parameters and
wire drivers.  It does not merely compare the graph with a whole-graph constant.
Malformed nodes, missing or multiple drivers, wrong source types and unsupported
port-B writes fail explicitly. Both RAM enables, write enable and the
subtractor enable are resolved independently from the generated wires.

Symbolic widths/latency/checkbox values are interpreted against `Config`.
Canonical node validation includes all source-set parameters.  The interpreted
counter and subtractor use their decoded widths; RAM depth/latency are checked
against the represented memory/register state.  A typed address source can be
rerouted to another address-producing node and changes execution accordingly.
Thus the generated graph's wiring is operative in the refinement theorem.

The interpreter covers the resolved nonempty circuit.  The empty source branch
has no runtime ports and is rejected by this runtime interpreter; its successful
classification is represented separately in `Source.classify`.
-/

namespace CasperLean.DelayBramProgDp.Circuit

universe u

def uniqueNode (graph : Source.Graph) (id : Source.NodeId) : Option Source.Node :=
  match graph.nodes.filter (fun node => decide (node.id = id)) with
  | [node] => some node
  | _ => none

def drivers (graph : Source.Graph) (target : Source.InputPin) : List Source.OutputPin :=
  (graph.wires.filter (fun wire => decide (wire.target = target))).map Source.Wire.source

def uniqueDriver (graph : Source.Graph) (target : Source.InputPin) :
    Option Source.OutputPin :=
  match drivers graph target with
  | [source] => some source
  | _ => none

def nodeMatches (graph : Source.Graph) (expected : Source.Node) : Bool :=
  decide (uniqueNode graph expected.id = some expected)

def usesOutputDelay (cfg : Config) : Bool :=
  cfg.async && Source.hasTrailingStages cfg.latency

def expectedGraph (cfg : Config) : Source.Graph :=
  Source.nonemptyGraph cfg.async (Source.hasTrailingStages cfg.latency)

/--
Validate every primitive and explicit parameter, with no unrecognized or
duplicate nodes.  Wire identities are consumed later by `route` rather than
checked against an expected complete edge list.
-/
def graphShape (graph : Source.Graph) (mode : Bool) (split : Bool := false) : Bool :=
  let s := mode && split
  let expected := (Source.nonemptyGraph mode s).nodes
  decide (graph.nodes.length = expected.length) &&
    decide (graph.wires.length = if s then 16 else if mode then 14 else 10) &&
    expected.all (nodeMatches graph)

def parameter (graph : Source.Graph) (id : Source.NodeId) (key : Source.ParameterKey) :
    Option Source.ParameterValue := do
  let node ← uniqueNode graph id
  node.parameter key

def resolveNat (cfg : Config) : Source.ParameterValue → Option Nat
  | .integer (.ofNat value) => some value
  | .ramBits => some cfg.ramBits
  | .bramLatency => some cfg.latency
  | .bramLatencyMinusOne => some (cfg.latency - 1)
  | .twoPowRamBits => some cfg.depth
  | _ => none

def resolveBool (cfg : Config) : Source.ParameterValue → Option Bool
  | .integer 0 => some false
  | .integer 1 => some true
  | .async => some cfg.async
  | .text text =>
      if text = "on" then some true
      else if text = "off" then some false
      else none
  | _ => none

def naturalParameter (graph : Source.Graph) (cfg : Config)
    (id : Source.NodeId) (key : Source.ParameterKey) : Option Nat := do
  let value ← parameter graph id key
  resolveNat cfg value

def booleanParameter (graph : Source.Graph) (cfg : Config)
    (id : Source.NodeId) (key : Source.ParameterKey) : Option Bool := do
  let value ← parameter graph id key
  resolveBool cfg value

def constantValue (graph : Source.Graph) (cfg : Config) (id : Source.NodeId) :
    Option Bool := do
  let node ← uniqueNode graph id
  if node.primitive = .constant then
    match node.parameter .constValue with
    | some value => resolveBool cfg value
    | none => none
  else none

def addressSource (graph : Source.Graph) (cfg : Config) (state : State cfg α)
    (input : Input α) (source : Source.OutputPin) : Option Nat := do
  let _ ← uniqueNode graph source.node
  if source.port = 1 then
    match source.node with
    | .delay => some input.delay
    | .writeAddress => some state.wrAddr
    | .subtract => some state.rdAddr
    | _ => none
  else none

def payloadSource (graph : Source.Graph) (input : Input α)
    (source : Source.OutputPin) : Option α := do
  let _ ← uniqueNode graph source.node
  if source = ⟨.din, 1⟩ then some input.data else none

def logicSource (graph : Source.Graph) (cfg : Config) (input : Input α)
    (source : Source.OutputPin) : Option Bool := do
  let _ ← uniqueNode graph source.node
  if source.port = 1 then
    match source.node with
    | .en => some input.en
    | .writeEnable => constantValue graph cfg .writeEnable
    | .readDisable => constantValue graph cfg .readDisable
    | _ => none
  else none

def addressInput (graph : Source.Graph) (cfg : Config) (state : State cfg α)
    (input : Input α) (target : Source.InputPin) : Option Nat := do
  let source ← uniqueDriver graph target
  addressSource graph cfg state input source

def payloadInput (graph : Source.Graph) (input : Input α)
    (target : Source.InputPin) : Option α := do
  let source ← uniqueDriver graph target
  payloadSource graph input source

def logicInput (graph : Source.Graph) (cfg : Config) (input : Input α)
    (target : Source.InputPin) : Option Bool := do
  let source ← uniqueDriver graph target
  logicSource graph cfg input source

structure Routed (α : Type u) where
  counterBits : Nat
  subtractBits : Nat
  counterAdvance : Bool
  subtractAdvance : Bool
  portA : Bool
  portB : Bool
  subtractLeft : Nat
  subtractRight : Nat
  writeAddress : Nat
  writeData : α
  writeEnabled : Bool
  readAddress : Nat

/--
All public inputs, arithmetic operands, memory inputs and terminal connections
are resolved through unique typed drivers.  RAM port B data is checked even
though the emitted zero write-enable makes that datum operationally unused.
-/
def route (graph : Source.Graph) (cfg : Config) (state : State cfg α)
    (input : Input α) : Option (Routed α) := do
  let split := usesOutputDelay cfg
  if graphShape graph cfg.async split then
    let counterBits ← naturalParameter graph cfg .writeAddress .nBits
    let subtractBits ← naturalParameter graph cfg .subtract .nBits
    let addressLatency ← naturalParameter graph cfg .subtract .latency
    let memoryDepth ← naturalParameter graph cfg .ram .depth
    let memoryLatency ← naturalParameter graph cfg .ram .latency
    let trailingLatency ←
      if split then naturalParameter graph cfg .doutDelay .latency
      else some 0
    let latencyMatches : Bool :=
      if split then decide (memoryLatency = 1 ∧ trailingLatency = cfg.latency - 1)
      else decide (memoryLatency = cfg.latency)
    if memoryDepth = cfg.depth ∧ latencyMatches = true ∧ addressLatency = 1 then
      let counterHasEnable ← booleanParameter graph cfg .writeAddress .enable
      let counterAdvance ←
        if counterHasEnable then logicInput graph cfg input ⟨.writeAddress, 1⟩
        else if drivers graph ⟨.writeAddress, 1⟩ = [] then some true else none
      let subEn ← booleanParameter graph cfg .subtract .enable
      let ena ← booleanParameter graph cfg .ram .enA
      let enb ← booleanParameter graph cfg .ram .enB
      let subAdvance ← if subEn then logicInput graph cfg input ⟨.subtract, 3⟩ else some true
      let portA ← if ena then logicInput graph cfg input ⟨.ram, 7⟩ else some true
      let portB ←
        if split then do
          let ramB ← if enb then logicInput graph cfg input ⟨.ram, 8⟩ else some true
          let pipeEnFlag ← booleanParameter graph cfg .doutDelay .enable
          let pipeEn ← if pipeEnFlag then logicInput graph cfg input ⟨.doutDelay, 2⟩ else some true
          some (ramB && pipeEn)
        else if enb then logicInput graph cfg input ⟨.ram, 8⟩ else some true
      let subtractLeft ← addressInput graph cfg state input ⟨.subtract, 1⟩
      let subtractRight ← addressInput graph cfg state input ⟨.subtract, 2⟩
      let writeAddress ← addressInput graph cfg state input ⟨.ram, 1⟩
      let writeData ← payloadInput graph input ⟨.ram, 2⟩
      let _unusedPortBData ← payloadInput graph input ⟨.ram, 5⟩
      let writeEnabled ← logicInput graph cfg input ⟨.ram, 3⟩
      let readAddress ← addressInput graph cfg state input ⟨.ram, 4⟩
      let portBWrite ← logicInput graph cfg input ⟨.ram, 6⟩
      let validOutputPath : Bool :=
        if split then
          decide (uniqueDriver graph ⟨.doutDelay, 1⟩ = some ⟨.ram, 2⟩ ∧
                  uniqueDriver graph ⟨.dout, 1⟩ = some ⟨.doutDelay, 1⟩ ∧
                  uniqueDriver graph ⟨.terminator, 1⟩ = some ⟨.ram, 1⟩)
        else
          decide (uniqueDriver graph ⟨.dout, 1⟩ = some ⟨.ram, 2⟩ ∧
                  uniqueDriver graph ⟨.terminator, 1⟩ = some ⟨.ram, 1⟩)
      if portBWrite then none
      else if validOutputPath then
        some ⟨counterBits, subtractBits, counterAdvance, subAdvance, portA, portB, subtractLeft, subtractRight,
          writeAddress, writeData, writeEnabled, readAddress⟩
      else none
    else none
  else none

def graphStep (graph : Source.Graph) (cfg : Config) (state : State cfg α)
    (input : Input α) : Option (State cfg α) := do
  let routed ← route graph cfg state input
  some
    { clock := state.clock + 1
      wrAddr := if routed.counterAdvance then (state.wrAddr + 1) % (2 ^ routed.counterBits)
                else state.wrAddr
      rdAddr := if routed.subtractAdvance then
                  wrapSub (2 ^ routed.subtractBits) routed.subtractLeft routed.subtractRight
                else state.rdAddr
      memory := fun address =>
        if (routed.portA && routed.writeEnabled) = true ∧ address = routed.writeAddress then
          ⟨some state.clock, routed.writeData⟩
        else state.memory address
      registers := if routed.portB then shiftRegisters state.registers (state.memory routed.readAddress)
                   else state.registers }

/-- Outer absence denotes an invalid graph; inner absence is logical startup. -/
def graphOutput (graph : Source.Graph) (cfg : Config) (state : State cfg α)
    (input : Input α) : Option (Option (Cell α)) := do
  let routed ← route graph cfg state input
  if h : cfg.latency = 0 then some (some (state.memory routed.readAddress))
  else some (state.registers ⟨cfg.latency - 1, by omega⟩)

def graphRun (graph : Source.Graph) (cfg : Config) (zero : α) (xs : Nat → Input α) :
    Nat → Option (State cfg α)
  | 0 => if graphShape graph cfg.async (usesOutputDelay cfg) then some (initialState cfg zero) else none
  | time + 1 => do
      let state ← graphRun graph cfg zero xs time
      graphStep graph cfg state (xs time)

def graphObserve (graph : Source.Graph) (cfg : Config) (zero : α)
    (xs : Nat → Input α) (time : Nat) : Option (Option (Cell α)) := do
  let state ← graphRun graph cfg zero xs time
  graphOutput graph cfg state (xs time)

/-- The public data projection removes only the logical contributor tag.
Both optional layers retain their separately documented interpreter/startup meanings. -/
def graphDout (graph : Source.Graph) (cfg : Config) (zero : α)
    (xs : Nat → Input α) (time : Nat) : Option (Option α) := do
  let observed ← graphObserve graph cfg zero xs time
  some (observed.map Cell.data)

theorem generated_graph_shape (mode split : Bool) :
    graphShape (Source.nonemptyGraph mode split) mode split = true := by
  cases mode <;> cases split <;> decide

theorem generated_expected_shape (cfg : Config) :
    graphShape (expectedGraph cfg) cfg.async (usesOutputDelay cfg) = true := by
  unfold expectedGraph usesOutputDelay
  cases hm : cfg.async <;> cases hs : Source.hasTrailingStages cfg.latency <;> decide

/-- Complete routed operands of the actual generated graph, at every state. -/
theorem generated_routing (cfg : Config) (state : State cfg α) (input : Input α) :
    route (expectedGraph cfg) cfg state input =
      some ⟨cfg.ramBits, cfg.ramBits, advances cfg input, advances cfg input,
        advances cfg input, advances cfg input, state.wrAddr, input.delay,
        state.wrAddr, input.data, advances cfg input, state.rdAddr⟩ := by
  unfold route
  dsimp only
  rw [generated_expected_shape]
  unfold expectedGraph usesOutputDelay
  cases hm : cfg.async
  · simp [hm, naturalParameter, booleanParameter,
      parameter, resolveNat, resolveBool, uniqueNode, uniqueDriver, drivers,
      addressInput, payloadInput, logicInput, addressSource, payloadSource,
      logicSource, constantValue, advances,
      Source.nonemptyGraph, Source.fixedWires,
      Source.dinNode, Source.delayNode, Source.counterNode,
      Source.subtractNode, Source.writeEnableNode, Source.readDisableNode,
      Source.ramNode, Source.terminatorNode, Source.doutNode,
      Source.Node.parameter, Source.lookupParameter]
  · cases hs : Source.hasTrailingStages cfg.latency
    · simp [hm, naturalParameter, booleanParameter,
        parameter, resolveNat, resolveBool, uniqueNode, uniqueDriver, drivers,
        addressInput, payloadInput, logicInput, addressSource, payloadSource,
        logicSource, constantValue, advances,
        Source.nonemptyGraph, Source.fixedWires, Source.enableWire,
        Source.dinNode, Source.delayNode, Source.enableNode, Source.counterNode,
        Source.subtractNode, Source.readDisableNode,
        Source.ramNode, Source.terminatorNode, Source.doutNode,
        Source.Node.parameter, Source.lookupParameter]
    · simp [hm, naturalParameter, booleanParameter,
        parameter, resolveNat, resolveBool, uniqueNode, uniqueDriver, drivers,
        addressInput, payloadInput, logicInput, addressSource, payloadSource,
        logicSource, constantValue, advances,
        Source.nonemptyGraph, Source.fixedWires, Source.enableWire,
        Source.dinNode, Source.delayNode, Source.enableNode, Source.counterNode,
        Source.subtractNode, Source.readDisableNode,
        Source.ramNode, Source.terminatorNode, Source.doutDelayNode, Source.doutNode,
        Source.Node.parameter, Source.lookupParameter]

/-- Each interpreted source-graph transition is exactly the represented model. -/
theorem graphStep_generated (cfg : Config) (state : State cfg α) (input : Input α) :
    graphStep (expectedGraph cfg) cfg state input =
      some (step cfg state input) := by
  rw [graphStep, generated_routing]
  simp [step, Config.depth]

theorem graphOutput_generated (cfg : Config) (state : State cfg α) (input : Input α) :
    graphOutput (expectedGraph cfg) cfg state input =
      some (output cfg state) := by
  rw [graphOutput, generated_routing]
  by_cases h : cfg.latency = 0 <;> simp [output, h]

/-- Graph interpretation agrees on every finite prefix, with no history bound. -/
theorem graphRun_generated (cfg : Config) (zero : α) (xs : Nat → Input α) (time : Nat) :
    graphRun (expectedGraph cfg) cfg zero xs time =
      some (run cfg zero xs time) := by
  induction time with
  | zero => simp [graphRun, generated_expected_shape, run]
  | succ time ih => simp [graphRun, ih, graphStep_generated, run]

theorem graphObserve_generated (cfg : Config) (zero : α)
    (xs : Nat → Input α) (time : Nat) :
    graphObserve (expectedGraph cfg) cfg zero xs time =
      some (observe cfg zero xs time) := by
  simp [graphObserve, graphRun_generated, graphOutput_generated, observe]

/-- The actual interpreted source graph satisfies the independent history contract. -/
theorem graphObserve_contract (cfg : Config) (zero : α)
    (xs : Nat → Input α) (time : Nat) :
    graphObserve (expectedGraph cfg) cfg zero xs time =
      some (contract cfg zero xs time) := by
  rw [graphObserve_generated, observe_eq_contract]

/-- The interpreted public data output agrees after erasing instrumentation. -/
theorem graphDout_contract (cfg : Config) (zero : α)
    (xs : Nat → Input α) (time : Nat) :
    graphDout (expectedGraph cfg) cfg zero xs time =
      some (publicContract cfg zero xs time) := by
  rw [graphDout, graphObserve_contract]
  rfl

def ofResolved (parameters : Source.ResolvedParameters) : Config :=
  ⟨parameters.ramBits, parameters.latency, parameters.async⟩

theorem classified_runtime_positive (raw : Source.RawParameters)
    (parameters : Source.ResolvedParameters)
    (h : Source.classify raw = .runtime parameters) :
    RuntimeConfig (ofResolved parameters) := by
  exact Source.runtime_width_positive raw parameters h

/--
Complete classified-runtime bridge: the raw resolved integer/checkbox inputs
select this exact graph, satisfy the nonempty model domain, execute as the
represented state machine and meet both tagged and public-data contracts.
The sole premise is an input classification, never a behavioral assumption.
-/
theorem classified_runtime_contract (raw : Source.RawParameters)
    (parameters : Source.ResolvedParameters)
    (h : Source.classify raw = .runtime parameters)
    (zero : α) (xs : Nat → Input α) (time : Nat) :
    RuntimeConfig (ofResolved parameters) ∧
    Source.construction raw = expectedGraph (ofResolved parameters) ∧
    graphRun (Source.construction raw) (ofResolved parameters) zero xs time =
      some (run (ofResolved parameters) zero xs time) ∧
    graphObserve (Source.construction raw) (ofResolved parameters) zero xs time =
      some (contract (ofResolved parameters) zero xs time) ∧
    graphDout (Source.construction raw) (ofResolved parameters) zero xs time =
      some (publicContract (ofResolved parameters) zero xs time) := by
  refine ⟨classified_runtime_positive raw parameters h,
    Source.runtime_construction raw parameters h, ?_, ?_, ?_⟩
  · rw [Source.runtime_construction raw parameters h]
    exact graphRun_generated (ofResolved parameters) zero xs time
  · rw [Source.runtime_construction raw parameters h]
    exact graphObserve_contract (ofResolved parameters) zero xs time
  · rw [Source.runtime_construction raw parameters h]
    exact graphDout_contract (ofResolved parameters) zero xs time

theorem duplicate_node_rejected (node : Source.Node) :
    uniqueNode ⟨[node, node], []⟩ node.id = none := by
  simp [uniqueNode]

theorem duplicate_driver_rejected (left right : Source.OutputPin)
    (target : Source.InputPin) :
    uniqueDriver ⟨[], [⟨left, target⟩, ⟨right, target⟩]⟩ target = none := by
  simp [uniqueDriver, drivers]

theorem invalid_shape_has_no_step (graph : Source.Graph) (cfg : Config)
    (state : State cfg α) (input : Input α)
    (h : graphShape graph cfg.async (usesOutputDelay cfg) = false) :
    graphStep graph cfg state input = none := by
  simp [graphStep, route, h]

theorem empty_is_not_a_runtime_graph (mode split : Bool) :
    graphShape Source.emptyGraph mode split = false := by
  cases mode <;> cases split <;> decide

theorem empty_runtime_has_no_step (cfg : Config) (state : State cfg α) (input : Input α) :
    graphStep Source.emptyGraph cfg state input = none := by
  exact invalid_shape_has_no_step _ _ _ _ (empty_is_not_a_runtime_graph cfg.async (usesOutputDelay cfg))

end CasperLean.DelayBramProgDp.Circuit
