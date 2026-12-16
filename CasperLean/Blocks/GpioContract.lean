import CasperLean.Core.Ports
import CasperLean.Blocks.GpioSource
import CasperLean.Blocks.GpioTrace

/-! Public structural and configuration contract.  The trace interpreter is a
separate executable mathematical circuit; its arithmetic and temporal contract
does not assume correctness of a vendor gateway, sw_reg, or physical pad.
-/
namespace Casper.Blocks.Gpio
open Source

inductive Signal where
  | sample (value : Trace.Dyadic)
  | packet (value : Trace.Packet)

abbrev NodeState := Node → Option Signal

def incoming (g : Graph) (s : NodeState) (node : Node) : Option Signal :=
  ((g.wires.find? (fun edge => edge.2 == node)).map Prod.fst).bind s

def primitiveStep (f : Trace.Format) (r : Trace.Resolution) (event : Nat)
    (input : Trace.Dyadic) (node : Node) (operand : Option Signal) : Option Signal :=
  match node with
  | .simIn | .gpioOut => some (.sample input)
  | .gatewayIn | .convert =>
      match operand with
      | some (.sample value) => some (.packet (Trace.convert f r event value))
      | _ => none
  | .gatewayOut | .gpioIn | .simOut => operand

def nodeStep (g : Graph) (f : Trace.Format) (r : Trace.Resolution) (event : Nat)
    (input : Trace.Dyadic) (s : NodeState) (node : Node) : NodeState :=
  fun n => if n = node then primitiveStep f r event input node (incoming g s node)
    else s n

/-- Execute the represented nodes and their actual source/destination wiring. -/
def executeDrawing (g : Graph) (f : Trace.Format) (r : Trace.Resolution)
    (event : Nat) (input : Trace.Dyadic) : NodeState :=
  g.nodes.foldl (nodeStep g f r event input) (fun _ => none)

theorem input_drawing_execution (f : Trace.Format) (r : Trace.Resolution)
    (event : Nat) (x : Trace.Dyadic) :
    executeDrawing inputGraph f r event x .gpioIn =
      some (.packet (Trace.evaluate .input f r event x)) := by
  simp [executeDrawing, inputGraph, nodeStep, incoming, primitiveStep,
    Trace.evaluate, Trace.gatewayIn]

theorem output_drawing_execution (f : Trace.Format) (r : Trace.Resolution)
    (event : Nat) (x : Trace.Dyadic) :
    executeDrawing outputGraph f r event x .simOut =
      some (.packet (Trace.evaluate .output f r event x)) := by
  simp [executeDrawing, outputGraph, nodeStep, incoming, primitiveStep,
    Trace.evaluate, Trace.gatewayOut]

def drawingPacket (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (event : Nat) (x : Trace.Dyadic) : Option Trace.Packet :=
  let result := match d with
    | .input => executeDrawing inputGraph f r event x .gpioIn
    | .output => executeDrawing outputGraph f r event x .simOut
  match result with
  | some (.packet p) => some p
  | _ => none

theorem drawing_packet_contract (d : Trace.Direction) (f : Trace.Format)
    (r : Trace.Resolution) (event : Nat) (x : Trace.Dyadic) :
    drawingPacket d f r event x = some (Trace.numericalSpec f r event x) := by
  cases d <;> simp [drawingPacket, input_drawing_execution,
    output_drawing_execution, Trace.evaluation_contract]

def drawingSamples (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) : Option Trace.Packet :=
  (input t).bind (drawingPacket d f r t)

def execute (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) : Option Trace.Packet :=
  if r.latency = 0 then drawingSamples d f r input t
  else Trace.run (drawingSamples d f r input) t (r.latency - 1)

theorem drawing_samples_equal (d : Trace.Direction) (f : Trace.Format)
    (r : Trace.Resolution) (input : Nat → Option Trace.Dyadic) :
    drawingSamples d f r input = Trace.samples d f r input := by
  funext t
  cases h : input t <;>
    simp [drawingSamples, Trace.samples, h, drawing_packet_contract,
      Trace.evaluation_contract]

/-- Main executable drawing theorem, for all clock histories and all resolutions. -/
theorem family_contract (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) :
    execute d f r input t = Trace.streamSpec f r input t := by
  unfold execute
  rw [drawing_samples_equal]
  exact Trace.trace_contract d f r input t

def traceArithmetic : Source.Arithmetic → Trace.Arithmetic
  | .boolean => .boolean
  | .unsigned => .unsigned
  | .signed => .signed

def traceDirection : Source.Direction → Option Trace.Direction
  | .input => some .input
  | .output => some .output
  | .unsupported _ => none

/-- This is mathematical primitive resolution, not an errordlg rejection test. -/
def resolveCircuit (c : Config) : Option (Trace.Direction × Trace.Format) :=
  (traceDirection c.direction).bind fun d =>
    (Trace.resolveFormat (traceArithmetic c.arithmetic) c.bitwidth c.binPoint).map
      (fun f => (d, f))

def executeConfig (c : Config) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) : Option Trace.Packet :=
  (resolveCircuit c).bind fun df => execute df.1 df.2 r input t

theorem resolved_family_contract (c : Config) (d : Trace.Direction) (f : Trace.Format)
    (h : resolveCircuit c = some (d, f)) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) :
    executeConfig c r input t = Trace.streamSpec f r input t := by
  simp [executeConfig, h, family_contract]

theorem unresolved_family_absent (c : Config) (h : resolveCircuit c = none)
    (r : Trace.Resolution) (input : Nat → Option Trace.Dyadic) (t : Nat) :
    executeConfig c r input t = none := by simp [executeConfig, h]

theorem resolved_delivery (c : Config) (d : Trace.Direction) (f : Trace.Format)
    (h : resolveCircuit c = some (d, f)) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) :
    executeConfig c r input (t + r.latency) =
      (input t).map (Trace.numericalSpec f r t) := by
  rw [resolved_family_contract c d f h]
  simp [Trace.streamSpec]

def publicWidth (c : Config) : Int :=
  match c.arithmetic with
  | .boolean => 1
  | .unsigned | .signed => c.bitwidth

theorem width_contract (c : Config) : effectiveWidth c = publicWidth c := by
  cases h : c.arithmetic <;> simp [effectiveWidth, publicWidth, h]

/-- Independent public warning condition. No clause means rejection. -/
def WarningSpec (c : Config) : Diagnostic → Prop
  | .unsupportedDirection => ∃ text, c.direction = .unsupported text
  | .ddrNeedsRegister => c.ddr = true ∧ c.regIOB = false
  | .ddrCardinality => c.ddr = true ∧ 2 * (c.pinIndices.length : Int) ≠ publicWidth c
  | .sdrCardinality => c.ddr = false ∧ (c.pinIndices.length : Int) ≠ publicWidth c

theorem warning_contract (c : Config) (d : Diagnostic) :
    d ∈ diagnostics c ↔ WarningSpec c d := by
  have hw := width_contract c
  cases hd : c.ddr <;> cases hr : c.regIOB <;>
    cases hv : c.direction <;> cases d <;>
    simp [diagnostics, directionDiagnostics, electricalDiagnostics, WarningSpec,
      hd, hr, hv, hw]

def TopologySpec (c : Config) (g : Graph) : Prop :=
  match c.direction with
  | .input => g.publicInputs = ["sim_in"] ∧ g.publicOutputs = ["gpio_in"] ∧
      g.nodes.length = 3 ∧ g.wires.length = 2 ∧
      (.simIn, .gatewayIn) ∈ g.wires ∧ (.gatewayIn, .gpioIn) ∈ g.wires ∧
      .convert ∉ g.nodes ∧ .gatewayOut ∉ g.nodes
  | .output => g.publicInputs = ["gpio_out"] ∧ g.publicOutputs = ["sim_out"] ∧
      g.nodes.length = 4 ∧ g.wires.length = 3 ∧
      (.gpioOut, .convert) ∈ g.wires ∧ (.convert, .gatewayOut) ∈ g.wires ∧
      (.gatewayOut, .simOut) ∈ g.wires ∧ .gatewayIn ∉ g.nodes
  | .unsupported _ => g.nodes = [] ∧ g.wires = [] ∧
      g.publicInputs = [] ∧ g.publicOutputs = []

theorem topology_contract (c : Config) : TopologySpec c (graph c) := by
  cases h : c.direction <;>
    simp [TopologySpec, graph, h, inputGraph, outputGraph, emptyGraph]

def ArgumentsSpec (c : Config) (args : Option PrimitiveArguments) : Prop :=
  match c.direction with
  | .unsupported _ => args = none
  | .input => ∃ a, args = some a ∧ a.arithmetic = c.arithmetic ∧
      a.width = c.bitwidth ∧ a.binPoint = c.binPoint ∧
      a.displayBoolean = decide (c.arithmetic = .boolean) ∧
      a.periodExpression = some "sample_period"
  | .output => ∃ a, args = some a ∧ a.arithmetic = c.arithmetic ∧
      a.width = c.bitwidth ∧ a.binPoint = c.binPoint ∧
      a.displayBoolean = decide (c.arithmetic = .boolean) ∧
      a.periodExpression = none

theorem arguments_contract (c : Config) : ArgumentsSpec c (primitiveArguments c) := by
  cases h : c.direction <;> simp [ArgumentsSpec, primitiveArguments, h]

def MaskContract (c : Config) (oldPorts : List String) (r : MaskResult) : Prop :=
  TopologySpec c r.circuit ∧ ArgumentsSpec c r.arguments ∧
  (∀ d, d ∈ r.warnings ↔ WarningSpec c d) ∧
  (∀ p, p ∈ r.retainedPorts ↔ p ∈ oldPorts ∧ p ∈ selectedPorts c) ∧
  (∀ p, p ∈ r.removedPorts ↔ p ∈ oldPorts ∧ p ∉ selectedPorts c)

theorem initializer_contract (c : Config) (oldPorts : List String) :
    MaskContract c oldPorts (normalInitialize c oldPorts) := by
  refine ⟨topology_contract c, arguments_contract c, warning_contract c, ?_, ?_⟩
  · intro p
    simp [normalInitialize]
  · intro p
    simp [normalInitialize]

theorem initialization_outcomes (c : Config) (old : List String) (partialGraph : Graph)
    (id : String) :
    initializeMask c old .success = .completed (normalInitialize c old) ∧
    initializeMask c old (.callbackDelete partialGraph) = .returned partialGraph ∧
    initializeMask c old (.otherException id partialGraph) = .rethrown id partialGraph := by
  simp [initializeMask]

theorem configuration_partition (c : Config) :
    (c.direction = .input ∨ c.direction = .output ∨
      ∃ text, c.direction = .unsupported text) ∧
    (c.arithmetic = .boolean ∨ c.arithmetic = .unsigned ∨ c.arithmetic = .signed) ∧
    (c.bitwidth < 0 ∨ c.bitwidth = 0 ∨ 0 < c.bitwidth) ∧
    (c.pinIndices = [] ∨ ∃ a rest, c.pinIndices = a :: rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : c.direction <;> simp
  · cases h : c.arithmetic <;> simp
  · omega
  · cases h : c.pinIndices with
    | nil => exact Or.inl rfl
    | cons a rest => exact Or.inr ⟨a, rest, rfl⟩

/-- The evaluated `io_group_real` popup makes the source `custom` guard vacuous:
electrical diagnostics are independent of the group, including `custom`. -/
theorem custom_does_not_bypass_electrical_checks (c : Config) (g : String) :
    electricalDiagnostics { c with group := g } = electricalDiagnostics c ∧
    (c.group = "custom" → c.ddr = true → c.regIOB = false →
      Diagnostic.ddrNeedsRegister ∈ diagnostics c) := by
  refine ⟨rfl, fun _ hd hr => (warning_contract c .ddrNeedsRegister).mpr ⟨hd, hr⟩⟩

theorem warning_does_not_reject (c : Config) (old : List String) :
    (normalInitialize c old).circuit = graph c ∧
    initializeMask c old .success = .completed (normalInitialize c old) := by
  exact ⟨rfl, rfl⟩

theorem ddr_diagnostic_order (c : Config) (hd : c.ddr = true)
    (hr : c.regIOB = false)
    (hw : 2 * (c.pinIndices.length : Int) ≠ effectiveWidth c) :
    electricalDiagnostics c = [.ddrNeedsRegister, .ddrCardinality] := by
  simp [electricalDiagnostics, hd, hr, hw]

theorem boolean_ddr_mismatch (c : Config) (ha : c.arithmetic = .boolean)
    (hd : c.ddr = true) :
    Diagnostic.ddrCardinality ∈ diagnostics c := by
  apply (warning_contract c .ddrCardinality).mpr
  refine ⟨hd, ?_⟩
  simp only [publicWidth, ha]
  omega

theorem odd_ddr_mismatch (c : Config) (hd : c.ddr = true) (k : Int)
    (hw : publicWidth c = 2 * k + 1) :
    Diagnostic.ddrCardinality ∈ diagnostics c := by
  apply (warning_contract c .ddrCardinality).mpr
  refine ⟨hd, ?_⟩
  omega

theorem nonpositive_sdr_partition (c : Config) (hd : c.ddr = false)
    (hw : publicWidth c ≤ 0) :
    (Diagnostic.sdrCardinality ∉ diagnostics c ↔
      publicWidth c = 0 ∧ c.pinIndices.length = 0) := by
  rw [warning_contract]
  simp only [WarningSpec]
  constructor
  · intro h
    have h' : (c.pinIndices.length : Int) = publicWidth c :=
      Classical.byContradiction fun hne => h ⟨hd, hne⟩
    omega
  · rintro ⟨h1, h2⟩ ⟨_, hne⟩
    exact hne (by omega)

theorem ddr_callback_forces_register (c : Config) :
    (ddrCallback c true).ddr = true ∧ (ddrCallback c true).regIOB = true ∧
    (ddrCallback c false).regIOB = c.regIOB := by simp [ddrCallback]

theorem raw_boolean_width_is_forwarded (c : Config) (h : c.direction = .output)
    (ha : c.arithmetic = .boolean) :
    effectiveWidth c = 1 ∧
    (primitiveArguments c).map PrimitiveArguments.width = some c.bitwidth := by
  simp [effectiveWidth, ha, primitiveArguments, h]

def BackendContract (c : Config) (r : Except BackendError BackendPlan) : Prop :=
  match backendPrecheck c with
  | some error => r = .error error
  | none =>
    match c.direction with
    | .unsupported _ => r = .error .unsupportedDirection
    | .input | .output =>
      match c.pinIndices with
      | [] => r = .error .emptyPins
      | first :: rest => ∃ p, r = .ok p ∧ p.width = publicWidth c ∧
          p.padWidthTwice = 2 * (if c.ddr then publicWidth c / 2 else publicWidth c) ∧
          p.firstPin = first ∧ p.lastPin = rest.getLastD first ∧
          p.pinIndices = c.pinIndices ∧ p.phase = c.clockPhase ∧
          p.regIOB = c.regIOB ∧ p.ddr = c.ddr ∧ p.delayChild = c.ioDelay ∧
          p.delayLoadBit = 24 ∧ p.delayResetBit = 16 ∧ p.delayValueBits = 9 ∧
          p.constraintIndices = List.range (if c.ddr then publicWidth c / 2 else publicWidth c).toNat ∧
          some p.hdlModule = chooseModule c ∧ p.top = topRoute c ∧
          p.constraints = constraintRoute c ∧ p.managedPinOrder = managedPinOrder c ∧
          p.termination = emittedTermination c ∧
          p.gatewayCandidate = gatewayName c.gatewaySourcePath ∧
          p.gatewayNet = gatewaySignal c ∧ p.gatewayWidth = publicWidth c ∧
          p.directAssignment = directGatewayAssignment c ∧
          p.simDevice = simDeviceParameter c ∧ p.ultrascale = ultrascaleParameter c ∧
          p.portBypass = portBypassParameter c

theorem backend_contract (c : Config) : BackendContract c (backend c) := by
  have hw := width_contract c
  cases hc : backendPrecheck c with
  | some error => simp [BackendContract, backend, hc]
  | none =>
    cases hd : c.direction <;> cases hp : c.pinIndices <;>
      simp [BackendContract, backend, hc, chooseModule, hd, hp, backendBody,
        padWidthTwice, padWidth, constraintIndices, hw]

theorem backend_invalid_direction_priority (c : Config) (text : String)
    (h : c.direction = .unsupported text) (hc : backendPrecheck c = none) :
    backend c = .error .unsupportedDirection := by
  simp [backend, chooseModule, h, hc]

theorem backend_module_partition (c : Config) :
    (c.direction = .input → chooseModule c =
      some (if differential c then .differentialInput else .singleInput)) ∧
    (c.direction = .output → chooseModule c =
      some (if differential c then .differentialOutput else .singleOutput)) := by
  constructor <;> intro h <;> simp [chooseModule, h]

theorem gateway_route_priority (c : Config) (h : resolvedGroup c = "gateway") :
    topRoute c = .gatewayBypass ∧ constraintRoute c = .none := by
  simp [topRoute, constraintRoute, h]

theorem managed_conditions (c : Config) :
    managed c = true ↔ c.manageLEDs = true ∧ resolvedGroup c = c.managedBank ∧
      c.direction = .output ∧ differential c = false ∧ c.ddr = false := by
  simp [managed, Bool.and_eq_true, and_assoc]

theorem managed_route_agreement (c : Config)
    (hg : resolvedGroup c ≠ "gateway") (hm : managed c = true) :
    topRoute c = .managedLEDs ∧ constraintRoute c = .none ∧
    differential c = false ∧ c.direction = .output ∧ c.ddr = false := by
  have hc := (managed_conditions c).mp hm
  exact ⟨by simp [topRoute, hg, hm], by simp [constraintRoute, hm],
    hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2⟩

theorem unrelated_bank_is_physical (c : Config)
    (hb : resolvedGroup c ≠ c.managedBank) (hg : resolvedGroup c ≠ "gateway") :
    managed c = false ∧ physical c = true := by
  have hm : managed c = false := by simp [managed, hb]
  exact ⟨hm, by simp [physical, hg, hm]⟩

theorem managed_pin_order_preserved (c : Config) (hw : 1 < effectiveWidth c) :
    managedPinOrder c = c.pinIndices.reverse := by simp [managedPinOrder, hw]

theorem phase_partition (phase : Int) :
    (phase = 0 ∧ phaseClock phase = some .clock) ∨
    (phase = 90 ∧ phaseClock phase = some .clock90) ∨
    (phase = 180 ∧ phaseClock phase = some .inverseClock) ∨
    (phase = 270 ∧ phaseClock phase = some .inverseClock90) ∨
    (phase ≠ 0 ∧ phase ≠ 90 ∧ phase ≠ 180 ∧ phase ≠ 270 ∧
      phaseClock phase = none) := by
  by_cases h0 : phase = 0
  · simp [h0, phaseClock]
  by_cases h90 : phase = 90
  · simp [h90, phaseClock]
  by_cases h180 : phase = 180
  · simp [h180, phaseClock]
  by_cases h270 : phase = 270
  · simp [h270, phaseClock]
  exact Or.inr (Or.inr (Or.inr (Or.inr
    ⟨h0, h90, h180, h270, by simp [phaseClock, h0, h90, h180, h270]⟩)))

/-- Exact source lane addresses; no simultaneous-pair sampling assertion. -/
def positiveLane (pin : Nat) : Nat := 2 * pin
def negativeLane (pin : Nat) : Nat := 2 * pin + 1

theorem ddr_lane_partition (pin other : Nat) :
    positiveLane pin ≠ negativeLane other ∧
    (positiveLane pin = positiveLane other ↔ pin = other) ∧
    (negativeLane pin = negativeLane other ↔ pin = other) := by
  simp only [positiveLane, negativeLane]
  omega

theorem ddr_constraint_width_contract (c : Config) (n : Nat)
    (hw : effectiveWidth c = 2 * (n : Int)) (hd : c.ddr = true) :
    padWidth c = n ∧ padWidthTwice c = 2 * (n : Int) ∧
    (constraintIndices c).length = n ∧
    (∀ i, i ∈ constraintIndices c ↔ i < n) := by
  simp [padWidth, padWidthTwice, hd, hw, constraintIndices]

theorem input_ddr_shape_contract (width pads : Nat) (hw : width = 2 * pads) :
    width / 2 = pads ∧ (List.range (width / 2)).length = pads := by
  subst width
  simp

theorem hdl_connectivity_contract :
    differentialOutputDelayGuard ∈ differentialOutputDeclaredGenerics ∧
    differentialOutputRegisterSink = differentialOutputDelaySource ∧
    differentialOutputDelaySink = differentialOutputBufferSource ∧
    gatewayBypassAssignment .input = ("gateway", "top_port") ∧
    gatewayBypassAssignment .output = ("top_port", "gateway") := source_hdl_connectivity

/-- Nonvacuous mask-level witnesses for every positive width and both directions.
Payload production is separately proved for every resolved trace configuration. -/
def sdrWitness (width : Nat) (direction : Direction) (arithmetic : Arithmetic) : Config :=
  { maskDefault with
    direction := direction, arithmetic := arithmetic,
    bitwidth := width, pinIndices := (List.range width).map Int.ofNat }

def ddrWitness (pads : Nat) (direction : Direction) : Config :=
  { maskDefault with
    direction := direction, arithmetic := .unsigned,
    bitwidth := 2 * (pads : Int), pinIndices := (List.range pads).map Int.ofNat,
    ddr := true, regIOB := true }

theorem positive_sdr_witness (n : Nat) (dir : Direction)
    (hd : dir = .input ∨ dir = .output) (a : Arithmetic) (ha : a ≠ .boolean) :
    diagnostics (sdrWitness n dir a) = [] ∧
    effectiveWidth (sdrWitness n dir a) = n := by
  rcases hd with rfl | rfl <;>
    simp [sdrWitness, diagnostics, directionDiagnostics, electricalDiagnostics,
      maskDefault, effectiveWidth, ha]

theorem positive_ddr_witness (n : Nat) (dir : Direction)
    (hd : dir = .input ∨ dir = .output) :
    diagnostics (ddrWitness n dir) = [] ∧
    padWidthTwice (ddrWitness n dir) = 2 * (n : Int) := by
  rcases hd with rfl | rfl <;>
    simp [ddrWitness, diagnostics, directionDiagnostics, electricalDiagnostics,
      maskDefault, effectiveWidth, padWidthTwice, padWidth]

theorem distinguishing_witnesses :
    electricalDiagnostics { maskDefault with ddr := true, regIOB := false } =
      [.ddrNeedsRegister, .ddrCardinality] ∧
    electricalDiagnostics { maskDefault with
      group := "custom", ddr := true, regIOB := false, pinIndices := [] } =
      [.ddrNeedsRegister, .ddrCardinality] ∧
    backend { maskDefault with pinIndices := [] } = .error .emptyPins :=
  ⟨by decide, by decide, rfl⟩

/-- Exact full simulation node/wire inventories; changing an internal or public
edge invalidates this theorem as well as the executable drawing theorems. -/
theorem source_graph_exact :
    inputGraph.nodes = [.simIn, .gatewayIn, .gpioIn] ∧
    inputGraph.wires = [(.simIn, .gatewayIn), (.gatewayIn, .gpioIn)] ∧
    outputGraph.nodes = [.gpioOut, .convert, .gatewayOut, .simOut] ∧
    outputGraph.wires = [(.gpioOut, .convert), (.convert, .gatewayOut), (.gatewayOut, .simOut)] := by
  decide

theorem backend_success_precheck (c : Config) (p : BackendPlan) (h : backend c = .ok p) :
    backendPrecheck c = none := by
  cases hc : backendPrecheck c with
  | none => rfl
  | some error => simp [backend, hc] at h

theorem invalid_ddr_width_rejected (c : Config) (hd : c.ddr = true)
    (hw : effectiveWidth c ≤ 0 ∨ effectiveWidth c % 2 ≠ 0) :
    backend c = .error .invalidDdrWidth := by
  simp [backend, backendPrecheck, hd, hw]

theorem accepted_ddr_width (c : Config) (p : BackendPlan)
    (h : backend c = .ok p) (hd : c.ddr = true) :
    0 < effectiveWidth c ∧ effectiveWidth c % 2 = 0 ∧
    2 * padWidth c = effectiveWidth c := by
  have hc := backend_success_precheck c p h
  have hw : ¬ (effectiveWidth c ≤ 0 ∨ effectiveWidth c % 2 ≠ 0) := by
    intro bad
    simp [backendPrecheck, hd, bad] at hc
  have hp : 0 < effectiveWidth c := by omega
  have he : effectiveWidth c % 2 = 0 := by omega
  refine ⟨hp, he, ?_⟩
  simp only [padWidth, hd, ↓reduceIte]
  omega

theorem boolean_ddr_rejected (c : Config) (hd : c.ddr = true)
    (ha : c.arithmetic = .boolean) : backend c = .error .invalidDdrWidth := by
  apply invalid_ddr_width_rejected c hd
  simp [effectiveWidth, ha]

theorem accepted_architecture_checks (c : Config) (p : BackendPlan)
    (h : backend c = .ok p) (hp : physical c = true)
    (hn : c.ioDelay = true ∨ (c.ddr = true ∧ c.direction = .output)) :
    ∃ arch, c.architecture = some arch ∧
      (c.ddr = true → c.direction = .output → c.regIOB = true → arch = .series7) ∧
      (c.ioDelay = true → arch ≠ .series7) ∧
      (c.ioDelay = true → arch = .ultrascalePlus → c.delayPinsCapable = true) := by
  have hc := backend_success_precheck c p h
  have hw : ¬ (c.ddr = true ∧ (effectiveWidth c ≤ 0 ∨ effectiveWidth c % 2 ≠ 0)) := by
    intro bad
    simp [backendPrecheck, bad] at hc
  simp only [backendPrecheck, ite_eq_right hw] at hc
  rw [ite_eq_left ⟨hp, hn⟩] at hc
  cases ha : c.architecture with
  | none => simp [ha] at hc
  | some arch =>
    refine ⟨arch, rfl, ?_, ?_, ?_⟩
    · intro hd ho hr
      by_cases hs : arch = .series7
      · exact hs
      · simp [ha, hd, ho, hr, hs] at hc
    · intro hi hs
      subst arch
      simp [ha, hi] at hc
    · intro hi hs
      subst arch
      cases hf : c.delayPinsCapable with
      | true => rfl
      | false =>
        by_cases hd : c.ddr = true ∧ c.direction = .output ∧ c.regIOB = true
        · simp [ha, hd.1, hd.2.1, hd.2.2] at hc
        · simp [ha, hi, hf, hd] at hc

theorem gateway_logical_width (c : Config) (p : BackendPlan)
    (h : backend c = .ok p) : p.gatewayWidth = publicWidth c := by
  cases hc : backendPrecheck c with
  | some error => simp [backend, hc] at h
  | none =>
    cases hm : chooseModule c with
    | none => simp [backend, hc, hm] at h
    | some moduleName =>
      cases hl : c.pinIndices with
      | nil => simp [backend, hc, hm, hl] at h
      | cons first rest =>
        simp [backend, hc, hm, hl] at h
        subst p
        exact width_contract c

theorem gateway_assignment_contract (c : Config) (hg : resolvedGroup c = "gateway") :
    (c.direction = .input → directGatewayAssignment c =
      some (gatewaySignal c, "top_port")) ∧
    (c.direction = .output → directGatewayAssignment c =
      some ("top_port", gatewaySignal c)) := by
  constructor <;> intro hd <;> simp [directGatewayAssignment, hg, hd]

theorem source_name_character_agreement (c : Char) : pythonNameChar c = matlabNameChar c := by
  by_cases ha : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)
  · have hbad : ¬ (c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat) := by omega
    simp [pythonNameChar, matlabNameChar, gatewayAlphanumeric, ha, hbad]
  · by_cases hu : c = '_'
    · simp [pythonNameChar, matlabNameChar, gatewayAlphanumeric, hu]
    · have hn : c.toNat ≠ 95 := by
        intro he
        exact hu (Char.toNat_inj.mp he)
      have hbad : c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat := by omega
      simp [pythonNameChar, matlabNameChar, gatewayAlphanumeric, ha, hbad]

theorem gateway_naming_contract (path : String) :
    gatewayName path = maskGatewayName path := by
  have hm : path.toList.map pythonNameChar = path.toList.map matlabNameChar :=
    List.map_congr_left (fun c _ => source_name_character_agreement c)
  simp [gatewayName, maskGatewayName, pythonCleanName, matlabClearName, hm]

theorem repeated_underscore_gateway_name :
    gatewayName "top///gpio__bank--" = "top_gpio_bank_gateway" ∧
    maskGatewayName "top///gpio__bank--" = "top_gpio_bank_gateway" := by decide

theorem termination_contract (c : Config) (value : String) :
    emittedTermination c = some value ↔
      constraintRoute c = .singlePads ∧ c.direction = .input ∧
      ∃ raw, c.termination = some raw ∧ raw.toUpper = value ∧ value ≠ "NONE" := by
  unfold emittedTermination
  split
  · rename_i h
    cases ht : c.termination with
    | none => simp
    | some raw =>
      simp only [Option.bind_some]
      split
      · simp_all
      · rename_i hn
        simp only [Option.some.injEq]
        constructor
        · intro he
          refine ⟨h.1, h.2, raw, rfl, he, ?_⟩
          simpa [← he] using hn
        · rintro ⟨_, _, valueRaw, he, heq, _⟩
          cases he
          exact heq
  · simp_all

theorem pull_selector_contract (c : Config) (name term : String)
    (h : emittedTermination c = some term) :
    emittedPull c name = some (term,
      if padWidth c = 1 then .scalarOrBitZero name else .busWildcard name) := by
  simp [emittedPull, h, pullSelector]

theorem absent_pull_for_none (c : Config) (h : c.termination = none) :
    emittedTermination c = none := by
  simp [emittedTermination, h]

theorem scalar_pull_selector (c : Config) (name : String) (hw : padWidth c = 1) :
    pullSelector c name = .scalarOrBitZero name := by simp [pullSelector, hw]

theorem vector_pull_selector (c : Config) (name : String) (hw : padWidth c ≠ 1) :
    pullSelector c name = .busWildcard name := by simp [pullSelector, hw]

theorem managed_single_lane_order (c : Config) (hw : effectiveWidth c ≤ 1) :
    managedPinOrder c = c.pinIndices.take 1 := by
  have h : ¬ 1 < effectiveWidth c := by omega
  simp [managedPinOrder, h]

theorem input_delay_shape_contract (width : Nat) (ddr : Bool) :
    inputDelayWidth width ddr = inputPadWidth width ddr ∧
    inputDelayIndices width ddr = List.range (inputPadWidth width ddr) ∧
    (∀ i, i ∈ inputDelayIndices width ddr ↔ i < inputPadWidth width ddr) := by
  cases ddr <;> simp [inputDelayWidth, inputPadWidth, inputDelayIndices]

theorem output_delay_guard_partition (ddr bypass useDelay : Bool) :
    (outputDelayGuard ddr bypass useDelay = true ↔
      physicalOutputGuard ddr bypass = true ∧ useDelay = true) ∧
    (outputNoDelayGuard ddr bypass useDelay = true ↔
      physicalOutputGuard ddr bypass = true ∧ useDelay = false) ∧
    ¬ (outputDelayGuard ddr bypass useDelay = true ∧
      outputNoDelayGuard ddr bypass useDelay = true) := by
  cases ddr <;> cases bypass <;> cases useDelay <;> decide

theorem unique_pad_driver (ddr bypass : Bool) : (padDrivers ddr bypass).length = 1 := by
  cases ddr <;> cases bypass <;> decide

theorem register_driver_exclusivity (ddr ultrascale regIOB bypass : Bool) :
    (registerDrivers ddr ultrascale regIOB bypass).length ≤ 1 := by
  cases ddr <;> cases ultrascale <;> cases regIOB <;> cases bypass <;> decide

theorem register_driver_completeness (ddr ultrascale regIOB bypass : Bool)
    (hp : physicalOutputGuard ddr bypass = true)
    (ha : ddr = true → ultrascale = true → regIOB = false) :
    (registerDrivers ddr ultrascale regIOB bypass).length = 1 := by
  cases ddr <;> cases ultrascale <;> cases regIOB <;> cases bypass <;>
    simp_all [physicalOutputGuard, registerDrivers]

theorem managed_sdr_isolation (useDelay regIOB : Bool) :
    outputDelayGuard false true useDelay = false ∧
    outputNoDelayGuard false true useDelay = false ∧
    physicalOutputGuard false true = false ∧
    padDrivers false true = [.managedBypass] ∧
    registerDrivers false false regIOB true = [] ∧
    outputDataGraph false false true useDelay =
      ⟨[.gatewayValue, .padP], [(.gatewayValue, .padP)]⟩ := by
  cases useDelay <;> cases regIOB <;> decide

/-- Each differential output buffer sees the registered sample through exactly
the selected delay/bypass path. Every node and edge in the modeled data cone
participates in the executable semantics, including both complementary outputs. -/
theorem output_data_connectivity (differential ddr bypass useDelay : Bool)
    (gateway registered : Bool) (delayTransfer : Bool → Bool) :
    let value := if !differential && !physicalOutputGuard ddr bypass then gateway
      else if useDelay then delayTransfer registered else registered
    executeOutputData (outputDataGraph differential ddr bypass useDelay)
        gateway registered delayTransfer .padP = some value ∧
    executeOutputData (outputDataGraph differential ddr bypass useDelay)
        gateway registered delayTransfer .padN =
      if differential then some (!value) else none := by
  cases differential <;> cases ddr <;> cases bypass <;> cases useDelay <;>
    simp [executeOutputData, outputDataGraph, physicalOutputGuard, hdlDataStep, hdlIncoming]

theorem differential_data_graph_exact (useDelay : Bool) :
    (outputDataGraph true false false useDelay).nodes =
      [.registerValue, .preDelay] ++ (if useDelay then [.delayCell] else []) ++
      [.postDelay, .padBuffer, .padP, .padN] ∧
    (outputDataGraph true false false useDelay).wires =
      [(.registerValue, .preDelay)] ++
      (if useDelay then [(.preDelay, .delayCell), (.delayCell, .postDelay)]
       else [(.preDelay, .postDelay)]) ++
      [(.postDelay, .padBuffer), (.padBuffer, .padP), (.padBuffer, .padN)] := by
  cases useDelay <;> decide

theorem disconnected_output_absent (differential ddr bypass useDelay : Bool)
    (gateway registered : Bool) (delayTransfer : Bool → Bool) :
    executeOutputData { outputDataGraph differential ddr bypass useDelay with wires := [] }
      gateway registered delayTransfer .padP = none := by
  cases differential <;> cases ddr <;> cases bypass <;> cases useDelay <;>
    simp [executeOutputData, outputDataGraph, physicalOutputGuard, hdlDataStep, hdlIncoming]

theorem fabric_edge_value (edge : OutputEdge) (evenSample oddSample : Bool)
    (state : FabricState) :
    fabricOutput (fabricStep edge evenSample oddSample state) =
      sampleOnEdge edge evenSample oddSample := by
  cases edge <;> cases state with
  | mk rise fall =>
    cases rise <;> cases fall <;> cases evenSample <;> cases oddSample <;> rfl

theorem fabric_inactive_phase (evenSample oddSample : Bool) (state : FabricState) :
    (fabricStep .rising evenSample oddSample state).fall = state.fall ∧
    (fabricStep .falling evenSample oddSample state).rise = state.rise := by
  exact ⟨rfl, rfl⟩

theorem fabric_run_contract (edges : Nat → OutputEdge) (samples : Nat → Bool × Bool)
    (t : Nat) :
    fabricOutput (fabricRun edges samples (t + 1)) =
      sampleOnEdge (edges t) (samples t).1 (samples t).2 := by
  simp [fabricRun, fabric_edge_value]

theorem fabric_startup (edges : Nat → OutputEdge) (samples : Nat → Bool × Bool) :
    fabricRun edges samples 0 = ⟨false, false⟩ ∧
    fabricOutput (fabricRun edges samples 0) = false := by
  exact ⟨rfl, rfl⟩

theorem gateway_binding_substitution (c : Config) (token : String) :
    gatewaySignal { c with gatewayBinding := some token } = token ∧
    gatewaySignal { c with gatewayBinding := none } = gatewayName c.gatewaySourcePath := by
  exact ⟨rfl, rfl⟩

theorem backend_success_plan (c : Config) (p : BackendPlan) (h : backend c = .ok p) :
    ∃ m first rest, chooseModule c = some m ∧ c.pinIndices = first :: rest ∧
      p = backendBody c m first (rest.getLastD first) := by
  cases hc : backendPrecheck c with
  | some error => simp [backend, hc] at h
  | none =>
    cases hm : chooseModule c with
    | none => simp [backend, hc, hm] at h
    | some m =>
      cases hl : c.pinIndices with
      | nil => simp [backend, hc, hm, hl] at h
      | cons first rest =>
        simp [backend, hc, hm, hl] at h
        exact ⟨m, first, rest, rfl, rfl, by simpa using h.symm⟩

theorem accepted_output_register_driver (c : Config) (p : BackendPlan)
    (h : backend c = .ok p) (hp : physical c = true) (ho : c.direction = .output) :
    (registerDrivers c.ddr (ultrascaleParameter c) c.regIOB (managed c)).length = 1 := by
  have hs := hp
  simp only [physical, Bool.and_eq_true, decide_eq_true_eq] at hs
  apply register_driver_completeness
  · simp [physicalOutputGuard, hs.2]
  · intro hd hu
    cases hr : c.regIOB with
    | false => rfl
    | true =>
      rcases accepted_architecture_checks c p h hp (Or.inr ⟨hd, ho⟩) with
        ⟨arch, ha, hreg, _⟩
      have ha7 := hreg hd ho hr
      simp [ultrascaleParameter, ha, ha7] at hu

theorem backend_primitive_parameters (c : Config) (p : BackendPlan)
    (h : backend c = .ok p) :
    p.simDevice = simDeviceParameter c ∧ p.ultrascale = ultrascaleParameter c ∧
    p.portBypass = portBypassParameter c ∧ p.gatewayNet = gatewaySignal c ∧
    p.gatewayCandidate = maskGatewayName c.gatewaySourcePath := by
  rcases backend_success_plan c p h with ⟨m, first, rest, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, gateway_naming_contract c.gatewaySourcePath⟩

/-- All successful resolved backend configurations have the repaired routing,
shape, naming, primitive-selection, and output-data contracts. Physical timing,
raw language conversion, global claim binding, and vendor cell semantics remain
explicit boundaries rather than hypotheses of an unqualified silicon theorem. -/
def RepairedBackendContract (c : Config) (p : BackendPlan) : Prop :=
  BackendContract c (.ok p) ∧
  p.gatewayCandidate = maskGatewayName c.gatewaySourcePath ∧
  p.gatewayNet = gatewaySignal c ∧ p.gatewayWidth = publicWidth c ∧
  (c.ddr = true → 0 < effectiveWidth c ∧ effectiveWidth c % 2 = 0 ∧
    2 * padWidth c = effectiveWidth c) ∧
  (physical c = true → c.direction = .output →
    (registerDrivers c.ddr (ultrascaleParameter c) c.regIOB (managed c)).length = 1) ∧
  (c.direction = .output → resolvedGroup c ≠ "gateway" → ∀ gateway registered delayTransfer,
    let value := if !differential c && !physicalOutputGuard c.ddr (managed c) then gateway
      else if c.ioDelay then delayTransfer registered else registered
    executeOutputData (outputDataCircuit c) gateway registered delayTransfer .padP = some value ∧
    executeOutputData (outputDataCircuit c) gateway registered delayTransfer .padN =
      if differential c then some (!value) else none)

theorem repaired_backend_contract (c : Config) (p : BackendPlan) (h : backend c = .ok p) :
    RepairedBackendContract c p := by
  have hb := backend_contract c
  rw [h] at hb
  have hp := backend_primitive_parameters c p h
  refine ⟨hb, hp.2.2.2.2, hp.2.2.2.1, gateway_logical_width c p h,
    accepted_ddr_width c p h, accepted_output_register_driver c p h, ?_⟩
  intro _ _ gateway registered delayTransfer
  exact output_data_connectivity (differential c) c.ddr (managed c) c.ioDelay
    gateway registered delayTransfer

theorem legal_backend_productive (c : Config) (m : HDLModule)
    (hp : backendPrecheck c = none) (hm : chooseModule c = some m)
    (hl : c.pinIndices ≠ []) : ∃ p, backend c = .ok p := by
  cases hh : c.pinIndices with
  | nil => exact False.elim (hl hh)
  | cons first rest =>
    exact ⟨backendBody c m first (rest.getLastD first), by simp [backend, hp, hm, hh]⟩

theorem positive_backend_sdr (n : Nat) :
    ∃ p, backend (sdrWitness (n + 1) .output .unsigned) = .ok p := by
  apply legal_backend_productive _ .singleOutput
  · simp [backendPrecheck, sdrWitness, maskDefault, effectiveWidth]
  · simp [chooseModule, sdrWitness, maskDefault, differential, differentialGroups, resolvedGroup]
  · simp [sdrWitness]

theorem positive_backend_ddr (n : Nat) :
    ∃ p, backend (ddrWitness (n + 1) .output) = .ok p := by
  apply legal_backend_productive _ .singleOutput
  · simp [backendPrecheck, ddrWitness, maskDefault, effectiveWidth]
    omega
  · simp [chooseModule, ddrWitness, maskDefault, differential, differentialGroups, resolvedGroup]
  · simp [ddrWitness]

theorem gateway_route_has_no_instance_parameters (c : Config)
    (hg : resolvedGroup c = "gateway") :
    simDeviceParameter c = none ∧ ultrascaleParameter c = false ∧
    portBypassParameter c = false := by
  simp [simDeviceParameter, ultrascaleParameter, portBypassParameter, hg]

theorem scalar_pull_command_contract (c : Config) (name term : String)
    (ht : emittedTermination c = some term) (hw : padWidth c = 1) :
    emittedPullCommand c name = some ("set_property PULLTYPE " ++ term ++ " " ++
      "[get_ports -quiet " ++ String.singleton '{' ++ name ++ " " ++ name ++ "[0]" ++
      String.singleton '}' ++ "]") := by
  simp [emittedPullCommand, emittedPull, ht, pullSelector, hw, renderSelector,
    String.append_assoc]
  rw [← String.append_assoc]
  rfl

theorem vector_pull_command_contract (c : Config) (name term : String)
    (ht : emittedTermination c = some term) (hw : padWidth c ≠ 1) :
    emittedPullCommand c name = some ("set_property PULLTYPE " ++ term ++ " " ++
      "[get_ports " ++ String.singleton '{' ++ name ++ "[*]" ++
      String.singleton '}' ++ "]") := by
  simp [emittedPullCommand, emittedPull, ht, pullSelector, hw, renderSelector,
    String.append_assoc]
  rw [← String.append_assoc]
  rfl

end Casper.Blocks.Gpio

namespace Casper.Blocks.Gpio
namespace Simulink
open Casper.Simulink

def inputs (w : Nat) (bp : Int) : Ports := single (signedTy w bp)

def outputs (f : Trace.Format) : Ports :=
  single (match f.arithmetic with
    | .boolean => flagTy
    | .signed => signedTy f.width f.binaryPoint
    | .unsigned => unsignedTy f.width f.binaryPoint)

def readPins {w : Nat} {bp : Int} (x : PortFrame (inputs w bp)) : Option Trace.Dyadic :=
  some ⟨(x.data ()).toInt, bp⟩

def frame (f : Trace.Format) (pulse : Nat → Bool) : Option Trace.Packet → PortFrame (outputs f)
  | some p => ⟨fun _ => BitVec.ofInt _ p.bits, pulse p.event⟩
  | none => ⟨fun _ => 0, false⟩

def block (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution) (w : Nat) (bp : Int) :
    SimulinkBlock (inputs w bp) (outputs f) :=
  ⟨fun x t => frame f (pulses x) (execute d f r (readPins ∘ x) t)⟩

theorem spec (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution) (w : Nat) (bp : Int) :
    Spec (block d f r w bp)
      (fun x t => frame f (pulses x) (Trace.streamSpec f r (readPins ∘ x) t)) := by
  intro x
  funext t
  exact congrArg (frame f (pulses x)) (family_contract d f r (readPins ∘ x) t)

theorem sync (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution) (w : Nat) (bp : Int) :
    SyncContract (block d f r w bp) r.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec d f r w bp x]
  funext t
  simp only [pulses, Trace.streamSpec, shift]
  split <;> rfl

end Simulink
end Casper.Blocks.Gpio
