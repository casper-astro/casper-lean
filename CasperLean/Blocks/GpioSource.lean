import Std

/-! Resolved source planner for the exact GPIO mask, excluding gpio_bidir.
The MATLAB/Simulink API and vendor elaborator are not executed by this model.
Integer parameters retain negative and zero cases; warning dialogs are data.
-/
namespace Casper.Blocks.Gpio.Source

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def catalogEntry : String := "xps_library/IO/gpio"
def catalogSid : String := "260:262"
def maskParameterNames : List String :=
  ["io_group_params_forwarded", "io_group", "io_group_real", "io_group_custom",
   "io_dir", "arith_type", "bitwidth", "bin_pt", "bit_index", "sample_period",
   "use_single_ended", "use_ddr", "reg_iob", "reg_clk_phase", "termination",
   "use_iodelay"]

theorem exact_identity : catalogEntry = "xps_library/IO/gpio" ∧
    catalogSid = "260:262" ∧ maskParameterNames.length = 16 := by decide

inductive Direction where
  | input | output | unsupported (text : String)
  deriving DecidableEq

inductive Arithmetic where
  | boolean | unsigned | signed
  deriving DecidableEq

/-- Result of resolving the platform family/part metadata, before querying delay pins. -/
inductive Architecture where
  | series7 | ultrascale | ultrascalePlus
  deriving DecidableEq

structure Config where
  direction : Direction
  arithmetic : Arithmetic
  bitwidth : Int
  binPoint : Int
  pinIndices : List Int
  samplePeriod : String
  group : String
  customGroup : String
  singleEnded : Bool
  ddr : Bool
  regIOB : Bool
  clockPhase : Int
  termination : Option String
  ioDelay : Bool
  manageLEDs : Bool
  legacyGroup : String
  forwarded : Bool
  managedBank : String := "led"
  architecture : Option Architecture := some .series7
  delayPinsCapable : Bool := true
  gatewaySourcePath : String := "gpio"
  gatewayBinding : Option String := none
  deriving DecidableEq

def maskDefault : Config :=
  { direction := .output, arithmetic := .boolean, bitwidth := 1,
    binPoint := 0, pinIndices := [0], samplePeriod := "1", group := "gpio",
    customGroup := "0", singleEnded := false, ddr := false, regIOB := true,
    clockPhase := 0, termination := some "None", ioDelay := false,
    manageLEDs := false, legacyGroup := "ROACH:led", forwarded := false }

/-- UI callback, distinct from programmatic raw parameter assignment. -/
def ddrCallback (c : Config) (enabled : Bool) : Config :=
  { c with ddr := enabled, regIOB := if enabled then true else c.regIOB }

def effectiveWidth (c : Config) : Int :=
  if c.arithmetic = .boolean then 1 else c.bitwidth

def resolvedGroup (c : Config) : String :=
  if c.group = "custom" then c.customGroup else c.group

def differentialGroups : List String :=
  ["zdok0", "zdok1", "mdr", "qsh", "sync_in", "sync_out", "aux_clk_diff"]

def differential (c : Config) : Bool :=
  differentialGroups.contains (resolvedGroup c) && !c.singleEnded

def managed (c : Config) : Bool :=
  c.manageLEDs && decide (resolvedGroup c = c.managedBank) &&
    decide (c.direction = .output) && !differential c && !c.ddr

def physical (c : Config) : Bool :=
  decide (resolvedGroup c ≠ "gateway") && !managed c

/-- The repaired backend uses integer division, after its positive-even DDR check. -/
def padWidth (c : Config) : Int :=
  if c.ddr then effectiveWidth c / 2 else effectiveWidth c

def padWidthTwice (c : Config) : Int := 2 * padWidth c

inductive Diagnostic where
  | unsupportedDirection | ddrNeedsRegister | ddrCardinality | sdrCardinality
  deriving DecidableEq

def directionDiagnostics (c : Config) : List Diagnostic :=
  match c.direction with
  | .input | .output => []
  | .unsupported _ => [.unsupportedDirection]

/-- `io_group_real` is a popup without `Evaluate="off"` (unlike `io_group_custom`),
so the mask workspace binds its 1-based option index, a double, not its text. -/
def ioGroupRealOptions : List String :=
  ["led", "gpio", "sync_in", "sync_out", "zdok0", "zdok1", "aux_clk_diff", "custom"]

def ioGroupRealEvaluated : Bool := true

/-- MATLAB `strcmp` of a numeric popup index with a char row is always false. -/
def workspaceStrcmp (_index : Nat) (_text : String) : Bool := false

/-- `~strcmp(io_group_real, 'custom')` at `gpio_mask.m:87`: the guard always holds. -/
def maskCustomGuardHolds (index : Nat) : Bool := !workspaceStrcmp index "custom"

theorem custom_popup_index :
    ioGroupRealOptions.idxOf "custom" + 1 = 8 ∧ ioGroupRealEvaluated = true ∧
    maskCustomGuardHolds 8 = true := by decide

/-- No group test: the source guard is satisfied for every evaluated popup index. -/
def electricalDiagnostics (c : Config) : List Diagnostic :=
  if c.ddr then
    (if c.regIOB then [] else [.ddrNeedsRegister]) ++
    (if 2 * (c.pinIndices.length : Int) = effectiveWidth c then []
      else [.ddrCardinality])
  else if (c.pinIndices.length : Int) = effectiveWidth c then []
    else [.sdrCardinality]

def diagnostics (c : Config) : List Diagnostic :=
  directionDiagnostics c ++ electricalDiagnostics c

inductive Node where
  | simIn | gpioIn | gpioOut | simOut | convert | gatewayIn | gatewayOut
  deriving DecidableEq

structure Graph where
  nodes : List Node
  wires : List (Node × Node)
  publicInputs : List String
  publicOutputs : List String
  deriving DecidableEq

def inputGraph : Graph :=
  { nodes := [.simIn, .gatewayIn, .gpioIn],
    wires := [(.simIn, .gatewayIn), (.gatewayIn, .gpioIn)],
    publicInputs := ["sim_in"], publicOutputs := ["gpio_in"] }

def outputGraph : Graph :=
  { nodes := [.gpioOut, .convert, .gatewayOut, .simOut],
    wires := [(.gpioOut, .convert), (.convert, .gatewayOut), (.gatewayOut, .simOut)],
    publicInputs := ["gpio_out"], publicOutputs := ["sim_out"] }

def emptyGraph : Graph := ⟨[], [], [], []⟩

def graph (c : Config) : Graph :=
  match c.direction with
  | .input => inputGraph
  | .output => outputGraph
  | .unsupported _ => emptyGraph

structure PrimitiveArguments where
  arithmetic : Arithmetic
  width : Int
  binPoint : Int
  displayBoolean : Bool
  periodExpression : Option String
  deriving DecidableEq

/-- Only arguments actually set by gpio_mask, not invented vendor defaults. -/
def primitiveArguments (c : Config) : Option PrimitiveArguments :=
  match c.direction with
  | .unsupported _ => none
  | .input => some ⟨c.arithmetic, c.bitwidth, c.binPoint,
      decide (c.arithmetic = .boolean), some "sample_period"⟩
  | .output => some ⟨c.arithmetic, c.bitwidth, c.binPoint,
      decide (c.arithmetic = .boolean), none⟩

structure MaskResult where
  circuit : Graph
  arguments : Option PrimitiveArguments
  warnings : List Diagnostic
  retainedPorts : List String
  removedPorts : List String
  deriving DecidableEq

def selectedPorts (c : Config) : List String :=
  (graph c).publicInputs ++ (graph c).publicOutputs

/-- Normal completion of source helper calls. Existing ports are reused by name.
API exceptions are modeled separately by initializeMask; they need not roll back. -/
def normalInitialize (c : Config) (oldPorts : List String) : MaskResult :=
  { circuit := graph c, arguments := primitiveArguments c,
    warnings := diagnostics c,
    retainedPorts := oldPorts.filter (selectedPorts c |>.contains),
    removedPorts := oldPorts.filter (fun p => !(selectedPorts c).contains p) }

inductive RemovalOutcome where
  | success
  | callbackDelete (partialGraph : Graph)
  | otherException (identifier : String) (partialGraph : Graph)
  deriving DecidableEq

inductive InitializationResult where
  | completed (result : MaskResult)
  | returned (partialGraph : Graph)
  | rethrown (identifier : String) (partialGraph : Graph)
  deriving DecidableEq

def initializeMask (c : Config) (oldPorts : List String)
    (removal : RemovalOutcome) : InitializationResult :=
  match removal with
  | .success => .completed (normalInitialize c oldPorts)
  | .callbackDelete partialGraph => .returned partialGraph
  | .otherException id partialGraph => .rethrown id partialGraph

inductive HDLModule where
  | singleInput | singleOutput | differentialInput | differentialOutput
  deriving DecidableEq

def chooseModule (c : Config) : Option HDLModule :=
  match c.direction with
  | .input => some (if differential c then .differentialInput else .singleInput)
  | .output => some (if differential c then .differentialOutput else .singleOutput)
  | .unsupported _ => none

inductive TopRoute where
  | gatewayBypass
  | managedLEDs
  | differentialPads
  | singlePads
  deriving DecidableEq

def topRoute (c : Config) : TopRoute :=
  if resolvedGroup c = "gateway" then .gatewayBypass
  else if managed c then .managedLEDs
  else if differential c then .differentialPads else .singlePads

inductive ConstraintRoute where
  | none | differentialPads | singlePads
  deriving DecidableEq

/-- Both top-level generation and constraints use the same managed-LED predicate. -/
def constraintRoute (c : Config) : ConstraintRoute :=
  if resolvedGroup c = "gateway" ∨ managed c = true then .none
  else if differential c then .differentialPads else .singlePads

def constraintIndices (c : Config) : List Nat := List.range (padWidth c).toNat

def managedPinOrder (c : Config) : List Int :=
  if 1 < effectiveWidth c then
    c.pinIndices.reverse else c.pinIndices.take 1

def emittedTermination (c : Config) : Option String :=
  if constraintRoute c = .singlePads ∧ c.direction = .input then
    c.termination.bind fun raw =>
      let value := raw.toUpper
      if value = "NONE" then none else some value
  else none

/-- ASCII character test used by the Python gateway regular expression. -/
def gatewayAlphanumeric (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def pythonNameChar (c : Char) : Char := if gatewayAlphanumeric c then c else '_'

/-- Numeric tests transcribed from clear_name.m, including the preserved underscore. -/
def matlabNameChar (c : Char) : Char :=
  if c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
      (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat then '_'
  else c

/-- One underscore represents a maximal run. The state records the preceding output. -/
def collapseNameRuns : Bool → List Char → List Char
  | _, [] => []
  | previousUnderscore, c :: cs =>
    if c = '_' then
      if previousUnderscore then collapseNameRuns true cs
      else '_' :: collapseNameRuns true cs
    else c :: collapseNameRuns false cs

def trimNameUnderscores (chars : List Char) : List Char :=
  ((chars.dropWhile (fun c => c == '_')).reverse.dropWhile (fun c => c == '_')).reverse

/-- Total normal forms of successful name sanitization. Raw MATLAB empty-name
indexing failures and registration/collision callbacks remain external API results. -/
def pythonCleanName (path : String) : String :=
  String.ofList (trimNameUnderscores (collapseNameRuns false (path.toList.map pythonNameChar)))

def matlabClearName (path : String) : String :=
  String.ofList (trimNameUnderscores (collapseNameRuns false (path.toList.map matlabNameChar)))

def gatewayName (path : String) : String := pythonCleanName path ++ "_gateway"
def maskGatewayName (path : String) : String := matlabClearName path ++ "_gateway"

/-- A successful register_gateway callback can return a deferred claim token;
its later global binding is external. Wiring uses that exact result unchanged. -/
def gatewaySignal (c : Config) : String :=
  c.gatewayBinding.getD (gatewayName c.gatewaySourcePath)

inductive PortSelector where
  | scalarOrBitZero (portName : String)
  | busWildcard (portName : String)
  deriving DecidableEq

/-- The braces are tokens, so the wildcard cannot start nested Tcl substitution. -/
def renderSelector : PortSelector → String
  | .scalarOrBitZero name => "[get_ports -quiet " ++ String.singleton '{' ++
      name ++ " " ++ name ++ "[0]" ++ String.singleton '}' ++ "]"
  | .busWildcard name => "[get_ports " ++ String.singleton '{' ++
      name ++ "[*]" ++ String.singleton '}' ++ "]"

def pullSelector (c : Config) (name : String) : PortSelector :=
  if padWidth c = 1 then .scalarOrBitZero name else .busWildcard name

def emittedPull (c : Config) (name : String) : Option (String × PortSelector) :=
  (emittedTermination c).map fun term => (term, pullSelector c name)

def emittedPullCommand (c : Config) (name : String) : Option String :=
  (emittedPull c name).map fun item =>
    "set_property PULLTYPE " ++ item.1 ++ " " ++ renderSelector item.2

/-- Only the gateway route has a direct top-level assignment; its fabric bus
width is the logical width even when DDR would use half as many physical pads. -/
def directGatewayAssignment (c : Config) : Option (String × String) :=
  if resolvedGroup c = "gateway" then
    some (if c.direction = .input then (gatewaySignal c, "top_port")
      else ("top_port", gatewaySignal c))
  else none

/-- Optional primitive generics are emitted only on the instantiated route. -/
def simDeviceParameter (c : Config) : Option Architecture :=
  if resolvedGroup c ≠ "gateway" ∧ c.ioDelay = true ∧ managed c = false then
    c.architecture else none

def ultrascaleParameter (c : Config) : Bool :=
  decide (resolvedGroup c ≠ "gateway" ∧ c.ddr = true ∧ c.direction = .output ∧
    c.architecture ≠ some .series7)

def portBypassParameter (c : Config) : Bool :=
  decide (resolvedGroup c ≠ "gateway") && managed c

structure BackendPlan where
  hdlModule : HDLModule
  width : Int
  padWidthTwice : Int
  firstPin : Int
  lastPin : Int
  top : TopRoute
  constraints : ConstraintRoute
  constraintIndices : List Nat
  pinIndices : List Int
  managedPinOrder : List Int
  phase : Int
  regIOB : Bool
  ddr : Bool
  delayChild : Bool
  delayLoadBit : Nat
  delayResetBit : Nat
  delayValueBits : Nat
  termination : Option String
  gatewayCandidate : String
  gatewayNet : String
  gatewayWidth : Int
  directAssignment : Option (String × String)
  simDevice : Option Architecture
  ultrascale : Bool
  portBypass : Bool
  deriving DecidableEq

inductive BackendError where
  | invalidDdrWidth | unknownArchitecture | ultrascaleDdrIOB
  | series7Delay | pinWithoutDelay | unsupportedDirection | emptyPins
  deriving DecidableEq

/-- Ordered initialize checks, after external Python integer/list parsing.
`none` architecture records an unrecognized family/part; `delayPinsCapable` is
resolved from the UltraScale+ package-pin query, not an assumed output contract. -/
def backendPrecheck (c : Config) : Option BackendError :=
  if c.ddr = true ∧ (effectiveWidth c ≤ 0 ∨ effectiveWidth c % 2 ≠ 0) then
    some .invalidDdrWidth
  else if physical c = true ∧ (c.ioDelay = true ∨ (c.ddr = true ∧ c.direction = .output)) then
    match c.architecture with
    | none => some .unknownArchitecture
    | some arch =>
      if c.ddr = true ∧ c.direction = .output ∧ arch ≠ .series7 ∧ c.regIOB = true then
        some .ultrascaleDdrIOB
      else if c.ioDelay = true ∧ arch = .series7 then some .series7Delay
      else if c.ioDelay = true ∧ arch = .ultrascalePlus ∧ c.delayPinsCapable = false then
        some .pinWithoutDelay
      else none
  else none

def backendBody (c : Config) (m : HDLModule) (first last : Int) : BackendPlan :=
  { hdlModule := m, width := effectiveWidth c, padWidthTwice := padWidthTwice c,
    firstPin := first, lastPin := last, top := topRoute c,
    constraints := constraintRoute c, constraintIndices := constraintIndices c,
    pinIndices := c.pinIndices, managedPinOrder := managedPinOrder c,
    phase := c.clockPhase, regIOB := c.regIOB,
    ddr := c.ddr, delayChild := c.ioDelay, delayLoadBit := 24,
    delayResetBit := 16, delayValueBits := 9, termination := emittedTermination c,
    gatewayCandidate := gatewayName c.gatewaySourcePath,
    gatewayNet := gatewaySignal c, gatewayWidth := effectiveWidth c,
    directAssignment := directGatewayAssignment c,
    simDevice := simDeviceParameter c, ultrascale := ultrascaleParameter c,
    portBypass := portBypassParameter c }

/-- Integer and list inputs have already passed Python parsing. -/
def backend (c : Config) : Except BackendError BackendPlan :=
  match backendPrecheck c with
  | some error => .error error
  | none =>
    match chooseModule c with
    | none => .error .unsupportedDirection
    | some m =>
      match c.pinIndices with
      | [] => .error .emptyPins
      | first :: rest => .ok (backendBody c m first (rest.getLastD first))

inductive ClockSource where
  | clock | clock90 | inverseClock | inverseClock90
  deriving DecidableEq

def phaseClock (phase : Int) : Option ClockSource :=
  if phase = 0 then some .clock
  else if phase = 90 then some .clock90
  else if phase = 180 then some .inverseClock
  else if phase = 270 then some .inverseClock90 else none

/-- Static HDL endpoints: the optional delay or its bypass connects registers to pads. -/
def differentialOutputDeclaredGenerics : List String :=
  ["CLK_PHASE", "WIDTH", "DDR", "REG_IOB", "USE_DELAY", "ULTRASCALE", "SIM_DEVICE"]
def differentialOutputDelayGuard : String := "USE_DELAY"
def differentialOutputRegisterSink : String := "io_pad_delay"
def differentialOutputDelaySource : String := "io_pad_delay"
def differentialOutputDelaySink : String := "io_pad"
def differentialOutputBufferSource : String := "io_pad"

/-- Ordered pairs are assignment target, source, as in top.assign_signal. -/
def gatewayBypassAssignment (direction : Direction) : String × String :=
  if direction = .input then ("gateway", "top_port") else ("top_port", "gateway")

theorem default_configuration : maskDefault.direction = .output ∧
    maskDefault.arithmetic = .boolean ∧ effectiveWidth maskDefault = 1 ∧
    diagnostics maskDefault = [] := by decide

theorem source_hdl_connectivity :
    differentialOutputDelayGuard ∈ differentialOutputDeclaredGenerics ∧
    differentialOutputRegisterSink = differentialOutputDelaySource ∧
    differentialOutputDelaySink = differentialOutputBufferSource ∧
    gatewayBypassAssignment .input = ("gateway", "top_port") ∧
    gatewayBypassAssignment .output = ("top_port", "gateway") := by decide

/-- Input HDL declares both its physical bus and its optional delay loop at the
physical pad width. The factor is the VHDL DDR+1 expression. -/
def inputDelayWidth (width : Nat) (ddr : Bool) : Nat :=
  width / ((if ddr then 1 else 0) + 1)

def inputPadWidth (width : Nat) (ddr : Bool) : Nat :=
  if ddr then width / 2 else width

def inputDelayIndices (width : Nat) (ddr : Bool) : List Nat :=
  List.range (inputDelayWidth width ddr)

/-- Generate guards in gpio_simulink2ext. Differential output has no managed bypass. -/
def physicalOutputGuard (ddr bypass : Bool) : Bool := ddr || !bypass

def outputDelayGuard (ddr bypass useDelay : Bool) : Bool :=
  useDelay && !( !ddr && bypass )

def outputNoDelayGuard (ddr bypass useDelay : Bool) : Bool :=
  !useDelay && !( !ddr && bypass )

inductive RegisterDriver where
  | sdr | iobDdr | fabricDdr
  deriving DecidableEq

def registerDrivers (ddr ultrascale regIOB bypass : Bool) : List RegisterDriver :=
  (if ddr && !ultrascale && regIOB then [.iobDdr] else []) ++
  (if ddr && !regIOB then [.fabricDdr] else []) ++
  (if !ddr && !bypass then [.sdr] else [])

inductive PadDriver where
  | physicalBuffer | managedBypass
  deriving DecidableEq

def padDrivers (ddr bypass : Bool) : List PadDriver :=
  (if physicalOutputGuard ddr bypass then [.physicalBuffer] else []) ++
  (if !ddr && bypass then [.managedBypass] else [])

/-- Full per-lane output data cone, after the selected register primitive has
produced its edge sample. Analog delays and vendor cells are explicit primitive
parameters of the interpreter; no voltage/timing refinement is asserted. -/
inductive HdlDataNode where
  | gatewayValue | registerValue | preDelay | delayCell | postDelay | padBuffer | padP | padN
  deriving DecidableEq

structure HdlDataGraph where
  nodes : List HdlDataNode
  wires : List (HdlDataNode × HdlDataNode)
  deriving DecidableEq

def outputDataGraph (differential ddr bypass useDelay : Bool) : HdlDataGraph :=
  if !differential && !physicalOutputGuard ddr bypass then
    ⟨[.gatewayValue, .padP], [(.gatewayValue, .padP)]⟩
  else
    ⟨[.registerValue, .preDelay] ++ (if useDelay then [.delayCell] else []) ++
        [.postDelay, .padBuffer, .padP] ++ (if differential then [.padN] else []),
      [(.registerValue, .preDelay)] ++
        (if useDelay then [(.preDelay, .delayCell), (.delayCell, .postDelay)]
         else [(.preDelay, .postDelay)]) ++
        [(.postDelay, .padBuffer), (.padBuffer, .padP)] ++
        (if differential then [(.padBuffer, .padN)] else [])⟩

/-- Output-only data circuit, used by the repaired backend contract only for output direction. -/
def outputDataCircuit (c : Config) : HdlDataGraph :=
  outputDataGraph (differential c) c.ddr (managed c) c.ioDelay

abbrev HdlDataState := HdlDataNode → Option Bool

def hdlIncoming (g : HdlDataGraph) (state : HdlDataState) (node : HdlDataNode) : Option Bool :=
  ((g.wires.find? (fun edge => edge.2 == node)).map Prod.fst).bind state

def hdlDataStep (g : HdlDataGraph) (gateway registered : Bool) (delayTransfer : Bool → Bool)
    (state : HdlDataState) (node : HdlDataNode) : HdlDataState :=
  fun n => if n = node then
    match node with
    | .gatewayValue => some gateway
    | .registerValue => some registered
    | .delayCell => (hdlIncoming g state node).map delayTransfer
    | .padN => (hdlIncoming g state node).map Bool.not
    | _ => hdlIncoming g state node
  else state n

def executeOutputData (g : HdlDataGraph) (gateway registered : Bool)
    (delayTransfer : Bool → Bool) : HdlDataState :=
  g.nodes.foldl (hdlDataStep g gateway registered delayTransfer) (fun _ => none)

inductive OutputEdge where
  | rising | falling
  deriving DecidableEq

structure FabricState where
  rise : Bool
  fall : Bool
  deriving DecidableEq

/-- Binary semantics of the repaired fabric XOR DDR branch. The opposite phase
is old state, matching VHDL signal assignments; metavalue handling is external. -/
def fabricStep (edge : OutputEdge) (evenSample oddSample : Bool) (state : FabricState) : FabricState :=
  match edge with
  | .rising => ⟨evenSample ^^ state.fall, state.fall⟩
  | .falling => ⟨state.rise, oddSample ^^ state.rise⟩

def fabricOutput (state : FabricState) : Bool := state.rise ^^ state.fall

def sampleOnEdge (edge : OutputEdge) (evenSample oddSample : Bool) : Bool :=
  match edge with
  | .rising => evenSample
  | .falling => oddSample

def fabricRun (edges : Nat → OutputEdge) (samples : Nat → Bool × Bool) : Nat → FabricState
  | 0 => ⟨false, false⟩
  | t + 1 => fabricStep (edges t) (samples t).1 (samples t).2 (fabricRun edges samples t)

end Casper.Blocks.Gpio.Source
