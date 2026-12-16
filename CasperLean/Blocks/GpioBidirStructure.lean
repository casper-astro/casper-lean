import CasperLean.Blocks.GpioBidirConfig

/-!
Typed image of the catalog child system `system_260_263.xml`, its three
mask-controlled widths, and the Jasper/Verilog bidirectional GPIO wrapper.
The source checker binds these declarations to immutable snapshot bytes.
This is a represented circuit; no parsing/execution of Simulink or HDL occurs
inside Lean, and vendor primitives have explicitly modeled semantics elsewhere.
-/

namespace Casper.GpioBidir

inductive Node where
  | din
  | direction
  | reinterpretData
  | convertData
  | reinterpretDirection
  | convertDirection
  | gatewayData
  | gatewayDirection
  | gatewayReceive
  | dout
  deriving DecidableEq

inductive Primitive where
  | publicInput
  | reinterpret
  | unsignedConvert
  | booleanConvert
  | gatewayOut
  | gatewayIn
  | publicOutput
  deriving DecidableEq

def allNodes : List Node :=
  [.din, .direction, .reinterpretData, .convertData, .reinterpretDirection,
   .convertDirection, .gatewayData, .gatewayDirection, .gatewayReceive, .dout]

def primitive : Node → Primitive
  | .din | .direction => .publicInput
  | .reinterpretData | .reinterpretDirection => .reinterpret
  | .convertData => .unsignedConvert
  | .convertDirection => .booleanConvert
  | .gatewayData | .gatewayDirection => .gatewayOut
  | .gatewayReceive => .gatewayIn
  | .dout => .publicOutput

def driver : Node → Option Node
  | .din | .direction | .gatewayReceive => none
  | .reinterpretData => some .din
  | .convertData => some .reinterpretData
  | .reinterpretDirection => some .direction
  | .convertDirection => some .reinterpretDirection
  | .gatewayData => some .convertData
  | .gatewayDirection => some .convertDirection
  | .dout => some .gatewayReceive

def wireGraph : List (Node × Node) :=
  [(.din, .reinterpretData), (.reinterpretData, .convertData),
   (.convertData, .gatewayData), (.direction, .reinterpretDirection),
   (.reinterpretDirection, .convertDirection), (.convertDirection, .gatewayDirection),
   (.gatewayReceive, .dout)]

def nodeSID : Node → String
  | .din => "260:263:264"
  | .direction => "260:263:265"
  | .convertData => "260:263:266"
  | .reinterpretData => "260:263:267"
  | .reinterpretDirection => "260:263:268"
  | .convertDirection => "260:263:269"
  | .gatewayData => "260:263:270"
  | .gatewayReceive => "260:263:271"
  | .gatewayDirection => "260:263:272"
  | .dout => "260:263:273"

def sourceBlock : Primitive → String
  | .publicInput => "Inport"
  | .reinterpret => "hdlBasic/Reinterpret"
  | .unsignedConvert | .booleanConvert => "hdlBasic/Convert"
  | .gatewayOut => "hdlBasic/Gateway Out"
  | .gatewayIn => "hdlBasic/Gateway In"
  | .publicOutput => "Outport"

structure Circuit where
  width : Nat
  driver : Node → Option Node
  primitive : Node → Primitive
  dataLatency : Nat
  directionLatency : Nat
  receiveLatency : Nat
  dataUnsigned : Bool
  dataBinaryPoint : Nat
  dataWrap : Bool
  reinterpretBits : Bool
  globalDirection : Bool
  sampleEveryEdge : Bool
  hasReset : Bool
  hasEnablePort : Bool

def sourceCircuit (w : Nat) : Circuit where
  width := w
  driver := driver
  primitive := primitive
  dataLatency := 1
  directionLatency := 1
  receiveLatency := 1
  dataUnsigned := true
  dataBinaryPoint := 0
  dataWrap := true
  reinterpretBits := true
  globalDirection := true
  sampleEveryEdge := true
  hasReset := false
  hasEnablePort := false

/-- Widths after inherited input types have been resolved. -/
def nodeWidth (w inputWidth controlWidth : Nat) : Node → Nat
  | .din | .reinterpretData => inputWidth
  | .direction | .reinterpretDirection => controlWidth
  | .convertDirection | .gatewayDirection => 1
  | .convertData | .gatewayData | .gatewayReceive | .dout => w

structure ConvertParameters where
  width : Nat
  arithmetic : String
  binaryPoint : Nat
  quantization : String
  overflow : String
  latency : Nat
  enablePort : Bool
  pipeline : Bool
  deriving DecidableEq

def dataConvertParameters (w : Nat) : ConvertParameters :=
  ⟨w, "Unsigned", 0, "Truncate", "Wrap", 1, false, false⟩

def directionConvertParameters : ConvertParameters :=
  ⟨1, "Boolean", 0, "Truncate", "Wrap", 1, false, false⟩

/-- Saved dormant fixed-point fields do not determine the Boolean output type. -/
def directionDormantFixedPoint : Nat × Nat := (16, 14)

structure ReinterpretParameters where
  forceArithmetic : Bool
  arithmetic : String
  forceBinaryPoint : Bool
  binaryPoint : Nat
  deriving DecidableEq

def reinterpretParameters : ReinterpretParameters := ⟨true, "Unsigned", true, 0⟩

structure GatewayParameters where
  width : Nat
  arithmetic : String
  binaryPoint : Nat
  quantization : String
  overflow : String
  period : Nat
  simulationDefault : Nat
  hdlPort : Bool
  deriving DecidableEq

def receiveGatewayParameters (w : Nat) : GatewayParameters :=
  ⟨w, "Unsigned", 0, "Truncate", "Wrap", 1, 0, true⟩

inductive HdlDirection where
  | input | output | inout
  deriving DecidableEq

structure HdlBinding where
  port : String
  signal : String
  direction : HdlDirection
  width : Nat
  topLevelPort : Bool
  deriving DecidableEq

/-- Fullname still identifies the instance and external pad port. The captured
source path determines gateway candidates; successful callback results determine
actual fabric references independently of those candidates. -/
def hdlBindings (w : Nat) (fullname : String) (sourcePath : String := fullname)
    (bindings : GatewayBindings := noGatewayBindings) : List HdlBinding :=
  [⟨"clk", "user_clk", .input, 1, false⟩,
   ⟨"dio_buf", fullname ++ "_ext", .inout, w, true⟩,
   ⟨"din_i", gatewaySignal sourcePath bindings .data, .input, w, false⟩,
   ⟨"dout_o", gatewaySignal sourcePath bindings .receive, .output, w, false⟩,
   ⟨"in_not_out_i", gatewaySignal sourcePath bindings .direction, .input, 1, false⟩]

structure HdlArtifact where
  entity : String
  instanceName : String
  widthParameter : Int
  metadata : BackendMetadata
  ports : List HdlBinding
  deriving DecidableEq

def sourceHdlArtifact (c : Config) (fullname sourcePath : String)
    (bindings : GatewayBindings) : HdlArtifact :=
  ⟨"gpio_bidir", fullname, c.bitwidth, backendMetadata c,
    hdlBindings c.bitwidth.toNat fullname sourcePath bindings⟩

/-- Only successfully initialized blocks enter modify_top and gen_constraints.
widthParameter is the resolved integer passed through str to the WIDTH generic. -/
def backendHdl (c : Config) (fullname sourcePath : String) (bindings : GatewayBindings) :
    Except BackendError HdlArtifact :=
  match backendPlan c with
  | .error error => .error error
  | .ok _ => .ok (sourceHdlArtifact c fullname sourcePath bindings)

def iobufBindings : List (String × String) :=
  [("O", "dout_wire"), ("IO", "dio_buf"), ("I", "din_i"), ("T", "in_not_out_i")]

def receiveRegister : String × String := ("dout_o", "dout_wire")

def hdlDefaultWidth : Nat := 1

theorem circuit_parameters (w : Nat) :
    (sourceCircuit w).width = w ∧
    (sourceCircuit w).dataLatency = 1 ∧
    (sourceCircuit w).directionLatency = 1 ∧
    (sourceCircuit w).receiveLatency = 1 ∧
    (sourceCircuit w).dataUnsigned = true ∧
    (sourceCircuit w).dataBinaryPoint = 0 ∧
    (sourceCircuit w).dataWrap = true ∧
    (sourceCircuit w).reinterpretBits = true ∧
    (sourceCircuit w).globalDirection = true ∧
    (sourceCircuit w).sampleEveryEdge = true ∧
    (sourceCircuit w).hasReset = false ∧
    (sourceCircuit w).hasEnablePort = false := by
  simp [sourceCircuit]

theorem sourceCircuit_driver (w : Nat) (n : Node) :
    (sourceCircuit w).driver n = driver n := rfl

theorem sourceCircuit_primitive (w : Nat) (n : Node) :
    (sourceCircuit w).primitive n = primitive n := rfl

theorem nodes_exhaustive (n : Node) : n ∈ allNodes := by
  cases n <;> decide

theorem graph_counts : allNodes.length = 10 ∧ wireGraph.length = 7 := by
  decide

theorem graph_exact (src dst : Node) :
    (src, dst) ∈ wireGraph ↔ driver dst = some src := by
  cases src <;> cases dst <;> decide

theorem data_path :
    driver .reinterpretData = some .din ∧
    driver .convertData = some .reinterpretData ∧
    driver .gatewayData = some .convertData := by
  decide

theorem direction_path :
    driver .reinterpretDirection = some .direction ∧
    driver .convertDirection = some .reinterpretDirection ∧
    driver .gatewayDirection = some .convertDirection := by
  decide

theorem receive_path :
    driver .gatewayReceive = none ∧ driver .dout = some .gatewayReceive := by
  decide

theorem matched_outbound_latency (w : Nat) :
    (dataConvertParameters w).latency = directionConvertParameters.latency ∧
    (dataConvertParameters w).latency = 1 := by
  exact ⟨rfl, rfl⟩

theorem output_widths (w iw cw : Nat) :
    nodeWidth w iw cw .gatewayData = w ∧
    nodeWidth w iw cw .gatewayDirection = 1 ∧
    nodeWidth w iw cw .gatewayReceive = w ∧
    nodeWidth w iw cw .dout = w := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reinterpret_raw_type :
    reinterpretParameters.forceArithmetic = true ∧
    reinterpretParameters.arithmetic = "Unsigned" ∧
    reinterpretParameters.forceBinaryPoint = true ∧
    reinterpretParameters.binaryPoint = 0 := by
  decide

theorem data_conversion_mode (w : Nat) :
    dataConvertParameters w =
      ⟨w, "Unsigned", 0, "Truncate", "Wrap", 1, false, false⟩ := rfl

theorem boolean_active_width :
    directionConvertParameters.width = 1 ∧
    directionConvertParameters.arithmetic = "Boolean" ∧
    directionDormantFixedPoint = (16, 14) := by
  decide

theorem receive_gateway_type (w : Nat) :
    receiveGatewayParameters w = ⟨w, "Unsigned", 0, "Truncate", "Wrap", 1, 0, true⟩ := rfl

theorem hdl_boundary_widths (w : Nat) (name : String) :
    (hdlBindings w name).map HdlBinding.width = [1, w, w, w, 1] := rfl

theorem hdl_resolved_boundary_widths (w : Nat) (fullname sourcePath : String)
    (bindings : GatewayBindings) :
    (hdlBindings w fullname sourcePath bindings).map HdlBinding.width = [1, w, w, w, 1] ∧
    (hdlBindings w fullname sourcePath bindings).map HdlBinding.direction =
      [.input, .inout, .input, .output, .input] ∧
    (hdlBindings w fullname sourcePath bindings).map HdlBinding.topLevelPort =
      [false, true, false, false, false] := by
  exact ⟨rfl, rfl, rfl⟩

theorem hdl_resolved_gateway_wiring (w : Nat) (fullname sourcePath : String)
    (bindings : GatewayBindings) :
    (hdlBindings w fullname sourcePath bindings).map HdlBinding.signal =
      ["user_clk", fullname ++ "_ext", gatewaySignal sourcePath bindings .data,
        gatewaySignal sourcePath bindings .receive, gatewaySignal sourcePath bindings .direction] := rfl

theorem unregistered_hdl_matches_mask (w : Nat) (fullname sourcePath : String) :
    (hdlBindings w fullname sourcePath noGatewayBindings).map HdlBinding.signal =
      ["user_clk", fullname ++ "_ext", maskGatewayName sourcePath .data,
        maskGatewayName sourcePath .receive, maskGatewayName sourcePath .direction] := by
  rw [hdl_resolved_gateway_wiring]
  rw [unregistered_gateway_matches_mask, unregistered_gateway_matches_mask,
    unregistered_gateway_matches_mask]

/-- Wiring is parametric in all three successful registration results. No
candidate-equals-final-net assumption is needed. -/
theorem registered_hdl_preserves_references (w : Nat) (fullname sourcePath : String)
    (data receive direction : String) :
    (hdlBindings w fullname sourcePath ⟨some data, some receive, some direction⟩).map
      HdlBinding.signal = ["user_clk", fullname ++ "_ext", data, receive, direction] := rfl

theorem backend_hdl_acceptance_exact (c : Config) (fullname sourcePath : String)
    (bindings : GatewayBindings) :
    backendHdl c fullname sourcePath bindings =
      .ok (sourceHdlArtifact c fullname sourcePath bindings) ↔ Usable c := by
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [backendHdl, backendPlan, hn, Usable, hp]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendHdl, backendPlan, hn, Usable, hp, hl]

theorem backend_hdl_rejected (c : Config) (fullname sourcePath : String)
    (bindings : GatewayBindings) (error : BackendError)
    (h : backendPlan c = .error error) :
    backendHdl c fullname sourcePath bindings = .error error := by
  simp [backendHdl, h]

theorem iobuf_and_register_wiring :
    iobufBindings = [("O", "dout_wire"), ("IO", "dio_buf"),
      ("I", "din_i"), ("T", "in_not_out_i")] ∧
    receiveRegister = ("dout_o", "dout_wire") := by
  exact ⟨rfl, rfl⟩

theorem mask_and_hdl_defaults_differ :
    defaultConfig.bitwidth = 4 ∧ hdlDefaultWidth = 1 := by
  decide

end Casper.GpioBidir
