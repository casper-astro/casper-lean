import CasperLean.Blocks.DblBufferModel
import CasperLean.Blocks.DblBufferConfig

/-!
# Source graph and primitive composition for `dbl_buffer`

This graph reifies SID 2 and its 25 wires from the pinned SLX extracts. The
source checker establishes the external snapshot identity. The kernel checks
the properties of this reified graph and its family-local primitive interpreter;
it does not parse SLX, execute MATLAB/Xilinx code, or prove a `Netlist.run` bridge.
The graph evaluator below follows its port wires, then relates its individual
one-clock front-end children and RAM pipelines to `DblBuffer.run`.
-/

namespace Casper.DblBuffer

universe u

inductive SourceNodeId where
  | rwMode | wrAddr | rdAddr | din | we
  | delayBank1 | delayBank0 | delayMode
  | writeEnable1 | address1 | writeEnable0 | address0 | outputMux
  | bank0 | bank1 | zero | dout
  deriving DecidableEq, Repr

inductive SourceKind where
  | input | output | delay | mux | ram | constant
  deriving DecidableEq, Repr

inductive SourceLatency where
  | fixed (cycles : Nat)
  | parameter
  | parameterPlusOne
  deriving DecidableEq, Repr

def SourceLatency.eval (latency : Nat) : SourceLatency → Nat
  | .fixed n => n
  | .parameter => latency
  | .parameterPlusOne => latency + 1

structure SourceNode where
  sid : String
  name : String
  kind : SourceKind
  inputs : Nat
  outputs : Nat
  latency : SourceLatency
  parameters : List (String × String)
  deriving DecidableEq, Repr

def sourceMuxParameters : List (String × String) :=
  [("inputs", "2"), ("en", "off"), ("latency", "1"), ("precision", "Full")]

def sourceRamParameters : List (String × String) :=
  [("depth", "depth"), ("initVector", "0"), ("distributed_mem", "Block RAM"),
   ("write_mode", "Read Before Write"), ("rst", "off"), ("init_reg", "0"),
   ("en", "off"), ("optimize_latency", "off"), ("latency", "csp_latency")]

/-- Exact node identity and active settings. Inactive GUI precision is documentary. -/
def sourceNode : SourceNodeId → SourceNode
  | .rwMode => ⟨"2:1", "rw_mode", .input, 0, 1, .fixed 0, [("Port", "1")]⟩
  | .wrAddr => ⟨"2:2", "wr_addr", .input, 0, 1, .fixed 0, [("Port", "2")]⟩
  | .rdAddr => ⟨"2:3", "rd_addr", .input, 0, 1, .fixed 0, [("Port", "3")]⟩
  | .din => ⟨"2:4", "din1", .input, 0, 1, .fixed 0, [("Port", "4")]⟩
  | .we => ⟨"2:5", "we", .input, 0, 1, .fixed 0, [("Port", "5")]⟩
  | .delayBank1 => ⟨"2:22", "Delay", .delay, 1, 1, .fixed 1,
      [("latency", "1"), ("en", "off"), ("rst", "off"), ("reg_retiming", "off")]⟩
  | .delayBank0 => ⟨"2:23", "Delay1", .delay, 1, 1, .fixed 1,
      [("latency", "1"), ("en", "off"), ("rst", "off"), ("reg_retiming", "off")]⟩
  | .delayMode => ⟨"2:24", "Delay2", .delay, 1, 1, .parameterPlusOne,
      [("latency", "csp_latency+1"), ("en", "off"), ("rst", "off"),
       ("reg_retiming", "off")]⟩
  | .writeEnable1 => ⟨"2:18", "Mux1", .mux, 3, 1, .fixed 1, sourceMuxParameters⟩
  | .address1 => ⟨"2:19", "Mux2", .mux, 3, 1, .fixed 1, sourceMuxParameters⟩
  | .writeEnable0 => ⟨"2:20", "Mux3", .mux, 3, 1, .fixed 1, sourceMuxParameters⟩
  | .address0 => ⟨"2:21", "Mux4", .mux, 3, 1, .fixed 1, sourceMuxParameters⟩
  | .outputMux => ⟨"2:26", "Mux5", .mux, 3, 1, .fixed 1, sourceMuxParameters⟩
  | .bank0 => ⟨"2:27", "bram0", .ram, 3, 1, .parameter, sourceRamParameters⟩
  | .bank1 => ⟨"2:28", "bram1", .ram, 3, 1, .parameter, sourceRamParameters⟩
  | .zero => ⟨"2:25", "zero", .constant, 0, 1, .fixed 0,
      [("const", "0"), ("arith_type", "Boolean"), ("explicit_period", "on"), ("period", "1")]⟩
  | .dout => ⟨"2:17", "dout", .output, 1, 0, .fixed 0, [("Port", "1")]⟩

def sourceBlockPath : SourceKind → Option String
  | .input | .output => none
  | .delay => some "xbsIndex_r4/Delay"
  | .mux => some "xbsIndex_r4/Mux"
  | .ram => some "xbsIndex_r4/Single Port RAM"
  | .constant => some "xbsIndex_r4/Constant"

/-- The order of block declarations in `system_2.xml`, not a sorted reconstruction. -/
def sourceOrder : List SourceNodeId :=
  [.rwMode, .wrAddr, .rdAddr, .din, .we, .delayBank1, .delayBank0, .delayMode,
   .writeEnable1, .address1, .writeEnable0, .address0, .outputMux,
   .bank0, .bank1, .zero, .dout]

def sourceNodes : List SourceNode := sourceOrder.map sourceNode

structure SourcePort where
  node : SourceNodeId
  port : Nat
  deriving DecidableEq, Repr

structure SourceWire where
  source : SourcePort
  destination : SourcePort
  deriving DecidableEq, Repr

def sourceWire (src dst : SourceNodeId) (port : Nat) : SourceWire :=
  ⟨⟨src, 1⟩, ⟨dst, port⟩⟩

/-- All flattened SLX wires, including branch destinations, in document order. -/
def sourceWires : List SourceWire :=
  [sourceWire .zero .writeEnable0 3, sourceWire .zero .writeEnable1 2,
   sourceWire .we .writeEnable0 2, sourceWire .we .writeEnable1 3,
   sourceWire .writeEnable0 .bank0 3, sourceWire .writeEnable1 .bank1 3,
   sourceWire .outputMux .dout 1, sourceWire .delayMode .outputMux 1,
   sourceWire .din .delayBank0 1, sourceWire .din .delayBank1 1,
   sourceWire .bank0 .outputMux 3, sourceWire .bank1 .outputMux 2,
   sourceWire .rdAddr .address0 3, sourceWire .rdAddr .address1 2,
   sourceWire .wrAddr .address0 2, sourceWire .wrAddr .address1 3,
   sourceWire .rwMode .delayMode 1, sourceWire .rwMode .address0 1,
   sourceWire .rwMode .writeEnable0 1, sourceWire .rwMode .address1 1,
   sourceWire .rwMode .writeEnable1 1, sourceWire .delayBank1 .bank1 2,
   sourceWire .address1 .bank1 1, sourceWire .delayBank0 .bank0 2,
   sourceWire .address0 .bank0 1]

def sourceDriver (node : SourceNodeId) (port : Nat) : Option SourcePort :=
  (sourceWires.find? (fun wire => decide (wire.destination = ⟨node, port⟩))).map
    SourceWire.source

theorem source_node_count : sourceNodes.length = 17 := rfl

theorem source_wire_count : sourceWires.length = 25 := rfl

theorem source_nodes_unique : sourceOrder.Nodup := by decide

theorem source_nodes_exhaustive (node : SourceNodeId) : node ∈ sourceOrder := by
  cases node <;> decide

theorem source_sids_unique : (sourceNodes.map SourceNode.sid).Nodup := by decide

/-- Every input endpoint has exactly one wire, so `find?` cannot hide another driver. -/
theorem source_destinations_unique :
    (sourceWires.map SourceWire.destination).Nodup := by decide

theorem source_ports_valid : sourceWires.all (fun wire =>
    decide (1 ≤ wire.source.port ∧ wire.source.port ≤ (sourceNode wire.source.node).outputs ∧
      1 ≤ wire.destination.port ∧
      wire.destination.port ≤ (sourceNode wire.destination.node).inputs)) = true := by
  decide

/-- No input port of any source node is left without a driver. -/
theorem source_inputs_connected (node : SourceNodeId) :
    ((List.range (sourceNode node).inputs).all fun p =>
      (sourceDriver node (p + 1)).isSome) = true := by
  cases node <;> decide

theorem source_public_interface :
    sourceOrder.filter (fun n => decide ((sourceNode n).kind = .input)) =
      [.rwMode, .wrAddr, .rdAddr, .din, .we] ∧
    sourceOrder.filter (fun n => decide ((sourceNode n).kind = .output)) = [.dout] := by
  decide

def sourceLatencyAt (latency : Nat) (node : SourceNodeId) : Nat :=
  (sourceNode node).latency.eval latency

def sourceRamNode (bank : Bool) : SourceNodeId := if bank then .bank1 else .bank0

/-- RAM child inputs are resolved from the wire table, not assumed by bank name. -/
def sourceAddressMux (bank : Bool) : SourceNodeId :=
  ((sourceDriver (sourceRamNode bank) 1).map SourcePort.node).getD .zero

def sourceDataDelay (bank : Bool) : SourceNodeId :=
  ((sourceDriver (sourceRamNode bank) 2).map SourcePort.node).getD .zero

def sourceWriteMux (bank : Bool) : SourceNodeId :=
  ((sourceDriver (sourceRamNode bank) 3).map SourcePort.node).getD .zero

theorem source_ram_input_drivers (bank : Bool) :
    sourceDriver (sourceRamNode bank) 1 = some ⟨sourceAddressMux bank, 1⟩ ∧
    sourceDriver (sourceRamNode bank) 2 = some ⟨sourceDataDelay bank, 1⟩ ∧
    sourceDriver (sourceRamNode bank) 3 = some ⟨sourceWriteMux bank, 1⟩ := by
  cases bank <;> decide

theorem source_address_latency (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceAddressMux bank) = 1 := by cases bank <;> rfl

theorem source_write_latency (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceWriteMux bank) = 1 := by cases bank <;> rfl

theorem source_data_latency (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceDataDelay bank) = 1 := by cases bank <;> rfl

theorem source_ram_latency (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceRamNode bank) = latency := by cases bank <;> rfl

theorem source_ram_configuration (bank : Bool) :
    (sourceNode (sourceRamNode bank)).parameters = sourceRamParameters ∧
    sourceBlockPath (sourceNode (sourceRamNode bank)).kind =
      some "xbsIndex_r4/Single Port RAM" := by
  cases bank <;> constructor <;> rfl

/-- The six front-end registers align for all resolved RAM latencies. -/
theorem source_front_alignment (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceAddressMux bank) =
      sourceLatencyAt latency (sourceWriteMux bank) ∧
    sourceLatencyAt latency (sourceWriteMux bank) =
      sourceLatencyAt latency (sourceDataDelay bank) := by
  simp only [source_address_latency, source_write_latency, source_data_latency, and_self]

theorem source_mode_alignment (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency .delayMode =
      sourceLatencyAt latency (sourceAddressMux bank) +
        sourceLatencyAt latency (sourceRamNode bank) := by
  simp only [source_address_latency, source_ram_latency]
  change latency + 1 = 1 + latency
  omega

theorem source_total_read_latency (latency : Nat) (bank : Bool) :
    sourceLatencyAt latency (sourceAddressMux bank) +
      sourceLatencyAt latency (sourceRamNode bank) +
        sourceLatencyAt latency .outputMux = latency + 2 := by
  simp only [source_address_latency, source_ram_latency]
  change 1 + latency + 1 = latency + 2
  omega

/-- Read the exact source wire and then the selected source node's output. -/
def readSourcePort (values : SourceNodeId → Option α) (node : SourceNodeId)
    (port : Nat) : Option α :=
  match sourceDriver node port with
  | none => none
  | some source => if source.port = 1 then values source.node else none

def sourceControls (i : Input depth α) : SourceNodeId → Option Bool
  | .rwMode => some i.rwMode
  | .we => some i.we
  | .zero => some false
  | _ => none

def sourceAddresses (i : Input depth α) : SourceNodeId → Option (Fin depth)
  | .wrAddr => some i.wrAddr
  | .rdAddr => some i.rdAddr
  | _ => none

def sourcePayload (i : Input depth α) : SourceNodeId → Option α
  | .din => some i.din
  | _ => none

/-- Combinational Full-precision mux driven through the graph, before its delay. -/
def evalSourceMux (node : SourceNodeId) (controls : SourceNodeId → Option Bool)
    (values : SourceNodeId → Option α) : Option α := do
  let select ← readSourcePort controls node 1
  let d0 ← readSourcePort values node 2
  let d1 ← readSourcePort values node 3
  pure (mux select d0 d1)

theorem source_address_routing (bank : Bool) (i : Input depth α) :
    evalSourceMux (sourceAddressMux bank) (sourceControls i) (sourceAddresses i) =
      some (bankAddress bank i) := by
  cases bank <;> rfl

theorem source_write_routing (bank : Bool) (i : Input depth α) :
    evalSourceMux (sourceWriteMux bank) (sourceControls i) (sourceControls i) =
      some (bankWriteEnable bank i) := by
  cases bank <;> rfl

theorem source_data_routing (bank : Bool) (i : Input depth α) :
    readSourcePort (sourcePayload i) (sourceDataDelay bank) 1 = some i.din := by
  cases bank <;> rfl

theorem source_mode_routing (i : Input depth α) :
    readSourcePort (sourceControls i) .delayMode 1 = some i.rwMode := rfl

def sourceOutputControl (mode : Bool) : SourceNodeId → Option Bool
  | .delayMode => some mode
  | _ => none

def sourceOutputValues (bank0 bank1 : α) : SourceNodeId → Option α
  | .bank0 => some bank0
  | .bank1 => some bank1
  | _ => none

theorem source_output_routing (mode : Bool) (bank0 bank1 : α) :
    evalSourceMux .outputMux (sourceOutputControl mode) (sourceOutputValues bank0 bank1) =
      some (mux mode bank1 bank0) := rfl

/-- Individual address/data/WE primitive paths for either RAM. -/
def sourceFrontend (latency : Nat) (bank : Bool) (input : Nat → Input depth α)
    (clock : Nat) : Option (Fin depth × α × Bool) := do
  let address ← delay (sourceLatencyAt latency (sourceAddressMux bank))
    (fun n => evalSourceMux (sourceAddressMux bank) (sourceControls (input n))
      (sourceAddresses (input n))) clock
  let data ← delay (sourceLatencyAt latency (sourceDataDelay bank))
    (fun n => readSourcePort (sourcePayload (input n)) (sourceDataDelay bank) 1) clock
  let we ← delay (sourceLatencyAt latency (sourceWriteMux bank))
    (fun n => evalSourceMux (sourceWriteMux bank) (sourceControls (input n))
      (sourceControls (input n))) clock
  pure (address, data, we)

/-- The model's grouped front-end is the six individual, wired source children. -/
theorem source_frontend_composition (latency : Nat) (bank : Bool)
    (input : Nat → Input depth α) (clock : Nat) :
    sourceFrontend latency bank input clock =
      (front input clock).map (fun event =>
        (bankAddress bank event.2, event.2.din, bankWriteEnable bank event.2)) := by
  unfold sourceFrontend
  simp only [source_address_latency, source_data_latency, source_write_latency,
    source_address_routing, source_data_routing, source_write_routing]
  by_cases h : clock < 1 <;> simp [front, delay, h]

/-- Execute one RAM using the three separately evaluated source input paths. -/
def sourceBankStep (latency : Nat) (s : State depth α) (bank : Bool)
    (input : Nat → Input depth α) (clock : Nat) : Memory depth α :=
  match sourceFrontend latency bank input clock with
  | none => s bank
  | some (address, data, we) =>
    ramWrite (s bank) address ⟨data, some (clock - 1)⟩ we

theorem source_bank_step_model (latency : Nat) (s : State depth α) (bank : Bool)
    (input : Nat → Input depth α) (clock : Nat) :
    sourceBankStep latency s bank input clock =
      match front input clock with
      | none => s bank
      | some (event, i) => commit s event i bank := by
  unfold sourceBankStep
  rw [source_frontend_composition]
  by_cases h : clock < 1 <;> simp [front, delay, h, commit]

def sourceMemoryAt (zero : α) (latency : Nat) (input : Nat → Input depth α) :
    Nat → State depth α
  | 0 => initial zero
  | n + 1 => fun bank => sourceBankStep latency (sourceMemoryAt zero latency input n)
      bank input n

/-- Unbounded state equivalence: no assumed child or step contract. -/
theorem source_memory_model (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) : sourceMemoryAt zero latency input clock = memoryAt zero input clock := by
  induction clock with
  | zero => rfl
  | succ n ih =>
    funext bank
    simp only [sourceMemoryAt, ih, source_bank_step_model]
    cases h : front input n with
    | none => simp [memoryAt, h]
    | some event => cases event; simp [memoryAt, h]

/-- Read-before-write observes sourceMemoryAt before applying sourceBankStep. -/
def sourceRamRead (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (bank : Bool) (clock : Nat) : Option (Observation depth α) :=
  (sourceFrontend latency bank input clock).map (fun sample =>
    ⟨clock - 1, bank, sample.1, sourceMemoryAt zero latency input clock bank sample.1⟩)

theorem source_ram_read_model (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (bank : Bool) (clock : Nat) :
    sourceRamRead zero latency input bank clock = ramRead zero input bank clock := by
  unfold sourceRamRead
  rw [source_frontend_composition, source_memory_model]
  by_cases h : clock < 1 <;> simp [ramRead, front, delay, h]

def sourceRamPipeline (latency : Nat) (bank : Bool) (samples : Nat → Option α) :
    Nat → Option α := delay (sourceLatencyAt latency (sourceRamNode bank)) samples

def sourceModePipeline (latency : Nat) (input : Nat → Input depth α) : Nat → Option Bool :=
  delay (sourceLatencyAt latency .delayMode)
    (fun n => readSourcePort (sourceControls (input n)) .delayMode 1)

/-- Option payloads permit selection of either RAM without a joint presence gate. -/
def sourceOutputPipeline (latency : Nat) (mode : Nat → Option Bool)
    (bank0 bank1 : Nat → Option α) : Nat → Option α :=
  delay (sourceLatencyAt latency .outputMux) (fun clock =>
    match mode clock with
    | none => none
    | some select =>
      (evalSourceMux .outputMux (sourceOutputControl select)
        (sourceOutputValues (bank0 clock) (bank1 clock))).join)

def sourcePublicOutput (value : Option α) : Option α :=
  readSourcePort (fun node => if node = .outputMux then value else none) .dout 1

theorem source_public_output_routing (value : Option α) :
    sourcePublicOutput value = value := rfl

/-- Executable reified source circuit, with all pipeline depths taken from nodes. -/
def sourceCircuit (zero : α) (latency : Nat) (input : Nat → Input depth α) :
    Nat → Option (Observation depth α) := fun clock =>
  sourcePublicOutput (sourceOutputPipeline latency (sourceModePipeline latency input)
    (sourceRamPipeline latency false (sourceRamRead zero latency input false))
    (sourceRamPipeline latency true (sourceRamRead zero latency input true)) clock)

/-- Kernel-checked graph-interpreter/model bridge, ending at the represented circuit. -/
theorem sourceCircuit_eq_run (zero : α) (latency : Nat) (input : Nat → Input depth α) :
    sourceCircuit zero latency input = run zero latency input := by
  have hr (bank : Bool) :
      sourceRamRead zero latency input bank = ramRead zero input bank := by
    funext clock
    exact source_ram_read_model zero latency input bank clock
  funext clock
  unfold sourceCircuit
  rw [source_public_output_routing]
  unfold sourceOutputPipeline sourceRamPipeline sourceModePipeline
  simp only [source_ram_latency, source_output_routing, source_mode_routing, hr]
  rfl

/-- Source defaults imply the documented four-clock read path. -/
theorem source_default_read_latency (bank : Bool) :
    sourceLatencyAt defaultConfig.cspLatency (sourceAddressMux bank) +
      sourceLatencyAt defaultConfig.cspLatency (sourceRamNode bank) +
        sourceLatencyAt defaultConfig.cspLatency .outputMux = 4 := by
  rw [source_total_read_latency]
  rfl

end Casper.DblBuffer
