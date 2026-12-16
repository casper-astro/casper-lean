import CasperLean.Blocks.DelayBramProg

/-!
An executable interpretation of the nine nodes and nine wires of pinned SLX SID 105.
Wire lookup feeds the subtractor, comparator, synchronous reset, RAM address, data,
write enable, and public output. The bridge below proves this interpreter equals
the operational machine whose last-write-history contract is proved independently.
This is not the repository's general `Netlist.run` and does not claim to execute
MATLAB or the vendor's `xbsIndex_r4` implementation.
-/
namespace Casper.DelayBramProg

inductive Node where
  | din | delay | addSub | constant1 | constant2 | counter | relational | ram | dout | missing
  deriving DecidableEq, BEq, Repr

structure Wire where
  source : Node
  sourcePort : Nat
  target : Node
  targetPort : Nat
  deriving DecidableEq, BEq, Repr

def sourceNodes : List Node :=
  [.din, .delay, .addSub, .constant1, .constant2, .counter, .relational, .ram, .dout]

/-- Literal source endpoints, with the original one-based port numbering. -/
def sourceWires : List Wire :=
  [⟨.constant1, 1, .addSub, 2⟩,
   ⟨.addSub, 1, .relational, 2⟩,
   ⟨.delay, 1, .addSub, 1⟩,
   ⟨.relational, 1, .counter, 1⟩,
   ⟨.ram, 1, .dout, 1⟩,
   ⟨.counter, 1, .relational, 1⟩,
   ⟨.counter, 1, .ram, 1⟩,
   ⟨.din, 1, .ram, 2⟩,
   ⟨.constant2, 1, .ram, 3⟩]

def nodeSource : Node → String
  | .din => "Inport"
  | .delay => "Inport"
  | .addSub => "xbsIndex_r4/AddSub"
  | .constant1 => "xbsIndex_r4/Constant"
  | .constant2 => "xbsIndex_r4/Constant"
  | .counter => "xbsIndex_r4/Counter"
  | .relational => "xbsIndex_r4/Relational"
  | .ram => "xbsIndex_r4/Single Port RAM"
  | .dout => "Outport"
  | .missing => "Missing"

/-- Node kinds encode the fixed source operations: unsigned wrapping subtraction,
unsigned counter with synchronous reset, >= comparator, and read-before-write RAM.
Only the two actual mask parameters vary. -/
structure Circuit where
  config : Config
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, Repr

def draw (p : Config) : Circuit := ⟨p, sourceNodes, sourceWires⟩

def libraryDefaults : Config := ⟨7, 4⟩

/-- Unconnected/absent nodes resolve to an explicit missing source. Every represented
node has one output, so an edge selecting another output also resolves to missing. -/
def sourceAt (g : Circuit) (target : Node) (port : Nat) : Node :=
  if g.nodes.contains target then
    match g.wires.find? (fun w => w.target == target && w.targetPort == port) with
    | none => .missing
    | some w => if w.sourcePort == 1 && g.nodes.contains w.source then w.source else .missing
  else .missing

def baseNumber (g : Circuit) (c : Control) (s : State α) : Node → Int
  | .delay => integerPart c
  | .constant1 => constantValue g.config
  | .constant2 => 1
  | .counter => s.address
  | .addSub => s.second
  | _ => 0

def number (g : Circuit) (c : Control) (s : State α) : Node → Int
  | .relational =>
      if (baseNumber g c s (sourceAt g .relational 2)).toNat ≤
          (baseNumber g c s (sourceAt g .relational 1)).toNat then 1 else 0
  | n => baseNumber g c s n

def ramAddress (g : Circuit) (c : Control) (s : State α) : Nat :=
  (baseNumber g c s (sourceAt g .ram 1)).toNat % depth g.config

def ramRead (g : Circuit) (c : Control) (s : State α) : α :=
  s.memory (ramAddress g c s)

def ramOutput (g : Circuit) (c : Control) (s : State α) : α :=
  if g.config.bramLatency = 0 then ramRead g c s
  else s.pipeline (g.config.bramLatency - 1)

def dataAt (g : Circuit) (zero : α) (c : Control) (x : α) (s : State α) : Node → α
  | .din => x
  | .ram => ramOutput g c s
  | _ => zero

/-- Specialized synchronous circuit interpreter. The graph is actually read here:
removing the write-enable wire suppresses writes, and rerouting an input changes
the corresponding arithmetic/control/data source. All updates sample old state. -/
def stepCircuit (g : Circuit) (zero : α) (c : Control) (x : α) (s : State α) : State α where
  address := if number g c s (sourceAt g .counter 1) ≠ 0 then 0
    else (s.address + 1) % depth g.config
  first := (((baseNumber g c s (sourceAt g .addSub 1)) -
    (baseNumber g c s (sourceAt g .addSub 2))) % (depth g.config : Int)).toNat
  second := s.first
  memory := fun a =>
    if number g c s (sourceAt g .ram 3) ≠ 0 ∧ a = ramAddress g c s
    then dataAt g zero c x s (sourceAt g .ram 2) else s.memory a
  pipeline := fun j => if j = 0 then ramRead g c s else s.pipeline (j - 1)

def observeCircuit (g : Circuit) (zero : α) (c : Control) (x : α) (s : State α) : α :=
  dataAt g zero c x s (sourceAt g .dout 1)

def executeCircuit (g : Circuit) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) : Nat → State α
  | 0 => initial zero seed
  | t + 1 => stepCircuit g zero (control t) (data t)
      (executeCircuit g zero seed control data t)

def circuitOutput (g : Circuit) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) : α :=
  observeCircuit g zero (control t) (data t) (executeCircuit g zero seed control data t)

def runCircuit (g : Circuit) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (horizon : Nat) : List α :=
  (List.range horizon).map (circuitOutput g zero seed control data)

theorem source_inventory :
    sourceNodes.length = 9 ∧ sourceWires.length = 9 ∧
    sourceNodes.filter (fun n => n == .din || n == .delay) = [.din, .delay] ∧
    sourceNodes.filter (fun n => n == .dout) = [.dout] := by
  decide

theorem mask_defaults : libraryDefaults.maxDelay = 7 ∧ libraryDefaults.bramLatency = 4 := by
  exact ⟨rfl, rfl⟩

theorem draw_parameters (p : Config) :
    (draw p).config.maxDelay = p.maxDelay ∧
    (draw p).config.bramLatency = p.bramLatency ∧
    depth (draw p).config = 2 ^ p.maxDelay ∧
    constantValue (draw p).config = min (p.bramLatency + 1) (2 ^ p.maxDelay - 1) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- All nine wire lookups are kernel reductions of the literal source graph. -/
theorem draw_wiring (p : Config) :
    sourceAt (draw p) .addSub 1 = .delay ∧
    sourceAt (draw p) .addSub 2 = .constant1 ∧
    sourceAt (draw p) .relational 1 = .counter ∧
    sourceAt (draw p) .relational 2 = .addSub ∧
    sourceAt (draw p) .counter 1 = .relational ∧
    sourceAt (draw p) .ram 1 = .counter ∧
    sourceAt (draw p) .ram 2 = .din ∧
    sourceAt (draw p) .ram 3 = .constant2 ∧
    sourceAt (draw p) .dout 1 = .ram := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stepCircuit_draw (p : Config) (zero : α) (c : Control) (x : α) (s : State α) :
    stepCircuit (draw p) zero c x s = step p c x s := by
  change
    { address := if (if s.second ≤ s.address then (1 : Int) else 0) ≠ 0 then 0
        else (s.address + 1) % depth p
      first := adjusted p c
      second := s.first
      memory := fun a => if (1 : Int) ≠ 0 ∧ a = s.address % depth p then x else s.memory a
      pipeline := fun j => if j = 0 then s.memory (s.address % depth p) else s.pipeline (j - 1) } =
      step p c x s
  by_cases h : s.second ≤ s.address
  · simp [step, h]
  · simp [step, h]

theorem observeCircuit_draw (p : Config) (zero : α) (c : Control) (x : α) (s : State α) :
    observeCircuit (draw p) zero c x s = observe p s := by
  rfl

theorem executeCircuit_draw (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    executeCircuit (draw p) zero seed control data t = execute p zero seed control data t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [executeCircuit, execute, ih, stepCircuit_draw]

/-- Public executable graph semantics against independent input-history specification,
for every configuration, startup control seed, payload type, history and time. -/
theorem circuit_contract (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    circuitOutput (draw p) zero seed control data t = contractOutput p zero seed control data t := by
  simp only [circuitOutput, executeCircuit_draw, observeCircuit_draw]
  exact model_contract p zero seed control data t

theorem runCircuit_contract (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (horizon : Nat) :
    runCircuit (draw p) zero seed control data horizon =
      (List.range horizon).map (contractOutput p zero seed control data) := by
  unfold runCircuit
  apply List.map_congr_left
  intro t _
  exact circuit_contract p zero seed control data t

theorem runCircuit_length (g : Circuit) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (horizon : Nat) :
    (runCircuit g zero seed control data horizon).length = horizon := by
  simp [runCircuit]

/-- Quantified exact fixed-point subtraction: subtract the integral constant at
the input's binary point, truncate by Euclidean division, then wrap to MaxDelay
bits. This discharges the distribution of truncation over integer subtraction. -/
theorem dyadic_subtraction_exact (p : Config) (c : Control) :
    adjusted p c =
      (((c.numerator - (constantValue p : Int) * (2 ^ c.fractionalBits : Nat)) /
        (2 ^ c.fractionalBits : Nat)) % (depth p : Int)).toNat := by
  have hk : ((2 ^ c.fractionalBits : Nat) : Int) ≠ 0 := by
    have hp : 0 < (2 ^ c.fractionalBits : Nat) := Nat.pow_pos (by decide)
    omega
  rw [Int.sub_mul_ediv_right _ _ hk]
  rfl

/-- The exact truncation residual is nonnegative and smaller than one input
integer-grid unit, including negative signed dyadic values. -/
theorem dyadic_truncation_bounds (c : Control) :
    integerPart c * (2 ^ c.fractionalBits : Nat) ≤ c.numerator ∧
    c.numerator < (integerPart c + 1) * (2 ^ c.fractionalBits : Nat) := by
  have hp : (0 : Int) < (2 ^ c.fractionalBits : Nat) := by
    have hp : 0 < (2 ^ c.fractionalBits : Nat) := Nat.pow_pos (by decide)
    omega
  exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ hp⟩

theorem execute_input_prefix (p : Config) (zero : α) (seed : Seed)
    (control otherControl : Nat → Control) (data otherData : Nat → α) (t : Nat)
    (sameControl : ∀ u, u < t → control u = otherControl u)
    (sameData : ∀ u, u < t → data u = otherData u) :
    execute p zero seed control data t = execute p zero seed otherControl otherData t := by
  revert sameControl sameData
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
      intro sameControl sameData
      have hs := ih (fun u hu => sameControl u (by omega))
        (fun u hu => sameData u (by omega))
      simp only [execute, hs, sameControl t (by omega), sameData t (by omega)]

/-- No future input can affect an already observed graph output. The same
operational execution therefore consistently describes every finite prefix. -/
theorem circuit_input_prefix (p : Config) (zero : α) (seed : Seed)
    (control otherControl : Nat → Control) (data otherData : Nat → α) (t : Nat)
    (sameControl : ∀ u, u < t → control u = otherControl u)
    (sameData : ∀ u, u < t → data u = otherData u) :
    circuitOutput (draw p) zero seed control data t =
      circuitOutput (draw p) zero seed otherControl otherData t := by
  simp only [circuitOutput, executeCircuit_draw, observeCircuit_draw]
  rw [execute_input_prefix p zero seed control otherControl data otherData t sameControl sameData]

/-- The wiring is semantically active: removing write-enable changes stored data. -/
def drawWithoutWrite (p : Config) : Circuit :=
  { draw p with wires := sourceWires.filter (fun w => !(w.target == .ram && w.targetPort == 3)) }

theorem missing_write_wire_witness :
    (stepCircuit (draw ⟨2, 1⟩) (0 : Nat) (Control.ofInt 3) 17
      (initial 0 ⟨0, 0⟩)).memory 0 = 17 ∧
    (stepCircuit (drawWithoutWrite ⟨2, 1⟩) (0 : Nat) (Control.ofInt 3) 17
      (initial 0 ⟨0, 0⟩)).memory 0 = 0 := by
  decide

/-- Fixed, non-graphical block settings. Port entries include the effective
inherited defaults. The two edit expressions are resolved by `draw_parameters`.
The interpreter specializes these fixed modes in the equations below. -/
def nodeParameters : Node → List (String × String)
  | .din =>
      [("Port", "1"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("LatchByDelayingOutsideSignal", "off"), ("LatchInputForFeedbackSignals", "off"),
       ("Interpolate", "on")]
  | .delay =>
      [("Port", "2"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("LatchByDelayingOutsideSignal", "off"), ("LatchInputForFeedbackSignals", "off"),
       ("Interpolate", "on")]
  | .addSub =>
      [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Adder/Subtracter Block"), ("MultithreadedSim", "auto"),
       ("mode", "Subtraction"), ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"),
       ("latency", "2"), ("precision", "User Defined"), ("arith_type", "Unsigned"),
       ("n_bits", "MaxDelay"), ("bin_pt", "0"), ("quantization", "Truncate"),
       ("overflow", "Wrap"), ("use_behavioral_HDL", "on"), ("hw_selection", "Fabric"),
       ("pipelined", "off"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
       ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
       ("block_type", "addsub"), ("block_version", "9.1.01")]
  | .constant1 =>
      [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Constant Block Block"), ("MultithreadedSim", "auto"),
       ("const", "bram_latency + 1"), ("gui_display_data_type", "Fixed-point"),
       ("arith_type", "Unsigned"), ("n_bits", "MaxDelay"), ("bin_pt", "0"),
       ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
       ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
       ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
       ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.1.01")]
  | .constant2 =>
      [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Constant Block Block"), ("MultithreadedSim", "auto"),
       ("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Boolean"),
       ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"), ("exp_width", "8"),
       ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
       ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"), ("carry", "CIN"),
       ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
       ("block_version", "9.1.01")]
  | .counter =>
      [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceType", "Xilinx Counter Block"),
       ("MultithreadedSim", "auto"), ("cnt_type", "Free Running"), ("cnt_to", "inf"),
       ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
       ("arith_type", "Unsigned"), ("n_bits", "MaxDelay"), ("bin_pt", "0"), ("load_pin", "off"),
       ("rst", "on"), ("en", "off"), ("explicit_period", "on"), ("period", "1"),
       ("use_behavioral_HDL", "off"), ("implementation", "Fabric"), ("use_rpm", "off"),
       ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"),
       ("has_advanced_control", "0"), ("block_type", "counter"), ("block_version", "9.1.01")]
  | .relational =>
      [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Arithmetic Relational Operator Block"),
       ("MultithreadedSim", "auto"), ("mode", "a>=b"), ("op_type", "Bool"), ("en", "off"),
       ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
       ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
       ("block_type", "relational"), ("block_version", "9.1.01")]
  | .ram =>
      [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Single Port Random Access Memory Block"),
       ("MultithreadedSim", "auto"), ("depth", "2^MaxDelay"), ("initVector", "0"),
       ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"), ("rst", "off"),
       ("init_reg", "0"), ("en", "off"), ("optimize_latency", "off"),
       ("latency", "bram_latency"), ("optimize", "Area"), ("dbl_ovrd", "off"),
       ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"),
       ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "spram"),
       ("block_version", "9.1.01")]
  | .dout =>
      [("Port", "1"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("EnsureOutportIsVirtual", "off"), ("SourceOfInitialOutputValue", "Dialog"),
       ("OutputWhenDisabled", "held"), ("InitialOutput", "[]"),
       ("MustResolveToSignalObject", "off"), ("OutputWhenUnConnected", "off"),
       ("OutputWhenUnconnectedValue", "0"), ("VectorParamsAs1DForOutWhenUnconnected", "off")]
  | .missing => []

def nodeIdentity : Node → String × String × String × String
  | .din => ("105:1", "din", "Inport", nodeSource .din)
  | .delay => ("105:2", "delay", "Inport", nodeSource .delay)
  | .addSub => ("105:3", "AddSub", "Reference", nodeSource .addSub)
  | .constant1 => ("105:4", "Constant1", "Reference", nodeSource .constant1)
  | .constant2 => ("105:5", "Constant2", "Reference", nodeSource .constant2)
  | .counter => ("105:6", "Counter", "Reference", nodeSource .counter)
  | .relational => ("105:7", "Relational", "Reference", nodeSource .relational)
  | .ram => ("105:8", "Single Port RAM", "Reference", nodeSource .ram)
  | .dout => ("105:9", "dout", "Outport", nodeSource .dout)
  | .missing => ("", "", "", nodeSource .missing)

/-- Both mask edits inherit Evaluate, Enabled and Visible. Tunable is
explicitly off. The saved subsystem has no initialization or callbacks. -/
def maskEdits : List (String × String × String × String × Bool × Bool × Bool × Bool) :=
  [("MaxDelay", "edit", "Max Delay (2^?):", "7", true, true, true, false),
   ("bram_latency", "edit", "BRAM Latency", "4", true, true, true, false)]

theorem mask_edits_exact :
    maskEdits =
      [("MaxDelay", "edit", "Max Delay (2^?):", "7", true, true, true, false),
       ("bram_latency", "edit", "BRAM Latency", "4", true, true, true, false)] ∧
    ({} : Config) = ⟨7, 4⟩ ∧ ({} : Seed) = ⟨0, 0⟩ ∧
    (∀ i, ({ numerator := i } : Control) = ⟨i, 0⟩) := by
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem draw_nodes_exact (p : Config) :
    (draw p).nodes = [.din, .delay, .addSub, .constant1, .constant2, .counter,
      .relational, .ram, .dout] ∧
    (draw p).nodes.map nodeIdentity =
      [("105:1", "din", "Inport", "Inport"),
       ("105:2", "delay", "Inport", "Inport"),
       ("105:3", "AddSub", "Reference", "xbsIndex_r4/AddSub"),
       ("105:4", "Constant1", "Reference", "xbsIndex_r4/Constant"),
       ("105:5", "Constant2", "Reference", "xbsIndex_r4/Constant"),
       ("105:6", "Counter", "Reference", "xbsIndex_r4/Counter"),
       ("105:7", "Relational", "Reference", "xbsIndex_r4/Relational"),
       ("105:8", "Single Port RAM", "Reference", "xbsIndex_r4/Single Port RAM"),
       ("105:9", "dout", "Outport", "Outport")] ∧
    nodeIdentity .missing = ("", "", "", "Missing") ∧ nodeParameters .missing = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem draw_wires_exact (p : Config) :
    (draw p).wires =
      [⟨.constant1, 1, .addSub, 2⟩,
       ⟨.addSub, 1, .relational, 2⟩,
       ⟨.delay, 1, .addSub, 1⟩,
       ⟨.relational, 1, .counter, 1⟩,
       ⟨.ram, 1, .dout, 1⟩,
       ⟨.counter, 1, .relational, 1⟩,
       ⟨.counter, 1, .ram, 1⟩,
       ⟨.din, 1, .ram, 2⟩,
       ⟨.constant2, 1, .ram, 3⟩] := rfl

theorem din_parameters (p : Config) :
    ((draw p).nodes[0]?.map nodeParameters) = some
      [("Port", "1"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("LatchByDelayingOutsideSignal", "off"), ("LatchInputForFeedbackSignals", "off"),
       ("Interpolate", "on")] := rfl

theorem delay_parameters (p : Config) :
    ((draw p).nodes[1]?.map nodeParameters) = some
      [("Port", "2"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("LatchByDelayingOutsideSignal", "off"), ("LatchInputForFeedbackSignals", "off"),
       ("Interpolate", "on")] := rfl

theorem addSub_parameters (p : Config) :
    ((draw p).nodes[2]?.map nodeParameters) = some
      [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Adder/Subtracter Block"), ("MultithreadedSim", "auto"),
       ("mode", "Subtraction"), ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"),
       ("latency", "2"), ("precision", "User Defined"), ("arith_type", "Unsigned"),
       ("n_bits", "MaxDelay"), ("bin_pt", "0"), ("quantization", "Truncate"),
       ("overflow", "Wrap"), ("use_behavioral_HDL", "on"), ("hw_selection", "Fabric"),
       ("pipelined", "off"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
       ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
       ("block_type", "addsub"), ("block_version", "9.1.01")] := rfl

theorem constant1_parameters (p : Config) :
    ((draw p).nodes[3]?.map nodeParameters) = some
      [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Constant Block Block"), ("MultithreadedSim", "auto"),
       ("const", "bram_latency + 1"), ("gui_display_data_type", "Fixed-point"),
       ("arith_type", "Unsigned"), ("n_bits", "MaxDelay"), ("bin_pt", "0"),
       ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
       ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
       ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
       ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.1.01")] := rfl

theorem constant2_parameters (p : Config) :
    ((draw p).nodes[4]?.map nodeParameters) = some
      [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Constant Block Block"), ("MultithreadedSim", "auto"),
       ("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Boolean"),
       ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"), ("exp_width", "8"),
       ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
       ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"), ("carry", "CIN"),
       ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
       ("block_version", "9.1.01")] := rfl

theorem counter_parameters (p : Config) :
    ((draw p).nodes[5]?.map nodeParameters) = some
      [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceType", "Xilinx Counter Block"),
       ("MultithreadedSim", "auto"), ("cnt_type", "Free Running"), ("cnt_to", "inf"),
       ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
       ("arith_type", "Unsigned"), ("n_bits", "MaxDelay"), ("bin_pt", "0"), ("load_pin", "off"),
       ("rst", "on"), ("en", "off"), ("explicit_period", "on"), ("period", "1"),
       ("use_behavioral_HDL", "off"), ("implementation", "Fabric"), ("use_rpm", "off"),
       ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"),
       ("has_advanced_control", "0"), ("block_type", "counter"), ("block_version", "9.1.01")] := rfl

theorem relational_parameters (p : Config) :
    ((draw p).nodes[6]?.map nodeParameters) = some
      [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Arithmetic Relational Operator Block"),
       ("MultithreadedSim", "auto"), ("mode", "a>=b"), ("op_type", "Bool"), ("en", "off"),
       ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
       ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
       ("block_type", "relational"), ("block_version", "9.1.01")] := rfl

theorem ram_parameters (p : Config) :
    ((draw p).nodes[7]?.map nodeParameters) = some
      [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"),
       ("SourceType", "Xilinx Single Port Random Access Memory Block"),
       ("MultithreadedSim", "auto"), ("depth", "2^MaxDelay"), ("initVector", "0"),
       ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"), ("rst", "off"),
       ("init_reg", "0"), ("en", "off"), ("optimize_latency", "off"),
       ("latency", "bram_latency"), ("optimize", "Area"), ("dbl_ovrd", "off"),
       ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"),
       ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "spram"),
       ("block_version", "9.1.01")] := rfl

theorem dout_parameters (p : Config) :
    ((draw p).nodes[8]?.map nodeParameters) = some
      [("Port", "1"), ("OutputFunctionCall", "off"), ("OutMin", "[]"), ("OutMax", "[]"),
       ("OutDataTypeStr", "Inherit: auto"), ("LockScale", "off"), ("BusOutputAsStruct", "off"),
       ("Unit", "inherit"), ("PortDimensions", "-1"), ("VarSizeSig", "Inherit"),
       ("SampleTime", "-1"), ("SignalType", "auto"), ("SamplingMode", "auto"),
       ("EnsureOutportIsVirtual", "off"), ("SourceOfInitialOutputValue", "Dialog"),
       ("OutputWhenDisabled", "held"), ("InitialOutput", "[]"),
       ("MustResolveToSignalObject", "off"), ("OutputWhenUnConnected", "off"),
       ("OutputWhenUnconnectedValue", "0"), ("VectorParamsAs1DForOutWhenUnconnected", "off")] := rfl

/-- All semantic sources, including the exact Boolean write word. -/
theorem draw_sources (p : Config) (c : Control) (s : State α) :
    baseNumber (draw p) c s .delay = c.numerator / (2 ^ c.fractionalBits : Nat) ∧
    baseNumber (draw p) c s .constant1 =
      (min (p.bramLatency + 1) (2 ^ p.maxDelay - 1) : Nat) ∧
    baseNumber (draw p) c s .constant2 = 1 ∧
    baseNumber (draw p) c s .counter = s.address ∧
    baseNumber (draw p) c s .addSub = s.second ∧
    number (draw p) c s .relational = (if s.second ≤ s.address then 1 else 0) ∧
    ramAddress (draw p) c s = s.address % (2 ^ p.maxDelay) ∧
    ramRead (draw p) c s = s.memory (s.address % (2 ^ p.maxDelay)) ∧
    ramOutput (draw p) c s =
      (if p.bramLatency = 0 then s.memory (s.address % (2 ^ p.maxDelay))
       else s.pipeline (p.bramLatency - 1)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Direct transition and output equations independent of the history model. -/
theorem draw_transition (p : Config) (zero : α) (c : Control) (x : α) (s : State α) :
    stepCircuit (draw p) zero c x s =
      { address := if s.second ≤ s.address then 0 else (s.address + 1) % (2 ^ p.maxDelay)
        first := ((c.numerator / (2 ^ c.fractionalBits : Nat) -
          (min (p.bramLatency + 1) (2 ^ p.maxDelay - 1) : Nat)) % (2 ^ p.maxDelay : Nat)).toNat
        second := s.first
        memory := fun a => if a = s.address % (2 ^ p.maxDelay) then x else s.memory a
        pipeline := fun j => if j = 0 then s.memory (s.address % (2 ^ p.maxDelay))
          else s.pipeline (j - 1) } ∧
    observeCircuit (draw p) zero c x s =
      (if p.bramLatency = 0 then s.memory (s.address % (2 ^ p.maxDelay))
       else s.pipeline (p.bramLatency - 1)) := by
  rw [stepCircuit_draw]
  exact ⟨rfl, rfl⟩

/-- Lookup on arbitrary drawings tests both endpoint membership and the
source port. An unavailable endpoint cannot silently become a valid input. -/
theorem sourceAt_exact (g : Circuit) (n : Node) (k : Nat) :
    sourceAt g n k =
      if g.nodes.contains n then
        match g.wires.find? (fun w => w.target == n && w.targetPort == k) with
        | none => .missing
        | some w => if w.sourcePort == 1 && g.nodes.contains w.source then w.source else .missing
      else .missing := by
  unfold sourceAt
  split
  · split <;> rfl
  · rfl

theorem draw_initial (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) :
    executeCircuit (draw p) zero seed control data 0 =
      ⟨0, seed.first, seed.second, fun _ => zero, fun _ => zero⟩ := rfl

end Casper.DelayBramProg
