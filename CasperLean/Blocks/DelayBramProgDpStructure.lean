import Init

/-!
# Pinned construction requests for `delay_bram_prog_dp`

This module records the initializer's explicit construction requests.  It does
not execute MATLAB or fill in properties omitted from the vendor primitives.
The saved library block is an empty subsystem whose mask has different width
defaults from the initializer's fallback arguments.

`classify` describes the resolved integer/checkbox domain used by the circuit
model.  `vendorUnresolved` is deliberately not an initializer error: the source
contains no numerical rejection checks for those inputs.  MATLAB expressions,
noninteger scalars/arrays, evaluated empty values, duplicate/missing arguments,
and the host's library/block state remain outside this resolved classification.
The zero-width branch precedes all primitive creation and hence ignores the
latency and checkbox value.  `construction` retains symbolic parameter values,
so unset vendor properties are never silently supplied by this graph.
-/

namespace CasperLean.DelayBramProgDp.Source

def catalogEntry : String := "casper_library_delays/delay_bram_prog_dp"

def sourceRevision : String := "ff5db9dc8f73e1312635293fdeb1617d12d48d46"

def sourceRef : String := "refs/heads/m2025a-lean"

def initializerPath : String := "casper_library/delay_bram_prog_dp_init.m"

def libraryPath : String := "casper_library/casper_library_delays.slx"

def initializerSha256 : String :=
  "10bfbbdff3be6bda11402e0f2997ab66aee4421812c122f3d1a507ed74bf88d7"

def librarySha256 : String :=
  "dcdb6e059f6affb09214f1020b7c250e82c8e5f39983abf8bfd3cbae73031211"

/-- Values after MATLAB has resolved the two integer-valued mask expressions. -/
structure RawParameters where
  ramBits : Int
  bramLatency : Int
  async : String
  deriving DecidableEq, BEq, Repr

/-- The model's explicitly resolved, nonnegative primitive parameters. -/
structure ResolvedParameters where
  ramBits : Nat
  latency : Nat
  async : Bool
  deriving DecidableEq, BEq, Repr

def initializerFallback : RawParameters := ⟨10, 2, "off"⟩

def libraryMaskDefaults : RawParameters := ⟨0, 2, "off"⟩

/-- These cases are delegated to external MATLAB/vendor legality checking. -/
inductive VendorIssue where
  | negativeRamBits
  | negativeLatency
  | unresolvedAsyncText
  deriving DecidableEq, BEq, Repr

inductive Resolution where
  | empty
  | runtime (parameters : ResolvedParameters)
  | vendorUnresolved (issue : VendorIssue)
  deriving DecidableEq, BEq, Repr

def resolveAsync (text : String) : Option Bool :=
  if text = "on" then some true
  else if text = "off" then some false
  else none

/--
An explicit partition of the resolved scalar domain.  In particular, this does
not turn a negative input into a natural number.  Latency zero is retained in
the mathematical primitive model; its external vendor legality is not asserted.
-/
def classify : RawParameters → Resolution
  | ⟨.ofNat 0, _, _⟩ => .empty
  | ⟨.negSucc _, _, _⟩ => .vendorUnresolved .negativeRamBits
  | ⟨.ofNat (_ + 1), .negSucc _, _⟩ => .vendorUnresolved .negativeLatency
  | ⟨.ofNat (bits + 1), .ofNat latency, text⟩ =>
      match resolveAsync text with
      | none => .vendorUnresolved .unresolvedAsyncText
      | some enabled => .runtime ⟨bits + 1, latency, enabled⟩

theorem fallback_parameters : initializerFallback = ⟨10, 2, "off"⟩ := rfl

theorem library_mask_parameters : libraryMaskDefaults = ⟨0, 2, "off"⟩ := rfl

theorem mask_and_fallback_differ : libraryMaskDefaults ≠ initializerFallback := by
  decide

theorem zero_width_precedes_other_domains (latency : Int) (text : String) :
    classify ⟨0, latency, text⟩ = .empty := rfl

theorem mask_is_empty : classify libraryMaskDefaults = .empty := rfl

theorem fallback_is_runtime :
    classify initializerFallback = .runtime ⟨10, 2, false⟩ := rfl

theorem negative_width_is_unresolved (bits : Nat) (latency : Int) (text : String) :
    classify ⟨.negSucc bits, latency, text⟩ =
      .vendorUnresolved .negativeRamBits := rfl

theorem negative_latency_is_unresolved (bits latency : Nat) (text : String) :
    classify ⟨.ofNat (bits + 1), .negSucc latency, text⟩ =
      .vendorUnresolved .negativeLatency := rfl

theorem synchronous_parameter_family (bits latency : Nat) :
    classify ⟨.ofNat (bits + 1), .ofNat latency, "off"⟩ =
      .runtime ⟨bits + 1, latency, false⟩ := rfl

theorem asynchronous_parameter_family (bits latency : Nat) :
    classify ⟨.ofNat (bits + 1), .ofNat latency, "on"⟩ =
      .runtime ⟨bits + 1, latency, true⟩ := rfl

theorem unknown_async_is_unresolved (bits latency : Nat) (text : String)
    (hon : text ≠ "on") (hoff : text ≠ "off") :
    classify ⟨.ofNat (bits + 1), .ofNat latency, text⟩ =
      .vendorUnresolved .unresolvedAsyncText := by
  simp [classify, resolveAsync, hon, hoff]

/-- Every legal resolved checkbox choice has a concrete runtime witness. -/
theorem positive_parameter_witness (bits latency : Nat) (mode : Bool) :
    ∃ raw : RawParameters,
      classify raw = .runtime ⟨bits + 1, latency, mode⟩ := by
  cases mode with
  | false => exact ⟨⟨.ofNat (bits + 1), .ofNat latency, "off"⟩, rfl⟩
  | true => exact ⟨⟨.ofNat (bits + 1), .ofNat latency, "on"⟩, rfl⟩

/-- The model never treats the source's empty width-zero branch as a RAM. -/
theorem runtime_width_positive (raw : RawParameters) (cfg : ResolvedParameters)
    (h : classify raw = .runtime cfg) : 0 < cfg.ramBits := by
  rcases raw with ⟨bits, latency, text⟩
  cases bits with
  | negSucc n => simp [classify] at h
  | ofNat n =>
    cases n with
    | zero => simp [classify] at h
    | succ n =>
      cases latency with
      | negSucc k => simp [classify] at h
      | ofNat k =>
        cases ha : resolveAsync text with
        | none => simp [classify, ha] at h
        | some mode =>
          simp [classify, ha] at h
          cases h
          exact Nat.zero_lt_succ n

/--
Exhaustive resolved-scalar partition.  The three final alternatives identify
unresolved vendor domains; none asserts a numerical rejection by the CASPER
initializer.  The first alternative permits every signed latency and every
checkbox text, as required by the source's early zero-width return.
-/
theorem configuration_partition (raw : RawParameters) :
    (∃ latency text, raw = ⟨0, latency, text⟩ ∧ classify raw = .empty) ∨
    (∃ bits latency mode text,
      raw = ⟨.ofNat (bits + 1), .ofNat latency, text⟩ ∧
      resolveAsync text = some mode ∧
      classify raw = .runtime ⟨bits + 1, latency, mode⟩) ∨
    (∃ bits latency text,
      raw = ⟨.negSucc bits, latency, text⟩ ∧
      classify raw = .vendorUnresolved .negativeRamBits) ∨
    (∃ bits latency text,
      raw = ⟨.ofNat (bits + 1), .negSucc latency, text⟩ ∧
      classify raw = .vendorUnresolved .negativeLatency) ∨
    (∃ bits latency text,
      raw = ⟨.ofNat (bits + 1), .ofNat latency, text⟩ ∧
      text ≠ "on" ∧ text ≠ "off" ∧
      classify raw = .vendorUnresolved .unresolvedAsyncText) := by
  rcases raw with ⟨bits, latency, text⟩
  cases bits with
  | negSucc n =>
    exact Or.inr (Or.inr (Or.inl ⟨n, latency, text, rfl, rfl⟩))
  | ofNat n =>
    cases n with
    | zero => exact Or.inl ⟨latency, text, rfl, rfl⟩
    | succ n =>
      cases latency with
      | negSucc k =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, k, text, rfl, rfl⟩)))
      | ofNat k =>
        by_cases hon : text = "on"
        · subst text
          exact Or.inr (Or.inl ⟨n, k, true, "on", rfl, rfl, rfl⟩)
        · by_cases hoff : text = "off"
          · subst text
            exact Or.inr (Or.inl ⟨n, k, false, "off", rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨n, k, text, rfl, hon, hoff,
                unknown_async_is_unresolved n k text hon hoff⟩)))

inductive NodeId where
  | din | delay | en | writeAddress | subtract | writeEnable | readDisable
  | ram | terminator | doutDelay | dout
  deriving DecidableEq, BEq, Repr

def NodeId.sourceName : NodeId → String
  | .din => "din"
  | .delay => "delay"
  | .en => "en"
  | .writeAddress => "wr_addr"
  | .subtract => "AddSub"
  | .writeEnable => "Constant2"
  | .readDisable => "Constant4"
  | .ram => "Dual Port RAM"
  | .terminator => "Terminator"
  | .doutDelay => "dout_delay"
  | .dout => "dout"

inductive Primitive where
  | inport | counter | addSub | constant | dualPortRam | delay | terminator | outport
  deriving DecidableEq, BEq, Repr

def Primitive.sourcePath : Primitive → String
  | .inport => "built-in/Inport"
  | .counter => "xbsIndex_r4/Counter"
  | .addSub => "xbsIndex_r4/AddSub"
  | .constant => "xbsIndex_r4/Constant"
  | .dualPortRam => "xbsIndex_r4/Dual Port RAM"
  | .delay => "xbsIndex_r4/Delay"
  | .terminator => "built-in/Terminator"
  | .outport => "built-in/Outport"

inductive ParameterKey where
  | port | position | nBits | useBehavioralHDL | useRpm | enable
  | mode | latency | precision | binPoint | guiDataType | arithType
  | explicitPeriod | constValue | depth | initVector | writeModeB | optimize
  | enA | enB | startCount | writeModeA | regRetiming | quantization | overflow
  deriving DecidableEq, BEq, Repr

def ParameterKey.sourceName : ParameterKey → String
  | .port => "Port"
  | .position => "Position"
  | .nBits => "n_bits"
  | .useBehavioralHDL => "use_behavioral_HDL"
  | .useRpm => "use_rpm"
  | .enable => "en"
  | .mode => "mode"
  | .latency => "latency"
  | .precision => "precision"
  | .binPoint => "bin_pt"
  | .guiDataType => "gui_display_data_type"
  | .arithType => "arith_type"
  | .explicitPeriod => "explicit_period"
  | .constValue => "const"
  | .depth => "depth"
  | .initVector => "initVector"
  | .writeModeB => "write_mode_B"
  | .optimize => "optimize"
  | .enA => "en_a"
  | .enB => "en_b"
  | .startCount => "start_count"
  | .writeModeA => "write_mode_A"
  | .regRetiming => "reg_retiming"
  | .quantization => "quantization"
  | .overflow => "overflow"

/-- Symbolic values preserve the exact parameter references in the initializer. -/
inductive ParameterValue where
  | integer (value : Int)
  | text (value : String)
  | rectangle (left top right bottom : Nat)
  | ramBits
  | bramLatency
  | bramLatencyMinusOne
  | async
  | twoPowRamBits
  deriving DecidableEq, BEq, Repr

structure Node where
  id : NodeId
  primitive : Primitive
  parameters : List (ParameterKey × ParameterValue)
  deriving DecidableEq, BEq, Repr

def lookupParameter (key : ParameterKey) :
    List (ParameterKey × ParameterValue) → Option ParameterValue
  | [] => none
  | (k, value) :: rest =>
      if key = k then some value else lookupParameter key rest

def Node.parameter (node : Node) (key : ParameterKey) : Option ParameterValue :=
  lookupParameter key node.parameters

def dinNode : Node :=
  ⟨.din, .inport, [(.port, .integer 1), (.position, .rectangle 235 43 265 57)]⟩

def delayNode : Node :=
  ⟨.delay, .inport, [(.port, .integer 2), (.position, .rectangle 115 83 145 97)]⟩

def enableNode : Node :=
  ⟨.en, .inport, [(.port, .integer 3), (.position, .rectangle 15 28 45 42)]⟩

def counterNode : Node :=
  ⟨.writeAddress, .counter,
    [(.nBits, .ramBits), (.startCount, .integer 1), (.useBehavioralHDL, .text "on"),
     (.useRpm, .text "on"), (.enable, .async),
     (.position, .rectangle 75 18 110 52)]⟩

def subtractNode : Node :=
  ⟨.subtract, .addSub,
    [(.mode, .text "Subtraction"), (.latency, .integer 1),
     (.precision, .text "User Defined"), (.nBits, .ramBits),
     (.binPoint, .integer 0), (.arithType, .text "Unsigned"), (.overflow, .text "Wrap"),
     (.enable, .async), (.useBehavioralHDL, .text "on"),
     (.useRpm, .text "on"), (.position, .rectangle 175 52 225 103)]⟩

def writeEnableNode : Node :=
  ⟨.writeEnable, .constant,
    [(.guiDataType, .text "Boolean"), (.arithType, .text "Boolean"),
     (.constValue, .integer 1), (.nBits, .integer 1), (.binPoint, .integer 0),
     (.explicitPeriod, .text "on"), (.position, .rectangle 285 56 300 74)]⟩

def readDisableNode : Node :=
  ⟨.readDisable, .constant,
    [(.guiDataType, .text "Boolean"), (.arithType, .text "Boolean"),
     (.constValue, .integer 0), (.nBits, .integer 1), (.binPoint, .integer 0),
     (.explicitPeriod, .text "on"), (.position, .rectangle 285 102 300 118)]⟩

def ramNode (split : Bool) : Node :=
  ⟨.ram, .dualPortRam,
    [(.depth, .twoPowRamBits), (.initVector, .integer 0),
     (.enA, .async), (.enB, .async),
     (.latency, if split then .integer 1 else .bramLatency),
     (.writeModeA, .text "Read Before Write"), (.writeModeB, .text "Read Before Write"),
     (.optimize, .text "Area"), (.position, .rectangle 315 26 385 119)]⟩

def terminatorNode : Node :=
  ⟨.terminator, .terminator, [(.position, .rectangle 420 40 440 60)]⟩

def doutDelayNode : Node :=
  ⟨.doutDelay, .delay,
    [(.latency, .bramLatencyMinusOne), (.enable, .text "on"),
     (.regRetiming, .text "on"), (.position, .rectangle 405 82 440 108)]⟩

def doutNode (split : Bool) : Node :=
  ⟨.dout, .outport,
    [(.port, .integer 1),
     (.position, if split then .rectangle 465 88 495 102 else .rectangle 415 88 445 102)]⟩

structure OutputPin where
  node : NodeId
  port : Nat
  deriving DecidableEq, BEq, Repr

structure InputPin where
  node : NodeId
  port : Nat
  deriving DecidableEq, BEq, Repr

structure Wire where
  source : OutputPin
  target : InputPin
  deriving DecidableEq, BEq, Repr

def enableWire : Wire := ⟨⟨.en, 1⟩, ⟨.writeAddress, 1⟩⟩

def fixedWires (async split : Bool) : List Wire :=
  [⟨⟨.delay, 1⟩, ⟨.subtract, 2⟩⟩,
   ⟨⟨.writeAddress, 1⟩, ⟨.subtract, 1⟩⟩] ++ (if async then [⟨⟨.en, 1⟩, ⟨.subtract, 3⟩⟩] else []) ++
  [⟨⟨.din, 1⟩, ⟨.ram, 2⟩⟩,
   ⟨⟨.din, 1⟩, ⟨.ram, 5⟩⟩,
   ⟨⟨.writeAddress, 1⟩, ⟨.ram, 1⟩⟩,
   ⟨⟨.subtract, 1⟩, ⟨.ram, 4⟩⟩,
   ⟨⟨if async then .en else .writeEnable, 1⟩, ⟨.ram, 3⟩⟩,
   ⟨⟨.readDisable, 1⟩, ⟨.ram, 6⟩⟩] ++
  (if async then [⟨⟨.en, 1⟩, ⟨.ram, 7⟩⟩, ⟨⟨.en, 1⟩, ⟨.ram, 8⟩⟩] else []) ++
  [⟨⟨.ram, 1⟩, ⟨.terminator, 1⟩⟩] ++
  (if async && split then
     [⟨⟨.ram, 2⟩, ⟨.doutDelay, 1⟩⟩,
      ⟨⟨.en, 1⟩, ⟨.doutDelay, 2⟩⟩,
      ⟨⟨.doutDelay, 1⟩, ⟨.dout, 1⟩⟩]
   else
     [⟨⟨.ram, 2⟩, ⟨.dout, 1⟩⟩])

structure Graph where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, BEq, Repr

def emptyGraph : Graph := ⟨[], []⟩

def nonemptyGraph (async : Bool) (split : Bool := false) : Graph :=
  let s := async && split
  { nodes := [dinNode, delayNode] ++ (if async then [enableNode] else []) ++
      [counterNode, subtractNode] ++ (if async then [] else [writeEnableNode]) ++
      [readDisableNode, ramNode s, terminatorNode] ++
      (if s then [doutDelayNode] else []) ++
      [doutNode s]
    wires := (if async then [enableWire] else []) ++ fixedWires async s }

def hasTrailingStages : Int → Bool
  | .ofNat (_ + 2) => true
  | _ => false

theorem hasTrailingStages_iff (z : Int) :
    hasTrailingStages z = true ↔ 1 < z := by
  cases z with
  | negSucc _ =>
      simp [hasTrailingStages]
      omega
  | ofNat n =>
      cases n with
      | zero => simp [hasTrailingStages]
      | succ n =>
          cases n with
          | zero => simp [hasTrailingStages]
          | succ m =>
              simp [hasTrailingStages]
              omega

/--
The initializer's symbolic graph request after mask/cache checks.  A nonzero
negative width still takes the nonempty branch in the source; successful vendor
elaboration of such a request is not claimed.  Only exact text `on` adds `en`,
and `dout_delay` is added only when `async = "on"` and `bram_latency > 1`.
-/
def construction (raw : RawParameters) : Graph :=
  if raw.ramBits = 0 then emptyGraph
  else nonemptyGraph (raw.async == "on") (hasTrailingStages raw.bramLatency)

def Graph.inputIds (graph : Graph) : List NodeId :=
  (graph.nodes.filter (fun node => node.primitive == .inport)).map Node.id

def Graph.outputIds (graph : Graph) : List NodeId :=
  (graph.nodes.filter (fun node => node.primitive == .outport)).map Node.id

theorem empty_construction (latency : Int) (text : String) :
    construction ⟨0, latency, text⟩ = emptyGraph := by
  simp [construction]

theorem empty_has_no_ports :
    emptyGraph.inputIds = [] ∧ emptyGraph.outputIds = [] ∧
      emptyGraph.nodes = [] ∧ emptyGraph.wires = [] := by
  decide

theorem synchronous_construction (bits latency : Int) (hb : bits ≠ 0) :
    construction ⟨bits, latency, "off"⟩ = nonemptyGraph false false := by
  simp [construction, nonemptyGraph, hb]

theorem asynchronous_construction (bits latency : Int) (hb : bits ≠ 0) :
    construction ⟨bits, latency, "on"⟩ = nonemptyGraph true (hasTrailingStages latency) := by
  simp [construction, hb]

/-- Every successful runtime classification selects exactly its source graph. -/
theorem runtime_construction (raw : RawParameters) (cfg : ResolvedParameters)
    (h : classify raw = .runtime cfg) :
    construction raw = nonemptyGraph cfg.async (hasTrailingStages cfg.latency) := by
  rcases raw with ⟨bits, latency, text⟩
  cases bits with
  | negSucc n => simp [classify] at h
  | ofNat n =>
    cases n with
    | zero => simp [classify] at h
    | succ n =>
      cases latency with
      | negSucc k => simp [classify] at h
      | ofNat k =>
        by_cases hon : text = "on"
        · subst text
          simp [classify, resolveAsync] at h
          cases h
          rfl
        · by_cases hoff : text = "off"
          · subst text
            simp [classify, resolveAsync] at h
            cases h
            rfl
          · simp [classify, resolveAsync, hon, hoff] at h

theorem nonempty_interface (mode split : Bool) :
    (nonemptyGraph mode split).inputIds =
      (if mode then [.din, .delay, .en] else [.din, .delay]) ∧
    (nonemptyGraph mode split).outputIds = [.dout] := by
  cases mode <;> cases split <;> decide

theorem nonempty_node_and_wire_counts (mode split : Bool) :
    (nonemptyGraph mode split).nodes.length = (if mode && split then 10 else 9) ∧
    (nonemptyGraph mode split).wires.length =
      (if mode && split then 16 else if mode then 14 else 10) := by
  cases mode <;> cases split <;> decide

theorem public_port_numbers (split : Bool) :
    dinNode.parameter .port = some (.integer 1) ∧
    delayNode.parameter .port = some (.integer 2) ∧
    enableNode.parameter .port = some (.integer 3) ∧
    (doutNode split).parameter .port = some (.integer 1) := by
  cases split <;> decide

theorem enable_fanout (split : Bool) :
    ((nonemptyGraph true split).wires.filter (fun wire => wire.source.node == .en)).map Wire.target =
      ([⟨.writeAddress, 1⟩, ⟨.subtract, 3⟩, ⟨.ram, 3⟩, ⟨.ram, 7⟩, ⟨.ram, 8⟩] ++
       if split then [⟨.doutDelay, 2⟩] else []) := by
  cases split <;> decide

theorem synchronous_has_no_ghost_enable (split : Bool) :
    (nonemptyGraph false split).wires.all
      (fun wire => wire.source.node != .en && wire.target.node != .en) = true ∧
    (nonemptyGraph false split).nodes.all (fun node => node.id != .en) = true := by
  cases split <;> decide

theorem write_path (mode split : Bool) :
    (nonemptyGraph mode split).wires.filter
      (fun wire => wire.target.node == .ram && wire.target.port == 3) =
      [⟨⟨if mode then .en else .writeEnable, 1⟩, ⟨.ram, 3⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem ram_port_b_write_disabled (mode split : Bool) :
    readDisableNode.parameter .constValue = some (.integer 0) ∧
    (nonemptyGraph mode split).wires.filter
      (fun wire => wire.target.node == .ram && wire.target.port == 6) =
      [⟨⟨.readDisable, 1⟩, ⟨.ram, 6⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem memory_data_paths (mode split : Bool) :
    (nonemptyGraph mode split).wires.filter (fun wire => wire.source.node == .din) =
      [⟨⟨.din, 1⟩, ⟨.ram, 2⟩⟩, ⟨⟨.din, 1⟩, ⟨.ram, 5⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem output_path (mode split : Bool) :
    (nonemptyGraph mode split).wires.filter (fun wire => wire.source.node == .ram) =
      [⟨⟨.ram, 1⟩, ⟨.terminator, 1⟩⟩,
       ⟨⟨.ram, 2⟩, ⟨if mode && split then .doutDelay else .dout, 1⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem address_paths (mode split : Bool) :
    (nonemptyGraph mode split).wires.filter
      (fun wire => wire.target.node == .ram &&
        (wire.target.port == 1 || wire.target.port == 4)) =
      [⟨⟨.writeAddress, 1⟩, ⟨.ram, 1⟩⟩, ⟨⟨.subtract, 1⟩, ⟨.ram, 4⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem subtract_operands (mode split : Bool) :
    (nonemptyGraph mode split).wires.filter (fun wire => wire.target.node == .subtract && wire.target.port ≤ 2) =
      [⟨⟨.delay, 1⟩, ⟨.subtract, 2⟩⟩,
       ⟨⟨.writeAddress, 1⟩, ⟨.subtract, 1⟩⟩] := by
  cases mode <;> cases split <;> decide

theorem fixed_arithmetic_requests :
    subtractNode.parameter .mode = some (.text "Subtraction") ∧
    subtractNode.parameter .latency = some (.integer 1) ∧
    subtractNode.parameter .precision = some (.text "User Defined") ∧
    subtractNode.parameter .nBits = some .ramBits ∧
    subtractNode.parameter .binPoint = some (.integer 0) := by
  decide

theorem fixed_memory_requests (split : Bool) :
    (ramNode split).parameter .depth = some .twoPowRamBits ∧
    (ramNode split).parameter .initVector = some (.integer 0) ∧
    (ramNode split).parameter .latency = some (if split then .integer 1 else .bramLatency) ∧
    (ramNode split).parameter .writeModeA = some (.text "Read Before Write") ∧
    (ramNode split).parameter .writeModeB = some (.text "Read Before Write") ∧
    (ramNode split).parameter .optimize = some (.text "Area") := by
  cases split <;> decide

theorem counter_requests :
    counterNode.parameter .nBits = some .ramBits ∧
    counterNode.parameter .enable = some .async := by
  decide

theorem explicit_control_requests (split : Bool) :
    writeEnableNode.parameter .constValue = some (.integer 1) ∧
    counterNode.parameter .startCount = some (.integer 1) ∧
    subtractNode.parameter .arithType = some (.text "Unsigned") ∧
    subtractNode.parameter .overflow = some (.text "Wrap") ∧
    subtractNode.parameter .enable = some .async ∧
    (ramNode split).parameter .enA = some .async ∧ (ramNode split).parameter .enB = some .async ∧
    doutDelayNode.parameter .latency = some .bramLatencyMinusOne ∧
    doutDelayNode.parameter .enable = some (.text "on") := by
  cases split <;> decide

end CasperLean.DelayBramProgDp.Source
