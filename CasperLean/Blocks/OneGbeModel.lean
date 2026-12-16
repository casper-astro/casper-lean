import CasperLean.Blocks.OneGbeInit

/-!
The resolved graph of xps_library/IO/one_gbe at m2025a a56efef5.
This is the simulation gateway wrapper, not the replacement UDP hardware.
Raw MATLAB evaluation and vendor numeric coercions are correspondence boundaries.
-/
namespace Casper.OneGbe

inductive InputPort where
  | txRst | rxRst | txData | txVal | txDestIp | txDestPort | txEof | rxAck
  deriving DecidableEq

inductive OutputPort where
  | txAfull | txOverrun | rxData | rxVal | rxSrcIp | rxSrcPort
  | rxEof | rxBadFrame | rxOverrun | dbgData | dbgDataVal
  deriving DecidableEq

def inputPorts : List InputPort :=
  [.txRst, .rxRst, .txData, .txVal, .txDestIp, .txDestPort, .txEof, .rxAck]

def outputPorts : List OutputPort :=
  [.txAfull, .txOverrun, .rxData, .rxVal, .rxSrcIp, .rxSrcPort,
   .rxEof, .rxBadFrame, .rxOverrun, .dbgData, .dbgDataVal]

def inputIndex : InputPort → Nat
  | .txRst => 1 | .rxRst => 2 | .txData => 3 | .txVal => 4
  | .txDestIp => 5 | .txDestPort => 6 | .txEof => 7 | .rxAck => 8

def outputIndex : OutputPort → Nat
  | .txAfull => 1 | .txOverrun => 2 | .rxData => 3 | .rxVal => 4
  | .rxSrcIp => 5 | .rxSrcPort => 6 | .rxEof => 7 | .rxBadFrame => 8
  | .rxOverrun => 9 | .dbgData => 10 | .dbgDataVal => 11

inductive Format where
  | boolean
  | unsigned (width : Nat)
  deriving DecidableEq

def inputFormat : InputPort → Format
  | .txData => .unsigned 8
  | .txDestIp => .unsigned 32
  | .txDestPort => .unsigned 16
  | _ => .boolean

def outputFormat : OutputPort → Format
  | .rxData => .unsigned 8
  | .rxSrcIp => .unsigned 32
  | .rxSrcPort => .unsigned 16
  | .dbgData => .unsigned 32
  | _ => .boolean

def inputWidth : InputPort → Nat
  | .txData => 8 | .txDestIp => 32 | .txDestPort => 16 | _ => 1

/-- Stored n_bits, deliberately retaining Boolean dbg_dvld with n_bits=8. -/
def outputStoredWidth : OutputPort → Nat
  | .rxData => 8 | .rxSrcIp => 32 | .rxSrcPort => 16 | .dbgData => 32
  | .dbgDataVal => 8 | _ => 1

/-- Width of the resolved value, distinct from vendor interpretation of metadata. -/
def outputValueWidth : OutputPort → Nat
  | .rxData => 8 | .rxSrcIp => 32 | .rxSrcPort => 16 | .dbgData => 32 | _ => 1

structure ConvertMetadata where
  format : Format
  nBits : Nat
  binaryPoint : Nat
  latency : Nat
  enable : Bool
  pipeline : Bool
  truncate : Bool
  wrap : Bool
  deriving DecidableEq

def convertMetadata (p : InputPort) : ConvertMetadata :=
  ⟨inputFormat p, inputWidth p, 0, 0, false, false, true, true⟩

structure GatewayMetadata where
  format : Format
  storedBits : Nat
  binaryPoint : Nat
  period : Nat
  defaultValue : Int
  truncate : Bool
  wrap : Bool
  hdlPort : Bool
  deriving DecidableEq

def gatewayMetadata (p : OutputPort) : GatewayMetadata :=
  ⟨outputFormat p, outputStoredWidth p, 0, 1, 0, true, true, true⟩

/-- An exact finite binary fixed-point sample, with no sign or range restriction. -/
structure Sample where
  numerator : Int
  fractionalBits : Nat
  deriving DecidableEq

def integerSample (v : Int) : Sample := ⟨v, 0⟩

def truncateSample (x : Sample) : Int := x.numerator / (2 ^ x.fractionalBits : Nat)

/-- Both formats follow the stored Truncate/Wrap metadata: floor, then wrap to the
resolved width (one bit for Boolean). The theorem is about these explicit
primitives, not an unproved SysGen equivalence. -/
def convertSample : Format → Sample → Sample
  | .boolean, x => integerSample (truncateSample x % 2)
  | .unsigned w, x => integerSample (truncateSample x % (2 ^ w : Nat))

abbrev Input := InputPort → Sample

inductive Node where
  | input (p : InputPort)
  | convert (p : InputPort)
  | gatewayOut (p : InputPort)
  | terminator (p : InputPort)
  | constant (p : OutputPort)
  | gatewayIn (p : OutputPort)
  | output (p : OutputPort)
  deriving DecidableEq

def convertSid : InputPort → Nat
  | .txRst => 34 | .rxRst => 29 | .txData => 30 | .txVal => 35
  | .txDestIp => 31 | .txDestPort => 33 | .txEof => 32 | .rxAck => 28

def gatewayOutSid : InputPort → Nat
  | .txRst => 54 | .rxRst => 44 | .txData => 48 | .txVal => 51
  | .txDestIp => 49 | .txDestPort => 50 | .txEof => 52 | .rxAck => 38

def terminatorSid : InputPort → Nat
  | .txRst => 24 | .rxRst => 23 | .txData => 20 | .txVal => 22
  | .txDestIp => 21 | .txDestPort => 26 | .txEof => 27 | .rxAck => 25

def constantSid : OutputPort → Nat
  | .txAfull => 15 | .txOverrun => 14 | .rxData => 16 | .rxVal => 17
  | .rxSrcIp => 18 | .rxSrcPort => 19 | .rxEof => 9 | .rxBadFrame => 10
  | .rxOverrun => 11 | .dbgData => 12 | .dbgDataVal => 13

def gatewayInSid : OutputPort → Nat
  | .txAfull => 47 | .txOverrun => 53 | .rxData => 40 | .rxVal => 41
  | .rxSrcIp => 45 | .rxSrcPort => 46 | .rxEof => 42 | .rxBadFrame => 39
  | .rxOverrun => 43 | .dbgData => 36 | .dbgDataVal => 37

def nodeSid : Node → Nat
  | .input p => inputIndex p
  | .convert p => convertSid p
  | .gatewayOut p => gatewayOutSid p
  | .terminator p => terminatorSid p
  | .constant p => constantSid p
  | .gatewayIn p => gatewayInSid p
  | .output p => 54 + outputIndex p

def nodes : List Node :=
  inputPorts.flatMap (fun p => [.input p, .convert p, .gatewayOut p, .terminator p]) ++
  outputPorts.flatMap (fun p => [.constant p, .gatewayIn p, .output p])

def parent : Node → Option Node
  | .input _ => none | .constant _ => none
  | .convert p => some (.input p)
  | .gatewayOut p => some (.convert p)
  | .terminator p => some (.gatewayOut p)
  | .gatewayIn p => some (.constant p)
  | .output p => some (.gatewayIn p)

def rank : Node → Nat
  | .input _ => 1 | .constant _ => 1
  | .convert _ => 2 | .gatewayIn _ => 2
  | .gatewayOut _ => 3 | .output _ => 3
  | .terminator _ => 4

def edges : List (Node × Node) :=
  inputPorts.flatMap (fun p =>
    [(.input p, .convert p), (.convert p, .gatewayOut p), (.gatewayOut p, .terminator p)]) ++
  outputPorts.flatMap (fun p => [(.constant p, .gatewayIn p), (.gatewayIn p, .output p)])

/-- The 46 literal source SID endpoint pairs, grouped by public port. -/
def sourceEdges : List (Nat × Nat) :=
  [(1,34),(34,54),(54,24),(2,29),(29,44),(44,23),
   (3,30),(30,48),(48,20),(4,35),(35,51),(51,22),
   (5,31),(31,49),(49,21),(6,33),(33,50),(50,26),
   (7,32),(32,52),(52,27),(8,28),(28,38),(38,25),
   (15,47),(47,55),(14,53),(53,56),(16,40),(40,57),
   (17,41),(41,58),(18,45),(45,59),(19,46),(46,60),
   (9,42),(42,61),(10,39),(39,62),(11,43),(43,63),
   (12,36),(36,64),(13,37),(37,65)]

/-- Fuel-bounded recursive graph interpreter. Terminators consume but expose no value. -/
def eval (x : Input) : Nat → Node → Option Sample
  | 0, _ => none
  | n + 1, .input p => some (x p)
  | n + 1, .constant _ => some (integerSample 0)
  | n + 1, .convert p => (eval x n (.input p)).map (convertSample (inputFormat p))
  | n + 1, .gatewayOut p => eval x n (.convert p)
  | n + 1, .terminator p => (eval x n (.gatewayOut p)).bind (fun _ => none)
  | n + 1, .gatewayIn p => (eval x n (.constant p)).map (convertSample (outputFormat p))
  | n + 1, .output p => eval x n (.gatewayIn p)

/-- A node's local operation, separated from predecessor selection. -/
def applyNode (node : Node) (value : Option Sample) : Option Sample :=
  match node with
  | .convert p => value.map (convertSample (inputFormat p))
  | .gatewayIn p => value.map (convertSample (outputFormat p))
  | .terminator _ => value.bind (fun _ => none)
  | _ => value

/-- The case interpreter follows the represented parent table on every edge;
this is an internal graph bridge, not an assumed child-output contract. -/
theorem eval_follows_parent (x : Input) (fuel : Nat) (node predecessor : Node)
    (h : parent node = some predecessor) :
    eval x (fuel + 1) node = applyNode node (eval x fuel predecessor) := by
  cases node <;> simp [parent] at h <;> subst predecessor <;> rfl

def decodedWord (v : Option Sample) : Option Int := v.map Sample.numerator

structure Event where
  cycle : Nat
  port : InputPort
  value : Int
  deriving DecidableEq

structure Observation where
  outputs : OutputPort → Option Int
  gateways : InputPort → Option Event

structure Circuit where
  config : Config
  graph : List Node

def build (c : Config) : Circuit := ⟨c, nodes⟩

/-- Execution of the represented fixed graph. Config is retained as toolflow metadata. -/
def execute (_c : Config) (x : Input) (t : Nat) : Observation :=
  { outputs := fun p => decodedWord (eval x 4 (.output p))
    gateways := fun p => (decodedWord (eval x 4 (.gatewayOut p))).map
      (fun value => ⟨t, p, value⟩) }

def step (c : Config) (_state : Unit) (x : Input) (t : Nat) : Unit × Observation :=
  ((), execute c x t)

def run (c : Config) (history : Nat → Input) : Nat → Observation :=
  fun t => (step c () (history t) t).2

def runPrefix (c : Config) (history : Nat → Input) (n : Nat) : List Observation :=
  (List.range n).map (run c history)

theorem input_inventory (p : InputPort) : p ∈ inputPorts := by cases p <;> decide
theorem output_inventory (p : OutputPort) : p ∈ outputPorts := by cases p <;> decide

theorem graph_size : nodes.length = 65 ∧ edges.length = 46 ∧
    inputPorts.length = 8 ∧ outputPorts.length = 11 := by decide

theorem graph_no_duplicate_nodes : nodes.Nodup := by decide

theorem nodes_complete (node : Node) : node ∈ nodes := by
  cases node <;> rename_i p <;> cases p <;> decide

theorem edge_parent_agreement :
    edges.all (fun edge => parent edge.2 == some edge.1) = true := by decide

theorem graph_source_edges :
    edges.map (fun e => (nodeSid e.1, nodeSid e.2)) = sourceEdges := by decide

theorem graph_all_sids :
    ((List.range 65).map (· + 1)).all (fun sid => (nodes.map nodeSid).contains sid) = true ∧
    (nodes.map nodeSid).Nodup := by decide

theorem graph_parent_rank (n p : Node) (h : parent n = some p) : rank p < rank n := by
  cases n <;> simp [parent] at h <;> subst p <;> simp [rank]

theorem model_metadata (p : InputPort) :
    (convertMetadata p).latency = 0 ∧ (convertMetadata p).binaryPoint = 0 ∧
    (convertMetadata p).enable = false ∧ (convertMetadata p).pipeline = false ∧
    (convertMetadata p).truncate = true ∧ (convertMetadata p).wrap = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem debug_width_discrepancy :
    (gatewayMetadata .dbgDataVal).format = .boolean ∧
    (gatewayMetadata .dbgDataVal).storedBits = 8 ∧ outputValueWidth .dbgDataVal = 1 := by
  decide

theorem build_preserves_config (c : Config) :
    (build c).config = c ∧ (build c).graph = nodes := ⟨rfl, rfl⟩

end Casper.OneGbe
