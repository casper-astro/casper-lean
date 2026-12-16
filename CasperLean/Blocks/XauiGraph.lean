import CasperLean.Blocks.Xaui

/-! Source-shaped graph and executable, fuelled recursive semantics. The fuel is
graph depth, not clock latency. Four units evaluate all 41 stored nodes. -/
namespace CasperLean.Blocks.Xaui

inductive Node where
  | input (port : InputPort)
  | convert (port : InputPort)
  | gatewayOut (port : InputPort)
  | terminator (port : InputPort)
  | constant (port : OutputPort)
  | gatewayIn (port : OutputPort)
  | output (port : OutputPort)
  deriving DecidableEq

def inputGatewaySid : InputPort → Nat
  | .rxGet => 26 | .rxReset => 29 | .txData => 31 | .txOutOfBand => 33 | .txValid => 34

def terminatorSid : InputPort → Nat
  | .rxGet => 16 | .rxReset => 17 | .txData => 13 | .txOutOfBand => 14 | .txValid => 15

def constantSid : OutputPort → Nat
  | .rxData => 11 | .rxOutOfBand => 10 | .rxEmpty => 9 | .rxValid => 12
  | .rxLinkdown => 8 | .txFull => 7 | .rxAlmostFull => 6

def outputGatewaySid : OutputPort → Nat
  | .rxData => 24 | .rxOutOfBand => 28 | .rxEmpty => 25 | .rxValid => 30
  | .rxLinkdown => 27 | .txFull => 32 | .rxAlmostFull => 23

/-- Local SID after the common 260:279 prefix. -/
def sourceSid : Node → Nat
  | .input port => inputNumber port
  | .convert port => 17 + inputNumber port
  | .gatewayOut port => inputGatewaySid port
  | .terminator port => terminatorSid port
  | .constant port => constantSid port
  | .gatewayIn port => outputGatewaySid port
  | .output port => 34 + outputNumber port

def allNodes : List Node :=
  inputs.map Node.input ++ inputs.map Node.convert ++
  inputs.map Node.gatewayOut ++ inputs.map Node.terminator ++
  outputs.map Node.constant ++ outputs.map Node.gatewayIn ++ outputs.map Node.output

/-- Each non-source node has exactly one predecessor, as in the 29 XML lines. -/
def predecessor : Node → Option Node
  | .input _ => none
  | .constant _ => none
  | .convert port => some (.input port)
  | .gatewayOut port => some (.convert port)
  | .terminator port => some (.gatewayOut port)
  | .gatewayIn port => some (.constant port)
  | .output port => some (.gatewayIn port)

def modelEdges : List (Nat × Nat) := allNodes.filterMap fun node =>
  (predecessor node).map fun previous => (sourceSid previous, sourceSid node)

/-- Independent literal projection of all pinned XML Src/Dst pairs, sorted by
destination. The Python source checker re-extracts and compares this evidence. -/
def sourceEdges : List (Nat × Nat) :=
  [(31,13),(33,14),(34,15),(26,16),(29,17),(1,18),(2,19),(3,20),(4,21),(5,22),
   (6,23),(11,24),(9,25),(18,26),(8,27),(10,28),(19,29),(12,30),(20,31),
   (7,32),(21,33),(22,34),(24,35),(28,36),(25,37),(30,38),(27,39),(32,40),(23,41)]

inductive Value where
  | sample (sample : Sample)
  | word (word : Int)
  | consumed
  deriving DecidableEq

def convertValue (format : Format) : Option Value → Option Value
  | some (.sample sample) => some (.word (convertSample format sample))
  | _ => none

def forwardWord : Option Value → Option Value
  | some (.word word) => some (.word word)
  | _ => none

def consumeWord : Option Value → Option Value
  | some (.word _) => some .consumed
  | _ => none

/-- Every recursive call follows `predecessor`; there are no assumed child
contracts, hidden state updates, external FIFO readings, or forced outputs. -/
def evalFuel (c : Config) (input : Inputs) : Nat → Node → Option Value
  | 0, _ => none
  | fuel + 1, node =>
    match node with
    | .input port => (input port).map Value.sample
    | .constant _ => some (.sample (integerSample 0))
    | .convert port => convertValue (inputFormat c port)
        ((predecessor node).bind (evalFuel c input fuel))
    | .gatewayOut _ => forwardWord ((predecessor node).bind (evalFuel c input fuel))
    | .terminator _ => consumeWord ((predecessor node).bind (evalFuel c input fuel))
    | .gatewayIn port => convertValue (outputFormat c port)
        ((predecessor node).bind (evalFuel c input fuel))
    | .output _ => forwardWord ((predecessor node).bind (evalFuel c input fuel))

def runGraph (c : Config) (input : Inputs) : Node → Option Value := evalFuel c input 4

def readWord : Option Value → Option Int
  | some (.word word) => some word
  | _ => none

structure Observation where
  tick : Nat
  publicOutput : OutputPort → Option Int
  exportedInput : InputPort → Option Int

/-- Public observations include all seven outputs and all five exported HDL
gateway values. The tick tag records the observation event, not an RX packet. -/
def runEvent (c : Config) (tick : Nat) (input : Inputs) : Observation :=
  ⟨tick, fun port => readWord (runGraph c input (.output port)),
    fun port => readWord (runGraph c input (.gatewayOut port))⟩

abbrev State := Unit
def initialState : State := ()
def step (c : Config) (state : State) (tick : Nat) (input : Inputs) : State × Observation :=
  (state, runEvent c tick input)

def runStream (c : Config) (input : Nat → Inputs) (tick : Nat) : Observation :=
  (step c initialState tick (input tick)).2

def runPrefix (c : Config) (input : Nat → Inputs) (count : Nat) : List Observation :=
  (List.range count).map (runStream c input)

theorem graph_shape :
    allNodes.length = 41 ∧ modelEdges.length = 29 ∧
    (allNodes.map sourceSid).Nodup := by decide

theorem graph_node_complete (node : Node) : node ∈ allNodes := by
  cases node with
  | input p | convert p | gatewayOut p | terminator p =>
    cases p <;> decide
  | constant p | gatewayIn p | output p => cases p <;> decide

theorem modelEdges_perm_sourceEdges : modelEdges.Perm sourceEdges := by decide

theorem sourceEdges_sorted :
    sourceEdges.Pairwise (fun a b => decide (a.2 ≤ b.2) = true) := by decide

theorem sourceEdges_destination_unique :
    ∀ a ∈ sourceEdges, ∀ b ∈ sourceEdges, a.2 = b.2 → a = b := by decide

/-- `mergeSort` is evaluated through its library specification: it permutes its
input and returns a list sorted by destination. Destinations are unique, so the
sorted permutation of the model edges is exactly the pinned XML literal. -/
theorem graph_source_wiring :
    modelEdges.mergeSort (fun a b => a.2 ≤ b.2) = sourceEdges := by
  have hp : (modelEdges.mergeSort (fun a b => a.2 ≤ b.2)).Perm sourceEdges :=
    (List.mergeSort_perm _ _).trans modelEdges_perm_sourceEdges
  have hs : (modelEdges.mergeSort (fun a b => a.2 ≤ b.2)).Pairwise
      (fun a b => decide (a.2 ≤ b.2) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (a.2 ≤ b.2))
      (fun a b c hab hbc => by
        have h1 : a.2 ≤ b.2 := by simpa using hab
        have h2 : b.2 ≤ c.2 := by simpa using hbc
        simpa using Nat.le_trans h1 h2)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total a.2 b.2)
      modelEdges
  refine List.Perm.eq_of_pairwise (le := fun a b => decide (a.2 ≤ b.2) = true)
    ?_ hs sourceEdges_sorted hp
  intro a b ha hb hab hba
  have h1 : a.2 ≤ b.2 := by simpa using hab
  have h2 : b.2 ≤ a.2 := by simpa using hba
  exact sourceEdges_destination_unique a (hp.mem_iff.mp ha) b hb (Nat.le_antisymm h1 h2)

theorem sourceSids_perm_range : (allNodes.map sourceSid).Perm (List.range' 1 41) := by
  decide

theorem range_sorted : (List.range' 1 41).Pairwise (fun a b => decide (a ≤ b) = true) := by
  decide

theorem graph_source_identity :
    (allNodes.map sourceSid).mergeSort (· ≤ ·) = List.range' 1 41 := by
  have hp : ((allNodes.map sourceSid).mergeSort (· ≤ ·)).Perm (List.range' 1 41) :=
    (List.mergeSort_perm _ _).trans sourceSids_perm_range
  have hs : ((allNodes.map sourceSid).mergeSort (· ≤ ·)).Pairwise
      (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => by
        have h1 : a ≤ b := by simpa using hab
        have h2 : b ≤ c := by simpa using hbc
        simpa using Nat.le_trans h1 h2)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total a b)
      (allNodes.map sourceSid)
  refine List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true)
    ?_ hs range_sorted hp
  intro a b _ _ hab hba
  have h1 : a ≤ b := by simpa using hab
  have h2 : b ≤ a := by simpa using hba
  exact Nat.le_antisymm h1 h2

theorem all_nodes_evaluate (c : Config) (input : Inputs) :
    (∀ port, runGraph c input (.input port) = (input port).map Value.sample) ∧
    (∀ port, runGraph c input (.convert port) =
      (input port).map (fun sample => .word (convertSample (inputFormat c port) sample))) ∧
    (∀ port, runGraph c input (.gatewayOut port) =
      (input port).map (fun sample => .word (convertSample (inputFormat c port) sample))) ∧
    (∀ port, runGraph c input (.terminator port) = (input port).map (fun _ => .consumed)) ∧
    (∀ port, runGraph c input (.constant port) = some (.sample (integerSample 0))) ∧
    (∀ port, runGraph c input (.gatewayIn port) = some (.word 0)) ∧
    (∀ port, runGraph c input (.output port) = some (.word 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro port; rfl
  · intro port; cases h : input port <;>
      simp [runGraph, evalFuel, predecessor, convertValue, h]
  · intro port; cases h : input port <;>
      simp [runGraph, evalFuel, predecessor, convertValue, forwardWord, h]
  · intro port; cases h : input port <;>
      simp [runGraph, evalFuel, predecessor, convertValue, forwardWord, consumeWord, h]
  · intro port; rfl
  · intro port; simp [runGraph, evalFuel, predecessor, convertValue, zero_converts]
  · intro port; simp [runGraph, evalFuel, predecessor, convertValue, forwardWord, zero_converts]

theorem depth_is_not_latency (c : Config) (input : Inputs) (extra : Nat) (node : Node) :
    evalFuel c input (extra + 4) node = runGraph c input node := by
  cases node <;> simp [runGraph, evalFuel, predecessor, convertValue, forwardWord,
    consumeWord, zero_converts]

end CasperLean.Blocks.Xaui
