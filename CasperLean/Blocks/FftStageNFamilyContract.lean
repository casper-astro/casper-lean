import CasperLean.Core.Ports
import CasperLean.Blocks.FftStageNFamilyConfig
import CasperLean.Blocks.FftStageNFamilyNetwork
import CasperLean.Blocks.ButterflyDirectFamilyContract
import CasperLean.Blocks.ButterflyDirectFamilyTiming

/-!
The source-shaped stage network composes two finite buffers, complementary
muxes, exact clock pipelines, resettable selection and sync counters, and the
accepted executable butterfly. Its public contract replaces storage execution
by input-event/last-writer specifications and uses the independent accepted
butterfly arithmetic relation. No desired child output behavior is assumed.

The Slice selecting the commutator has only graphical position set in the source. A resolved
one-bit selector position is therefore explicit Policy data. Counter/register
startup and reset-over-enable are represented primitive policies, separately
identified from vendor implementation correspondence. No Netlist.run bridge
is asserted for the historical, incomplete FftStageN generator.
-/
namespace Casper.Blocks.FftStageNFamily

/-- Independent destination-first port schedule. The i-th source in a
row drives pin i+1. An empty row is a source node with no incoming pins. -/
def requiredInputs (bram async : Bool) : List (String × List String) :=
  let direct := if bram then "din1/1" else "din0/1"
  let sync := if bram then "dsync2/1" else "dsync0/1"
  [("in1", []), ("in2", []), ("of_in", []), ("sync", []), ("shift", []),
   ("din0", ["in1/1"]), ("dsync0", ["sync/1"]),
   ("counter", [sync] ++ if async then ["bus_expand0/1"] else []),
   ("slice1", ["counter/1"]), ("mux1", ["slice1/1", direct, "delay0/1"]),
   ("mux0", ["slice1/1", "delay0/1", direct]), ("dmux0", ["mux0/1"]),
   ("dsync1", [sync]), ("slice0", ["shift/1"]),
   ("sync_delay", ["dsync1/1"] ++ if async then ["bus_expand1/2"] else []),
   ("butterfly_direct", ["delay1/1", "dmux0/1",
     if async then "logical0/1" else "sync_delay/1", "slice0/1"] ++
       if async then ["delay4/1"] else []),
   ("logical1", ["butterfly_direct/3", "of_in/1"]),
   ("out1", ["butterfly_direct/1"]), ("out2", ["butterfly_direct/2"]),
   ("of", ["logical1/1"]), ("sync_out", ["butterfly_direct/4"])] ++
  (if bram then
    [("dsync2", ["dsync0/1"]), ("din1", ["din0/1"]),
     ("addr0", if async then ["en/1"] else []),
     ("addr1", if async then ["bus_expand1/4"] else []),
     ("delay0", ["addr0/1", "in2/1", if async then "en/1" else "we0/1"]),
     ("delay1", ["addr1/1", "mux1/1", if async then "bus_expand1/1" else "we1/1"])] ++
       if async then [] else [("we0", []), ("we1", [])]
   else
    [("din2", ["in2/1"]), ("dmux1", ["mux1/1"]),
     ("delay0", ["din2/1"] ++ if async then ["den0/1"] else []),
     ("delay1", ["dmux1/1"] ++ if async then ["den1/1"] else [])] ++
       if async then [("den0", ["en/1"]), ("den1", ["bus_expand1/1"])] else []) ++
  if async then
    [("en", []), ("en_replicate0", ["en/1"]), ("bus_expand0", ["en_replicate0/1"]),
     ("en_replicate1", ["bus_expand0/2"]), ("bus_expand1", ["en_replicate1/1"]),
     ("logical0", ["sync_delay/1", "bus_expand1/3"]), ("delay4", ["bus_expand1/3"]),
     ("dvalid", ["butterfly_direct/5"])]
  else []

def requiredWires (bram async : Bool) : List (String × String) :=
  (requiredInputs bram async).flatMap fun row =>
    row.2.zipIdx.map fun (src, i) => (src, row.1 ++ "/" ++ toString (i + 1))

def outputPins (bram async : Bool) (node : String) : List String :=
  let count :=
    if node == "butterfly_direct" then (if async then 5 else 4)
    else if node == "bus_expand1" then (if bram then 4 else 3)
    else if node == "bus_expand0" then 2
    else if ["out1", "out2", "of", "sync_out", "dvalid"].contains node then 0 else 1
  (List.range count).map fun i => node ++ "/" ++ toString (i + 1)

/-- Every block and every physical input pin occurs once. The independent
schedule also excludes extra wires and nonexistent source pins. -/
def GraphComplete (bram async : Bool) (nodes : List String) (wires : List (String × String)) : Prop :=
  nodes.Nodup ∧ (wires.map Prod.snd).Nodup ∧
  nodes.length = (requiredInputs bram async).length ∧
  wires.length = (requiredWires bram async).length ∧
  (∀ row ∈ requiredInputs bram async, row.1 ∈ nodes) ∧
  (∀ edge ∈ requiredWires bram async, edge ∈ wires) ∧
  (∀ edge ∈ wires, edge.1 ∈ nodes.flatMap (outputPins bram async))

theorem generated_graph_complete (p : Parameters) (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    GraphComplete (effectiveBram p) p.async (sourceNodes p) (sourceWires p) := by
  simp only [GraphComplete, sourceNodes, sourceWires, h, ↓reduceIte, storageSourceWires, controlSourceWires]
  cases effectiveBram p <;> cases p.async <;> decide +kernel

theorem public_drivers (c : Config) :
    let edges := sourceWires c.source
    ("butterfly_direct/1", "out1/1") ∈ edges ∧
    ("butterfly_direct/2", "out2/1") ∈ edges ∧
    ("logical1/1", "of/1") ∈ edges ∧
    ("butterfly_direct/4", "sync_out/1") ∈ edges ∧
    (("butterfly_direct/5", "dvalid/1") ∈ edges ↔ c.source.async = true) := by
  have hl := c.positiveLanes
  have hs := c.stageRange
  have h : ¬ (c.source.nInputs = 0 ∨ c.source.fftSize = 0) := by omega
  simp only [sourceWires, h, ↓reduceIte, storageSourceWires, controlSourceWires]
  cases effectiveBram c.source <;> cases c.source.async <;> decide

theorem source_direct_public_wiring (p : Parameters)
    (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    ("butterfly_direct/1", "out1/1") ∈ sourceWires p ∧
    ("butterfly_direct/2", "out2/1") ∈ sourceWires p ∧
    ("butterfly_direct/4", "sync_out/1") ∈ sourceWires p ∧
    ("shift/1", "slice0/1") ∈ sourceWires p ∧
    ("of_in/1", "logical1/2") ∈ sourceWires p := by
  simp [sourceWires, commonSourceWires, h]

theorem source_async_control_wiring (p : Parameters) (ha : p.async = true) :
    ("delay4/1", "butterfly_direct/5") ∈ controlSourceWires p ∧
    ("logical0/1", "butterfly_direct/3") ∈ controlSourceWires p ∧
    ("butterfly_direct/5", "dvalid/1") ∈ controlSourceWires p := by
  simp [controlSourceWires, ha]

structure Policy where
  selectorBit : Nat
  overflowInputWidth : Nat
  deriving DecidableEq

/-- The conventional upper counter bit is an explicit model choice. -/
def conventionalPolicy (c : Config) : Policy :=
  ⟨(stageGap c.source).toNat, c.lanes⟩

structure Input where
  in1 : Nat := 0
  in2 : Nat := 0
  ofIn : Nat := 0
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true
  deriving DecidableEq, Repr, Inhabited

abbrev Output := Casper.ButterflyDirectFamily.Output
abbrev CoefficientData (c : Config) :=
  Casper.ButterflyDirectFamily.TwiddleEnvironment c.butterfly.twiddle

def inputEnable (c : Config) (input : Nat → Input) (t : Nat) : Bool :=
  if c.source.async then (input t).enable else true

def frontEnable (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockDelay (c.fan + c.bram) (inputEnable c input) false
  else fun _ => true

def muxEnable (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockDelay c.mux (frontEnable c input) false else fun _ => true

def backEnable (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockDelay c.fan (muxEnable c input) false else fun _ => true

def frontSync (c : Config) (input : Nat → Input) : Nat → Bool :=
  clockDelay (c.fan + c.bram) (fun t => (input t).sync) false

def phase (c : Config) (input : Nat → Input) : Nat → Nat :=
  counterState (2 * c.depth) (frontSync c input) (frontEnable c input)

def selectedUpper (policy : Policy) (phase : Nat) : Bool :=
  decide (phase / 2 ^ policy.selectorBit % 2 = 1)

def directInput (c : Config) (input : Nat → Input) : Nat → Token :=
  clockDelay (c.fan + c.bram) (tagInput false (fun t => (input t).in1)) zeroToken

def firstBuffer (c : Config) (input : Nat → Input) : Nat → Token :=
  if effectiveBram c.source then
    ram c.depth c.fan c.bram c.busWidth
      (tagInput true (fun t => (input t).in2)) (inputEnable c input)
  else enabledDelay c.depth zeroToken
    (clockDelay c.fan
      (fun t => truncateToken c.busWidth (tagInput true (fun s => (input s).in2) t)) zeroToken)
    (frontEnable c input)

def upperMux (c : Config) (policy : Policy) (input : Nat → Input) : Nat → Token :=
  clockDelay c.mux
    (fun t => if selectedUpper policy (phase c input t) then firstBuffer c input t
      else directInput c input t) zeroToken

def lowerMux (c : Config) (policy : Policy) (input : Nat → Input) : Nat → Token :=
  clockDelay c.mux
    (fun t => if selectedUpper policy (phase c input t) then directInput c input t
      else firstBuffer c input t) zeroToken

def secondBuffer (c : Config) (input : Nat → Input) (upper : Nat → Token) : Nat → Token :=
  if effectiveBram c.source then
    ram c.depth c.fan c.bram c.busWidth upper (muxEnable c input)
  else enabledDelay c.depth zeroToken
    (clockDelay c.fan (fun t => truncateToken c.busWidth (upper t)) zeroToken)
    (backEnable c input)

def syncMuxLatency (c : Config) : Nat :=
  if c.source.async then c.mux else c.mux + c.fan + c.bram

def syncToDelay (c : Config) (input : Nat → Input) : Nat → Bool :=
  clockDelay (syncMuxLatency c) (frontSync c input) false

def syncToButterfly (c : Config) (input : Nat → Input) : Nat → Bool :=
  let count := syncCounter c.depth (syncToDelay c input) (muxEnable c input)
  if c.source.async then
    let due := asyncDue count (syncToDelay c input) (muxEnable c input)
    clockDelay (c.fan + c.bram) (fun t => due t && muxEnable c input t) false
  else fun t => decide (count t = 1)

def enableToButterfly (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockDelay (c.fan + c.bram) (muxEnable c input) false
  else fun _ => true

def shiftToButterfly (c : Config) (input : Nat → Input) (t : Nat) : Bool :=
  decide ((input t).shift / 2 ^ (c.source.fftStage - 1).toNat % 2 = 1)

structure FrontTrace where
  direct : Nat → Token
  first : Nat → Token
  phase : Nat → Nat
  upper : Nat → Token
  lower : Nat → Token
  a : Nat → Token
  b : Nat → Token
  sync : Nat → Bool
  enable : Nat → Bool
  shift : Nat → Bool

def executeFront (c : Config) (policy : Policy) (input : Nat → Input) : FrontTrace :=
  { direct := directInput c input, first := firstBuffer c input, phase := phase c input,
    upper := upperMux c policy input, lower := lowerMux c policy input,
    a := secondBuffer c input (upperMux c policy input),
    b := clockDelay (c.fan + c.bram) (lowerMux c policy input) zeroToken,
    sync := syncToButterfly c input, enable := enableToButterfly c input,
    shift := shiftToButterfly c input }

def butterflyInput (front : FrontTrace) (t : Nat) : Casper.ButterflyDirectFamily.Input :=
  ⟨(front.a t).bits, (front.b t).bits, front.sync t, front.enable t, front.shift t⟩

/-- Independent history specifications for the source control wires. -/
def frontEnableSpec (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockSpec (c.fan + c.bram) (inputEnable c input) false
  else fun _ => true

def muxEnableSpec (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockSpec c.mux (frontEnableSpec c input) false else fun _ => true

def backEnableSpec (c : Config) (input : Nat → Input) : Nat → Bool :=
  if c.source.async then clockSpec c.fan (muxEnableSpec c input) false else fun _ => true

def frontSyncSpec (c : Config) (input : Nat → Input) : Nat → Bool :=
  clockSpec (c.fan + c.bram) (fun t => (input t).sync) false

def phaseSpec (c : Config) (input : Nat → Input) (t : Nat) : Nat :=
  (phaseEvents (frontSyncSpec c input) (frontEnableSpec c input) t).length % (2 * c.depth)

def directSpec (c : Config) (input : Nat → Input) : Nat → Token :=
  clockSpec (c.fan + c.bram) (tagInput false (fun t => (input t).in1)) zeroToken

def firstBufferSpec (c : Config) (input : Nat → Input) : Nat → Token :=
  if effectiveBram c.source then
    ramSpecification c.depth c.fan c.bram c.busWidth
      (tagInput true (fun t => (input t).in2)) (inputEnable c input)
  else enabledDelaySpecification c.depth zeroToken
    (clockSpec c.fan
      (fun t => truncateToken c.busWidth (tagInput true (fun s => (input s).in2) t)) zeroToken)
    (frontEnableSpec c input)

def upperSpec (c : Config) (policy : Policy) (input : Nat → Input) : Nat → Token :=
  clockSpec c.mux
    (fun t => if selectedUpper policy (phaseSpec c input t) then firstBufferSpec c input t
      else directSpec c input t) zeroToken

def lowerSpec (c : Config) (policy : Policy) (input : Nat → Input) : Nat → Token :=
  clockSpec c.mux
    (fun t => if selectedUpper policy (phaseSpec c input t) then directSpec c input t
      else firstBufferSpec c input t) zeroToken

def secondBufferSpec (c : Config) (input : Nat → Input) (upper : Nat → Token) : Nat → Token :=
  if effectiveBram c.source then
    ramSpecification c.depth c.fan c.bram c.busWidth upper (muxEnableSpec c input)
  else enabledDelaySpecification c.depth zeroToken
    (clockSpec c.fan (fun t => truncateToken c.busWidth (upper t)) zeroToken)
    (backEnableSpec c input)

def syncToButterflySpec (c : Config) (input : Nat → Input) : Nat → Bool :=
  let sync := clockSpec (syncMuxLatency c) (frontSyncSpec c input) false
  if c.source.async then
    let due := asyncDueSpec c.depth sync (muxEnableSpec c input)
    clockSpec (c.fan + c.bram) (fun t => due t && muxEnableSpec c input t) false
  else fun t => decide (syncCounterSpecification c.depth sync (muxEnableSpec c input) t = 1)

def frontSpecification (c : Config) (policy : Policy) (input : Nat → Input) : FrontTrace :=
  { direct := directSpec c input, first := firstBufferSpec c input,
    phase := phaseSpec c input, upper := upperSpec c policy input, lower := lowerSpec c policy input,
    a := secondBufferSpec c input (upperSpec c policy input),
    b := clockSpec (c.fan + c.bram) (lowerSpec c policy input) zeroToken,
    sync := syncToButterflySpec c input,
    enable := if c.source.async then clockSpec (c.fan + c.bram) (muxEnableSpec c input) false
      else fun _ => true,
    shift := fun t => decide ((input t).shift / 2 ^ (c.source.fftStage - 1).toNat % 2 = 1) }

theorem enable_wire_contract (c : Config) (input : Nat → Input) :
    frontEnable c input = frontEnableSpec c input ∧
    muxEnable c input = muxEnableSpec c input ∧
    backEnable c input = backEnableSpec c input := by
  simp [frontEnable, frontEnableSpec, muxEnable, muxEnableSpec,
    backEnable, backEnableSpec, clock_function_contract]

theorem front_history_contract (c : Config) (policy : Policy) (input : Nat → Input) :
    executeFront c policy input = frontSpecification c policy input := by
  rcases enable_wire_contract c input with ⟨hfront, hmux, hback⟩
  simp only [executeFront, frontSpecification, directInput, directSpec,
    firstBuffer, firstBufferSpec, phase, phaseSpec, frontSync, frontSyncSpec,
    upperMux, upperSpec, lowerMux, lowerSpec, secondBuffer, secondBufferSpec,
    syncToButterfly, syncToButterflySpec, syncToDelay, enableToButterfly,
    clock_function_contract, enabled_delay_function_contract, ram_history_contract,
    counter_function_contract, async_due_history, hfront, hmux, hback]
  simp only [sync_function_contract]
  rfl

def joinedOverflow (policy : Policy) (input : Nat → Input)
    (child : Nat → Output) (t : Nat) : Option Casper.ButterflyDirectFamily.PackedWord :=
  (child t).overflow.map fun word =>
    ⟨max policy.overflowInputWidth word.width,
      ((input t).ofIn % 2 ^ policy.overflowInputWidth) ||| (word.bits % 2 ^ word.width)⟩

def overflowFill (c : Config) (policy : Policy) : Option Casper.ButterflyDirectFamily.PackedWord :=
  some ⟨max policy.overflowInputWidth
    (Casper.ButterflyDirectFamily.overflowPortWidth c.butterfly.source).toNat, 0⟩

def observe (c : Config) (policy : Policy) (input : Nat → Input)
    (child : Nat → Output) (t : Nat) : Output :=
  { child t with
    overflow := clockDelay 1 (joinedOverflow policy input child)
      (overflowFill c policy) t }

def execute (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) : Nat → Output :=
  observe c policy input (Casper.ButterflyDirectFamily.execute c.butterfly coefficients
    (butterflyInput (executeFront c policy input)))

structure ObservationContract (c : Config) (policy : Policy) (input : Nat → Input)
    (child output : Nat → Output) : Prop where
  out1 : ∀ t, (output t).plus = (child t).plus
  out2 : ∀ t, (output t).minus = (child t).minus
  sync : ∀ t, (output t).sync = (child t).sync
  valid : ∀ t, (output t).valid = (child t).valid
  overflow : ∀ t, (output t).overflow =
    clockSpec 1 (joinedOverflow policy input child) (overflowFill c policy) t

/-- Neither execute nor the storage interpreters occur in this specification.
The internal butterfly relation contains exact quantization, packing, child
coefficient arithmetic, control and timing contracts; it is not a hypothesis. -/
def FamilyContract (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  ∃ child, Casper.ButterflyDirectFamily.FamilyContract c.butterfly coefficients
    (butterflyInput (frontSpecification c policy input)) child ∧
    ObservationContract c policy input child output

theorem observation_contract (c : Config) (policy : Policy) (input : Nat → Input)
    (child : Nat → Output) :
    ObservationContract c policy input child (observe c policy input child) := by
  constructor
  · intro t; rfl
  · intro t; rfl
  · intro t; rfl
  · intro t; rfl
  · intro t; exact clock_contract _ _ _ t

/-- Public model theorem: every successful concrete child configuration,
resolved selector policy, coefficient data and arbitrary unbounded input
history satisfies the independent source-stage composition relation. -/
theorem family_contract (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) : FamilyContract c policy coefficients input
      (execute c policy coefficients input) := by
  let front := butterflyInput (executeFront c policy input)
  refine ⟨Casper.ButterflyDirectFamily.execute c.butterfly coefficients front, ?_, ?_⟩
  · have h := Casper.ButterflyDirectFamily.family_contract c.butterfly coefficients front
    simpa only [front, front_history_contract] using h
  · exact observation_contract c policy input _

theorem resolved_source_contract (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) :
    c.source = p ∧ FamilyContract c policy coefficients input
      (execute c policy coefficients input) :=
  ⟨resolve_source p c resolved, family_contract c policy coefficients input⟩

def run (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (length : Nat) : List Output :=
  (List.range length).map (execute c policy coefficients input)

theorem run_length (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (length : Nat) :
    (run c policy coefficients input length).length = length := by simp [run]

theorem run_prefix (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (length : Nat) :
    run c policy coefficients input (length + 1) =
      run c policy coefficients input length ++ [execute c policy coefficients input length] := by
  simp [run, List.range_succ, List.map_append]

theorem overflow_one_clock_uncompensated (c : Config) (policy : Policy)
    (input : Nat → Input) (child : Nat → Output) (t : Nat) :
    (observe c policy input child (t + 1)).overflow = joinedOverflow policy input child t := by
  change clockDelay 1 (joinedOverflow policy input child) (overflowFill c policy) (t + 1) = _
  exact Casper.ButterflyDirectFamily.pipeline_delivery 1
    (joinedOverflow policy input child) (overflowFill c policy) t

theorem complementary_muxes_preserve_pair (select : Bool) (first second : Token) :
    (if select then first else second, if select then second else first) =
      if select then (first, second) else (second, first) := by cases select <;> rfl

structure Contributors where
  twiddleClock : Nat
  a : Option Origin
  bReal : Option Origin
  bImag : Option Origin
  deriving DecidableEq

def parentContributors (front : FrontTrace)
    (child : Casper.ButterflyDirectFamily.Contributors) : Contributors :=
  ⟨child.twiddleClock, child.a.bind (fun t => (front.a t).origin),
    child.bReal.bind (fun t => (front.b t).origin),
    child.bImag.bind (fun t => (front.b t).origin)⟩

/-- Event identity is computed on tagged storage paths, independently of equal
numeric payloads or numerical errors produced inside the butterfly. -/
def contributors (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (t : Nat) : Option Contributors :=
  let front := executeFront c policy input
  let child := Casper.ButterflyDirectFamily.trace c.butterfly coefficients (butterflyInput front)
  (Casper.ButterflyDirectFamily.contributors c.butterfly child.twiddle t).map
    (parentContributors front)

theorem contributor_history_contract (c : Config) (policy : Policy)
    (coefficients : CoefficientData c) (input : Nat → Input) (t : Nat) :
    contributors c policy coefficients input t =
      let front := frontSpecification c policy input
      let child := Casper.ButterflyDirectFamily.trace c.butterfly coefficients (butterflyInput front)
      (Casper.ButterflyDirectFamily.contributors c.butterfly child.twiddle t).map
        (parentContributors front) := by
  simp only [contributors, front_history_contract]

def arithmeticLatency (c : Config) (coefficients : CoefficientData c) : Nat :=
  Casper.ButterflyDirectFamily.twiddleLatency c.butterfly coefficients +
    Casper.ButterflyDirectFamily.dataTailCycles c.butterfly

/-- Every frontend pair is delivered through the actual selected butterfly,
with exact source identities; no downstream enable/fairness premise is needed. -/
theorem stage_contributor_delivery (c : Config) (policy : Policy)
    (coefficients : CoefficientData c) (input : Nat → Input) (event : Nat) :
    contributors c policy coefficients input (event + arithmeticLatency c coefficients) =
      some ⟨event + Casper.ButterflyDirectFamily.twiddleLatency c.butterfly coefficients,
        ((frontSpecification c policy input).a event).origin,
        ((frontSpecification c policy input).b event).origin,
        ((frontSpecification c policy input).b event).origin⟩ := by
  rw [contributor_history_contract]
  simp only [Casper.ButterflyDirectFamily.trace, Casper.ButterflyDirectFamily.traceAfterTwiddle]
  unfold arithmeticLatency
  rw [← Nat.add_assoc, Casper.ButterflyDirectFamily.no_event_loss]
  rfl

theorem downstream_delivery_injective (c : Config) (coefficients : CoefficientData c)
    (first second : Nat)
    (h : first + arithmeticLatency c coefficients = second + arithmeticLatency c coefficients) :
    first = second := by omega

theorem downstream_delivery_order (c : Config) (coefficients : CoefficientData c)
    (first second : Nat) :
    first + arithmeticLatency c coefficients < second + arithmeticLatency c coefficients ↔
      first < second := by omega

theorem public_data_shape (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (t : Nat) (word : Casper.ButterflyDirectFamily.PackedWord) :
    ((execute c policy coefficients input t).plus = some word →
      word.width = Casper.ButterflyDirectFamily.publicBusWidth c.butterfly ∧
      word.bits < 2 ^ Casper.ButterflyDirectFamily.publicBusWidth c.butterfly) ∧
    ((execute c policy coefficients input t).minus = some word →
      word.width = Casper.ButterflyDirectFamily.publicBusWidth c.butterfly ∧
      word.bits < 2 ^ Casper.ButterflyDirectFamily.publicBusWidth c.butterfly) :=
  Casper.ButterflyDirectFamily.public_data_shape c.butterfly coefficients
    (butterflyInput (executeFront c policy input)) t word

theorem stage_data_delivery (c : Config) (policy : Policy) (coefficients : CoefficientData c)
    (input : Nat → Input) (event : Nat) :
    let childInput := butterflyInput (frontSpecification c policy input)
    let twiddle := Casper.ButterflyDirectFamily.executeTwiddle c.butterfly coefficients childInput
    let twiddleClock := event + Casper.ButterflyDirectFamily.twiddleLatency c.butterfly coefficients
    ∃ result, Casper.ButterflyDirectFamily.SampleContract c.butterfly
        (clockSpec (Casper.ButterflyDirectFamily.selectCycles c.butterfly) (fun t => (childInput t).shift) false
          (twiddleClock + Casper.ButterflyDirectFamily.adderCycles c.butterfly))
        (twiddle twiddleClock).a (twiddle twiddleClock).b result ∧
      (execute c policy coefficients input (event + arithmeticLatency c coefficients)).plus =
        Casper.ButterflyDirectFamily.splitPlus
          (Casper.ButterflyDirectFamily.publicBusWidth c.butterfly) result.data ∧
      (execute c policy coefficients input (event + arithmeticLatency c coefficients)).minus =
        Casper.ButterflyDirectFamily.splitMinus
          (Casper.ButterflyDirectFamily.publicBusWidth c.butterfly) result.data := by
  simpa only [execute, observe, front_history_contract, arithmeticLatency, Nat.add_assoc] using
    Casper.ButterflyDirectFamily.data_delivery c.butterfly coefficients
      (butterflyInput (frontSpecification c policy input)) event

def oneAndTwoInput : Nat → Input :=
  fun t => { in1 := 8, in2 := 16, sync := decide (t = 0), enable := true }

/-- A complete physical-word path through both commutator inputs, the enabled
register buffer and the actual accepted butterfly arithmetic. -/
theorem first_stage_nonzero_execution :
    (execute usefulFirstConfig (conventionalPolicy usefulFirstConfig) () oneAndTwoInput 11).plus =
      some ⟨8, 48⟩ ∧
    (execute usefulFirstConfig (conventionalPolicy usefulFirstConfig) () oneAndTwoInput 11).minus =
      some ⟨8, 240⟩ ∧
    (execute usefulFirstConfig (conventionalPolicy usefulFirstConfig) () oneAndTwoInput 11).valid =
      some (some true) := by decide

theorem first_stage_event_identity_witness :
    contributors usefulFirstConfig (conventionalPolicy usefulFirstConfig) () oneAndTwoInput 11 =
      some ⟨9, some ⟨0, false⟩, some ⟨0, true⟩, some ⟨0, true⟩⟩ := by decide

def witnessConfig (stage : StageClass) (memory async : Bool) : Config :=
  (resolvedWitnessConfig (witnessParameters stage memory async)).get
    (by cases stage <;> cases memory <;> cases async <;> decide +kernel)

def zeroCoefficients : (twiddle : Casper.ButterflyDirectFamily.TwiddleConfig) →
    Casper.ButterflyDirectFamily.TwiddleEnvironment twiddle
  | .passThrough => ()
  | .coeffZero _ => ()
  | .coeffOne _ => ()
  | .quarterTurn _ => ()
  | .stageTwo _ => ()
  | .general _ =>
      { staticWords := fun _ =>
          (⟨0, Casper.CoeffGenFamily.modulus_positive _⟩,
           ⟨0, Casper.CoeffGenFamily.modulus_positive _⟩),
        explicitWords := fun _ _ => (⟨0, Casper.CoeffGenFamily.modulus_positive _⟩,
          ⟨0, Casper.CoeffGenFamily.modulus_positive _⟩),
        tableValues := fun _ => ⟨0, 0, false⟩,
        rotation := fun _ => ⟨0, 0⟩,
        referenceValues := fun _ _ => ⟨0, ⟨0, 0⟩⟩ }

def productiveInput : Nat → Input :=
  fun _ => { in1 := 8, in2 := 16, sync := true, enable := true }

/-- All source memory/interface/twiddle partitions execute a nonzero output.
The general route uses explicit coefficient data, not an assumed twiddle law. -/
theorem all_stage_memory_interface_classes_produce
    (stage : StageClass) (memory async : Bool) :
    let c := witnessConfig stage memory async
    ((execute c (conventionalPolicy c) (zeroCoefficients c.butterfly.twiddle)
      productiveInput 32).plus.map (fun word => decide (word.bits ≠ 0))).getD false = true := by
  cases stage <;> cases memory <;> cases async <;> decide +kernel

/-- Floating arithmetic has no flag-as-error branch. This is a configuration
property, discharged from the actual child rather than an output assumption. -/
theorem float_no_flag (c : Casper.BusAddsubFamily.Config)
    (hf : c.floatingPoint = true) :
    Casper.BusAddsubFamily.NoFlagArithmetic
      (Casper.BusAddsubFamily.compileCircuit c) := by
  intro node hn
  change node ∈ c.lanes.map (fun lane =>
    ⟨lane.aSource, lane.bSource, Casper.BusAddsubFamily.laneArithmetic c lane⟩) at hn
  rcases List.mem_map.mp hn with ⟨lane, _, rfl⟩
  simp [Casper.BusAddsubFamily.laneArithmetic, hf]

open Casper.ButterflyDirectFamily in
theorem floating_sample_present (c : Casper.ButterflyDirectFamily.Config)
    (hf : c.source.floating = true) (shift : Bool) (a b : Nat) :
    (sampleConversion c shift (some a) (some b)).data.isSome = true := by
  have hpFloat : c.plus.floatingPoint = true :=
    (config_plus_metadata c).2.2.2.2.2.trans hf
  have hmFloat : c.minus.floatingPoint = true :=
    (config_minus_metadata c).2.2.2.2.2.trans hf
  obtain ⟨plus, hp⟩ := Casper.BusAddsubFamily.evalBus_present
    (plusCircuit c) (float_no_flag c.plus hpFloat) a b
  obtain ⟨minus, hm⟩ := Casper.BusAddsubFamily.evalBus_present
    (minusCircuit c) (float_no_flag c.minus hmFloat) a b
  obtain ⟨h0, h1⟩ := static_normalizations c
    (by simp [Casper.ButterflyDirectFamily.Dynamic, hf])
  have hc : c.converter = none := by
    cases hcv : c.converter with
    | none => rfl
    | some cv =>
        have fixed := converter_some_is_fixed c cv hcv
        simp [hf] at fixed
  cases shift <;> simp [sampleConversion, hp, hm, h0, h1, hc,
    normalization, finalConversion, concatenate]

open Casper.ButterflyDirectFamily in
theorem floating_downstream_present (c : Casper.ButterflyDirectFamily.Config)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (twiddle : Nat → TwiddleOutput)
    (event : Nat) (hf : c.source.floating = true)
    (ha : (twiddle event).a.isSome = true) (hb : (twiddle event).b.isSome = true) :
    (executeAfterTwiddle c input twiddle (event + dataTailCycles c)).plus.isSome = true ∧
    (executeAfterTwiddle c input twiddle (event + dataTailCycles c)).minus.isSome = true := by
  cases hA : (twiddle event).a with
  | none => simp [hA] at ha
  | some a =>
      cases hB : (twiddle event).b with
      | none => simp [hB] at hb
      | some b =>
          have hd : ((traceAfterTwiddle c input twiddle).data
              (event + dataTailCycles c)).isSome = true := by
            rw [downstream_data_delivery, hA, hB]
            exact floating_sample_present c hf _ a b
          change (splitPlus (publicBusWidth c) ((traceAfterTwiddle c input twiddle).data
              (event + dataTailCycles c))).isSome = true ∧
            (splitMinus (publicBusWidth c) ((traceAfterTwiddle c input twiddle).data
              (event + dataTailCycles c))).isSome = true
          simpa only [splitPlus, splitMinus, Option.isSome_map] using And.intro hd hd

def floatingWitnessConfig (stage : StageClass) (custom memory async : Bool) : Config :=
  (resolvedWitnessConfig (floatingWitness stage custom memory async)).get
    (by cases stage <;> cases custom <;> cases memory <;> cases async <;> decide +kernel)

def floatingOneZeroInput (custom : Bool) : Nat → Input :=
  fun _ =>
    { in1 := if custom then 24 * 2 ^ 7 else 1065353216 * 2 ^ 32
      in2 := 0, sync := true, enable := true }

theorem floating_witness_codes_finite :
    Casper.BusAddsubFamily.floatDecode ⟨3, 4⟩ 24 = .finite 32 ∧
    Casper.BusAddsubFamily.floatDecode ⟨8, 24⟩ 1065353216 =
      .finite ((2 ^ 149 : Nat) : Int) := by decide +kernel

/-- Both histories have admitted real input events; the nonzero operand is not
an initialization artifact. The other operand is the supplied finite zero. -/
theorem floating_front_productive (stage : StageClass) (custom memory async : Bool) :
    let c := floatingWitnessConfig stage custom memory async
    let input := floatingOneZeroInput custom
    let front := executeFront c (conventionalPolicy c) input
    (front.a 32).bits = (input 0).in1 ∧ (front.a 32).origin.isSome = true ∧
      (front.b 32).bits = 0 ∧ (front.b 32).origin.isSome = true := by
  cases stage <;> cases custom <;> cases memory <;> cases async <;> decide +kernel

theorem floating_twiddle_present (stage : StageClass) (custom memory async : Bool) :
    let c := floatingWitnessConfig stage custom memory async
    let coefficients := zeroCoefficients c.butterfly.twiddle
    let childInput := butterflyInput
      (executeFront c (conventionalPolicy c) (floatingOneZeroInput custom))
    let twiddle := Casper.ButterflyDirectFamily.executeTwiddle c.butterfly coefficients childInput
    let time := 32 + Casper.ButterflyDirectFamily.twiddleLatency c.butterfly coefficients
    (twiddle time).a.isSome = true ∧ (twiddle time).b.isSome = true := by
  cases stage <;> cases custom <;> cases memory <;> cases async <;> decide +kernel

/-- Useful finite floating inputs produce both public buses in every selected
twiddle, storage and interface class. The numerical result stays symbolic under
the exact SampleContract, avoiding exhaustive evaluation of standard rounding. -/
theorem all_floating_stage_memory_interface_classes_produce
    (stage : StageClass) (custom memory async : Bool) :
    let c := floatingWitnessConfig stage custom memory async
    let coefficients := zeroCoefficients c.butterfly.twiddle
    let output := execute c (conventionalPolicy c) coefficients (floatingOneZeroInput custom)
      (32 + arithmeticLatency c coefficients)
    output.plus.isSome = true ∧ output.minus.isSome = true := by
  let c := floatingWitnessConfig stage custom memory async
  let coefficients := zeroCoefficients c.butterfly.twiddle
  let childInput := butterflyInput
    (executeFront c (conventionalPolicy c) (floatingOneZeroInput custom))
  have hf : c.butterfly.source.floating = true := by
    cases stage <;> cases custom <;> cases memory <;> cases async <;> decide +kernel
  have ht := floating_twiddle_present stage custom memory async
  have hd := floating_downstream_present c.butterfly childInput
    (Casper.ButterflyDirectFamily.executeTwiddle c.butterfly coefficients childInput)
    (32 + Casper.ButterflyDirectFamily.twiddleLatency c.butterfly coefficients) hf ht.1 ht.2
  simpa only [execute, observe, Casper.ButterflyDirectFamily.execute,
    arithmeticLatency, Nat.add_assoc] using hd

theorem custom_float_nonzero_execution (stage : StageClass) (memory async : Bool) :
    let c := floatingWitnessConfig stage true memory async
    let coefficients := zeroCoefficients c.butterfly.twiddle
    ((execute c (conventionalPolicy c) coefficients (floatingOneZeroInput true)
      (32 + arithmeticLatency c coefficients)).plus.map
        (fun word => decide (word.bits ≠ 0))).getD false = true := by
  cases stage <;> cases memory <;> cases async <;> decide +kernel

theorem stalled_enabled_queue_holds_nonzero :
    enabledDelay 1 zeroToken
      (fun t => ⟨t + 1, some ⟨t, false⟩⟩)
      (fun t => decide (t = 0)) 4 = ⟨1, some ⟨0, false⟩⟩ := by decide

theorem simultaneous_sync_stall_distinguishes_counters :
    let sync := fun t : Nat => decide (t = 0 ∨ t = 2)
    let en := fun t : Nat => decide (t < 2)
    syncCounter 8 sync en 2 = 7 ∧ counterState 16 sync en 2 = 1 ∧
    syncCounter 8 sync en 3 = 7 ∧ counterState 16 sync en 3 = 0 := by decide


/-- Resolve the child through the same normalized mask as the delay network.
This links every specialized result below to this stage and its actual child. -/
theorem child_source (c : Config) :
    c.butterfly.source = butterflyParameters c.source :=
  Casper.ButterflyDirectFamily.resolve_source _ _ c.bfReady

theorem floating_datapath_agrees (c : Config) (hf : c.source.floating = true) :
    c.butterfly.source.inputBitWidth = effectiveWidth c.source ∧
    (Casper.ButterflyDirectFamily.outputBusWidth c.butterfly.source).toNat = c.busWidth ∧
    c.butterfly.source.binPtIn = 0 := by
  rw [child_source]
  by_cases hs : c.source.floatSelection = 2 <;>
    simp [butterflyParameters, effectiveBinPt, Config.busWidth, dataPathWidth, effectiveWidth,
      floatingComponentWidth, exponentBits, fractionBits, Casper.ButterflyDirectFamily.outputBusWidth,
      Casper.ButterflyDirectFamily.outputComponentWidth, Casper.ButterflyDirectFamily.selectedExpWidth,
      Casper.ButterflyDirectFamily.selectedFracWidth, hs, hf, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

theorem stage_data_control_alignment (c : Config) :
    Casper.ButterflyDirectFamily.dataTailCycles c.butterfly =
      Casper.ButterflyDirectFamily.controlTailCycles c.butterfly :=
  Casper.ButterflyDirectFamily.data_control_alignment c.butterfly

/-- The repaired flag bus is delivered through the stage OR one cycle later. -/
theorem stage_floating_flags (c : Config) (hf : c.source.floating = true)
    (d : CoefficientData c) (input : Nat → Input) (policy : Policy) (t : Nat) :
    (execute c policy d input (t + 1)).overflow =
      some ⟨max policy.overflowInputWidth c.lanes, (input t).ofIn % 2 ^ policy.overflowInputWidth⟩ := by
  have h := (Casper.ButterflyDirectFamily.floating_zero_driver c.butterfly
    (by rw [child_source]; exact hf) d (butterflyInput (executeFront c policy input)) t).2
  rw [child_source c] at h
  simp only [execute, observe, clock_contract, clockSpec,
    Casper.ButterflyDirectFamily.clockSpecification, Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel, joinedOverflow, h]
  simp [Config.lanes, butterflyParameters]

open Casper.ButterflyDirectFamily in
theorem stage_generated_dsp48_adders (c : Config) (h : c.butterfly.source.dsp48Adders = true) :
    c.butterfly.plus.implementation = "DSP48 core" ∧ c.butterfly.minus.implementation = "DSP48 core" ∧
    c.butterfly.plus.latency = 2 ∧ c.butterfly.minus.latency = 2 :=
  Casper.ButterflyDirectFamily.generated_dsp48_adders c.butterfly h

open Casper.ButterflyDirectFamily in
theorem stage_fixed_banks_counted (c : Config) (hf : c.butterfly.source.floating = false) :
    (controlTailCycles c.butterfly : Int) = effectiveAddLatency c.butterfly.source +
      2 * max 0 c.butterfly.source.addPipeLatency + Casper.ButterflyDirectFamily.muxLatency c.butterfly.source + c.butterfly.source.convLatency ∧
    controlTailCycles c.butterfly = dataTailCycles c.butterfly :=
  Casper.ButterflyDirectFamily.fixed_banks_counted c.butterfly hf

open Casper.ButterflyDirectFamily in
theorem stage_resolved_error_and_round_even (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    (c.butterfly.source.overflow = "Error" ∨ c.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (c.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  Casper.ButterflyDirectFamily.resolved_error_and_round_even c.butterfly cv hc l hl

open Casper.ButterflyDirectFamily in
theorem stage_resolved_rounding_flag (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.butterfly.converter = some cv) (input : PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  Casper.ButterflyDirectFamily.resolved_rounding_flag c.butterfly cv hc input pre l post layout

open Casper.ButterflyDirectFamily in
theorem stage_delegated_converter_popups (c : Config) (v : BusConvertFamily.Configuration)
    (hv : c.butterfly.converter = some v) :
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow) :=
  Casper.ButterflyDirectFamily.delegated_converter_popups c.butterfly v hv

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem stage_delegated_stage_widths (c : Config) (s : TwiddleStage2.Config)
    (hs : c.butterfly.twiddle = .stageTwo s) (hf : c.butterfly.source.floating = true) :
    let w := outputComponentWidth c.butterfly.source
    (s.widthTail + 1 : Int) = w ∧
    (mungeArgs s.lanes (componentWidth s.raw) false).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (mungeArgs s.lanes (componentWidth s.raw) true).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (negateArgs s.raw).lookup "n_bits_in" = some (.vector (List.replicate s.lanes w)) ∧
    (negateArgs s.raw).lookup "n_vectors" = some (.scalar s.raw.nInputs) ∧
    (parentParams s.raw).lookup "bus_expand" =
      some [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
        ("outputWidth", .scalar (w*s.raw.nInputs)), ("outputBinaryPt", .scalar 0),
        ("outputArithmeticType", .scalar 0)] :=
  Casper.ButterflyDirectFamily.delegated_stage_widths c.butterfly s hs hf

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem stage_delegated_stage_delay (c : Config) (s : TwiddleStage2.Config)
    (hs : c.butterfly.twiddle = .stageTwo s) (input : Nat → Casper.ButterflyDirectFamily.Input) (t : Nat) :
    (s.total : Int) = c.butterfly.source.bramLatency +
      (c.butterfly.source.multLatency + c.butterfly.source.convLatency + effectiveAddLatency c.butterfly.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + c.butterfly.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t :=
  Casper.ButterflyDirectFamily.delegated_stage_delay c.butterfly s hs input t

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_general_widths (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) (hf : c.butterfly.source.floating = true) (u : Casper.ButterflyDirectFamily.Input) :
    let x := generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (outputBusWidth c.butterfly.source).toNat ∧
    (preSplit g.source).widths = .row [outputBusWidth c.butterfly.source,
      outputBusWidth c.butterfly.source + 1 + if c.butterfly.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, outputBusWidth c.butterfly.source] ++ if c.butterfly.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (c.butterfly.source.async = true → unpackEnable side = u.enable) :=
  Casper.ButterflyDirectFamily.delegated_general_widths c.butterfly g hg hf u

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_general_error (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g)
    (he : c.butterfly.source.overflow = "Error" ∨ c.butterfly.source.overflow = "Flag as error") :
    g.overflowCode = 2 ∧
    (c.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (c.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  Casper.ButterflyDirectFamily.delegated_general_error c.butterfly g hg he

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_even_selector (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) (hf : c.butterfly.source.floating = true)
    (hq : c.butterfly.source.quantization = "Round  (unbiased: Even Values)") :
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < c.butterfly.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization c.butterfly.source.nInputs.toNat).linear i) =
          some .roundEven :=
  Casper.ButterflyDirectFamily.delegated_even_selector c.butterfly g hg hf hq

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_post_pipeline (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) :
    (postPipelineLatency g.source : Int) = max 0 c.butterfly.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = c.butterfly.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < c.butterfly.source.addPipeLatency →
      wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) :=
  Casper.ButterflyDirectFamily.delegated_post_pipeline c.butterfly g hg

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_redraw (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) (hf : c.butterfly.source.floating = false)
    (old : BusMultFamily.Params) :
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source :=
  Casper.ButterflyDirectFamily.delegated_redraw c.butterfly g hg hf old

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_shared_memory (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters c.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  Casper.ButterflyDirectFamily.delegated_shared_memory c.butterfly g hg l hl plan raw child hr hmode

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_wide_rom (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.butterfly.twiddle = .general g) :
    g.coefficient.source = coefficientParameters (generalParameters c.butterfly.source) g.rounding ∧
    (∀ o, g.coefficient = .oscillator o → ∀ samples address,
      FeedbackOsc.physicalTable o.child samples address =
        FeedbackOsc.quantizedPair o.childParameters.nBits.toNat
          (samples (FeedbackOsc.burstIndex o.child address)) ∧
        FeedbackOsc.CodeFits o.childParameters.nBits.toNat
          (FeedbackOsc.physicalTable o.child samples address)) ∧
    (∀ l, g.coefficient = .lookup l →
      ∀ plan raw child (hr : Blocks.CosinFamily.resolveRaw raw = .active child),
      l.mode = .cosin plan raw child hr →
      ∀ (coeffs : Blocks.CosinFamily.Coefficients) (k : Fin (Blocks.CosinFamily.lookupDepth child)),
        child.tableBits ≠ 0 → Blocks.CosinFamily.paired child = true → child.format = .fixed →
        (Blocks.CosinFamily.generate child (Blocks.CosinFamily.constructedImages child coeffs)).rom[k.val]? =
          some (Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child false k.val))) *
            2^child.width + Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val))))) :=
  Casper.ButterflyDirectFamily.delegated_wide_rom c.butterfly g hg


/-- The state snapshot version is distinct from each drawing discriminator.
The two comparison results abstract a nonempty matching hash and typed
snapshot equality of the remaining defaults and original arguments. -/
structure StageCache where
  snapshotVersion : Nat
  drawingVersion : Nat
  drawVersion : Nat
  vmcParameterVersion : Nat
  hashMatches : Bool
  sameValues : Bool

def parentHit (s : StageCache) : Bool :=
  s.snapshotVersion == 3 && s.drawingVersion == 1 && s.drawVersion == 2 &&
    s.vmcParameterVersion == 2 && s.hashMatches && s.sameValues

theorem current_state_only (s : StageCache) :
    parentHit s = true ↔ s.snapshotVersion = 3 ∧ s.drawingVersion = 1 ∧
      s.drawVersion = 2 ∧ s.vmcParameterVersion = 2 ∧
      s.hashMatches = true ∧ s.sameValues = true := by
  simp [parentHit, and_assoc]

inductive ChildAction
  | skip | clear | reject | create | replace | retain | redraw | forcedStale
  deriving DecidableEq

/-- A probe describes one direct child after resolving the library link.
Each delay and the butterfly have independent snapshots. A forced wrong
library receives set_param, but no compatible implementation is inferred. -/
structure ChildProbe where
  directCount : Nat
  libraryMatch : Bool
  forceReuse : Bool
  childHit : Bool

def childAction (p : Parameters) (state : StageCache) (probe : ChildProbe) : ChildAction :=
  if parentHit state then .skip
  else if p.nInputs = 0 ∨ p.fftSize = 0 then .clear
  else if ¬validFormat p then .reject
  else if probe.directCount = 0 then .create
  else if 1 < probe.directCount then .reject
  else if !probe.libraryMatch then (if probe.forceReuse then .forcedStale else .replace)
  else if probe.childHit then .retain else .redraw

theorem cached_stage_untouched (p : Parameters) (s : StageCache) (hit : parentHit s = true)
    (q : ChildProbe) : childAction p s q = .skip := by simp [childAction, hit]

theorem stage_miss_paths (c : Config) (s : StageCache) (miss : parentHit s = false)
    (q : ChildProbe) :
    childAction c.source s q =
      if q.directCount = 0 then .create
      else if 1 < q.directCount then .reject
      else if q.libraryMatch then (if q.childHit then .retain else .redraw)
      else if q.forceReuse then .forcedStale else .replace := by
  have hl := c.positiveLanes
  have hs := c.stageRange
  have hn : ¬(c.source.nInputs = 0 ∨ c.source.fftSize = 0) := by omega
  have hf := c.geometry.2.2.2.2.2.1
  cases hm : q.libraryMatch <;> simp [childAction, miss, hn, hf, hm]

/-- A banked wrapper is an independent cache boundary. A newly created
subsystem has no prior private core. On reuse, the core checks its own
version and values even after the outer RAM has missed. -/
inductive BankAction
  | notCalled | create | retain | redraw
  deriving DecidableEq

def privateBankAction (p : Parameters) (wrapper : ChildAction)
    (existsCore : Bool) (coreVersion : Nat) (coreHit : Bool) : BankAction :=
  if effectiveBram p && decide (131072 < delayDepth p) then
    match wrapper with
    | .create | .replace => .create
    | .redraw =>
      if !existsCore then .create
      else if coreVersion == 5 && coreHit then .retain else .redraw
    | _ => .notCalled
  else .notCalled

theorem independent_private_bank (p : Parameters) (hb : effectiveBram p = true)
    (hd : 131072 < delayDepth p) (hit : Bool) :
    privateBankAction p .retain true 5 hit = .notCalled ∧
    privateBankAction p .replace true 5 hit = .create ∧
    privateBankAction p .redraw false 5 hit = .create ∧
    privateBankAction p .redraw true 4 hit = .redraw ∧
    privateBankAction p .redraw true 5 hit = (if hit then .retain else .redraw) := by
  simp [privateBankAction, hb, hd]

theorem child_edits_independent (c : Config) (s : StageCache) (miss : parentHit s = false) :
    childAction c.source s ⟨1, true, false, true⟩ = .retain ∧
    childAction c.source s ⟨1, true, false, false⟩ = .redraw ∧
    childAction c.source s ⟨1, false, true, true⟩ = .forcedStale ∧
    childAction c.source s ⟨1, false, false, true⟩ = .replace ∧
    childAction c.source s ⟨0, false, false, true⟩ = .create := by
  simp [stage_miss_paths c s miss]

end Casper.Blocks.FftStageNFamily

namespace Casper.Blocks.FftStageNFamily
namespace Simulink
open Casper.Simulink

variable (c : Config) (policy : Policy) (coeff : CoefficientData c)

def inputs : Ports :=
  join (bus Bool (packed c.busWidth))
    (join (single (packed policy.overflowInputWidth))
      (join (single (unsignedTy c.source.fftSize.toNat))
        (bus (PLift (c.source.async = true)) flagTy)))

def outputs : Ports :=
  ButterflyDirectFamily.Simulink.resultPorts (ButterflyDirectFamily.publicBusWidth c.butterfly)
    (max policy.overflowInputWidth
      (ButterflyDirectFamily.overflowPortWidth c.butterfly.source).toNat) c.source.async

def encode (x : Casper.Simulink.Stream (inputs c policy)) (t : Nat) : Input :=
  { in1 := ((x t).data (.inl false)).toNat
    in2 := ((x t).data (.inl true)).toNat
    ofIn := ((x t).data (.inr (.inl ()))).toNat
    sync := (x t).sync
    shift := ((x t).data (.inr (.inr (.inl ())))).toNat
    enable := if h : c.source.async then (x t).data (.inr (.inr (.inr ⟨h⟩))) != 0 else true }

def decode (y : Output) : PortFrame (outputs c policy) :=
  ButterflyDirectFamily.Simulink.decode y

def block : SimulinkBlock (inputs c policy) (outputs c policy) :=
  ⟨fun x => decode c policy ∘ execute c policy coeff (encode c policy x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c policy)) :
    ∃ y, FamilyContract c policy coeff (encode c policy x) y ∧
      (block c policy coeff).run x = decode c policy ∘ y :=
  ⟨_, family_contract c policy coeff (encode c policy x), rfl⟩

end Simulink
end Casper.Blocks.FftStageNFamily
