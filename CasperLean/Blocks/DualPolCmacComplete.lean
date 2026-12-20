import CasperLean.Core.Ports
import CasperLean.Blocks.DualPolCmacModel
import CasperLean.Blocks.DualPolCmacSource

namespace Casper.DualPolCmac

/-- The five physical ports. H/L and real/imaginary fields are MSB first. -/
structure Input (c : Config) where
  a1 : BitVec ((c.width + c.width) + (c.width + c.width))
  a2 : BitVec ((c.width + c.width) + (c.width + c.width))
  accIn : BitVec (quadWidth (chainWordWidth c))
  sync : Bool
  validIn : Bool
  deriving DecidableEq, Repr

structure Output (c : Config) where
  accOut : BitVec (quadWidth (resultWordWidth c))
  validOut : Bool
  deriving DecidableEq, Repr

def polarization (c : Config)
    (bus : BitVec ((c.width + c.width) + (c.width + c.width))) (high : Bool) :
    BitVec (c.width + c.width) :=
  if high then (Cmac.Numerics.splitWord (c.width + c.width) bus).1
  else (Cmac.Numerics.splitWord (c.width + c.width) bus).2

/-- Combinational outer wiring: each lane receives its own chain word, every
lane receives sync, and only LH receives the external chain validity. -/
def projectInput (c : Config) (input : Input c) (lane : Lane) : Cmac.Input (childConfig c) :=
  ⟨polarization c input.a1 (aHigh lane), polarization c input.a2 (bHigh lane),
    unpack4 (chainWordWidth c) input.accIn lane, input.sync,
    if lane = .lh then input.validIn else false⟩

def childTrace (c : Config) (input : Nat → Input c) (lane : Lane) :
    Nat → Cmac.Input (childConfig c) := fun t => projectInput c (input t) lane

/-- The concrete source plan is read by slot from the checked source inventory. -/
def sourceRow (lane : Lane) : Nat × Nat × Nat × Nat :=
  Source.laneRoutes.getD (laneIndex lane) (0, 0, 0, 0)

def sourceSid : Lane → Nat
  | .hh => 858 | .ll => 927 | .hl => 855 | .lh => 856

def sourceLaneAt (slot : Nat) : Lane :=
  (lanes.find? (fun lane => decide ((sourceRow lane).2.2.2 = slot))).getD .hh

def sourcePublicValidLane : Lane :=
  (lanes.find? (fun lane => decide
    (Source.incoming Source.parentWires (Source.endpoint 844 1) =
      [Source.endpoint (sourceRow lane).1 2]))).getD .hh

theorem source_lane_plan (lane : Lane) :
    sourceRow lane = (sourceSid lane,
      if aHigh lane then 0 else 1, if bHigh lane then 0 else 1, laneIndex lane) := by
  cases lane <;> decide

theorem source_lane_at (lane : Lane) : sourceLaneAt (laneIndex lane) = lane := by
  cases lane <;> decide

theorem source_public_valid_lane : sourcePublicValidLane = .lh := by decide

/-- A second projection interprets the checked lane table and actual valid
input edges. Its refinement prevents source facts and execution routing from
being disconnected inventories. -/
def wiredInput (c : Config) (input : Input c) (lane : Lane) : Cmac.Input (childConfig c) :=
  ⟨polarization c input.a1 (decide ((sourceRow lane).2.1 = 0)),
    polarization c input.a2 (decide ((sourceRow lane).2.2.1 = 0)),
    unpack4 (chainWordWidth c) input.accIn (sourceLaneAt (sourceRow lane).2.2.2),
    input.sync,
    if Source.incoming Source.parentWires (Source.endpoint (sourceRow lane).1 5) =
        [Source.endpoint 819 1] then input.validIn else false⟩

theorem wired_input_refines_projection (c : Config) (input : Input c) (lane : Lane) :
    wiredInput c input lane = projectInput c input lane := by
  cases lane <;> rfl

theorem source_generated_parameters (c : Config) :
    (childConfig c).aPoint = Source.childInputPoint c.binPtIn ∧
    (childConfig c).bPoint = Source.childInputPoint c.binPtIn ∧
    (componentWidth c : Int) = Source.childOutputWidth c.width (Cmac.bitGrowth c.accLen) ∧
    Cmac.outputPoint (childConfig c) = Source.childOutputPoint c.width c.binPtIn := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [componentWidth, Source.childOutputWidth]
    omega
  · simp only [Cmac.outputPoint, Cmac.productPoint, Cmac.chainPoint, childConfig,
      Source.childOutputPoint, Source.childProductPoint, Source.childInputPoint,
      Source.childChainPoint]
    congr 1 <;> omega

def sourceASlice : Lane → Nat
  | .hh => 824 | .ll => 829 | .hl => 832 | .lh => 835
def sourceBSlice : Lane → Nat
  | .hh => 825 | .ll => 830 | .hl => 833 | .lh => 826
def sourceChainSlice : Lane → Nat
  | .hh => 828 | .ll => 831 | .hl => 834 | .lh => 827

/-- The execution-plan row is tied to the actual individual input, slice,
child, shared-sync and concat edges, rather than a freestanding lane table. -/
theorem source_plan_edges (lane : Lane) :
    Source.incoming Source.parentWires (Source.endpoint (sourceSid lane) 1) =
      [Source.endpoint (sourceASlice lane) 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceASlice lane) 1) =
      [Source.endpoint 815 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceSid lane) 2) =
      [Source.endpoint (sourceBSlice lane) 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceBSlice lane) 1) =
      [Source.endpoint 816 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceSid lane) 3) =
      [Source.endpoint (sourceChainSlice lane) 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceChainSlice lane) 1) =
      [Source.endpoint 817 1] ∧
    Source.incoming Source.parentWires (Source.endpoint (sourceSid lane) 4) =
      [Source.endpoint 818 1] ∧
    Source.incoming Source.parentWires (Source.endpoint 820 (laneIndex lane + 1)) =
      [Source.endpoint (sourceSid lane) 1] := by
  cases lane <;> decide

theorem source_plan_input_slices (lane : Lane) :
    (sourceASlice lane, "2*n_bits_in", if aHigh lane then "0" else "-2*n_bits_in") ∈ Source.sliceExpressions ∧
    (sourceBSlice lane, "2*n_bits_in", if bHigh lane then "0" else "-2*n_bits_in") ∈ Source.sliceExpressions := by
  cases lane <;> decide

def acceptedNodeName (sid : Nat) : String :=
  ((Cmac.Source.parentNodes.find? (fun n => decide (n.sid = sid))).map (·.name)).getD ""

def acceptedNodes : List Source.NamedNode :=
  Cmac.Source.parentNodes.map (fun n => ⟨n.name, n.kind, n.inputs, n.outputs⟩)

def acceptedWires : List Source.NamedWire :=
  Cmac.Source.parentWires.map (fun w =>
    ⟨⟨acceptedNodeName w.src.sid, w.src.port⟩, ⟨acceptedNodeName w.dst.sid, w.dst.port⟩⟩)

/-- The direct source template is exactly the accepted child's represented
graph after SID-to-name normalization. Two-way membership and uniqueness make
the comparison insensitive only to list order, never to a missing or extra edge. -/
theorem accepted_child_template_bridge :
    acceptedNodes.length = 19 ∧ acceptedWires.length = 21 ∧
    acceptedNodes.Nodup ∧ acceptedWires.Nodup ∧
    acceptedNodes.all (fun n => Source.canonicalChild.nodes.contains n) = true ∧
    Source.canonicalChild.nodes.all (fun n => acceptedNodes.contains n) = true ∧
    acceptedWires.all (fun w => Source.canonicalChild.wires.contains w) = true ∧
    Source.canonicalChild.wires.all (fun w => acceptedWires.contains w) = true := by decide

abbrev Startup (c : Config) := Lane → Cmac.Startup (childConfig c)
abbrev State (c : Config) :=
  Lane → Cmac.History.CircuitState (componentWidth c) (Cmac.Output (childConfig c))

/-- Four independent executable generated CMAC circuits. The outer block has
no additional registers. Initial child data contents are arbitrary and independent. -/
def run (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : State c :=
  fun lane => Cmac.run (childConfig c) (initial lane) (childTrace c input lane) t

def collect (c : Config) (output : Lane → Cmac.Output (childConfig c)) : Output c :=
  ⟨pack4 (fun lane => (output lane).accOut), (output .lh).validOut⟩

def execute (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  collect c (fun lane => Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) t)

def wiredCollect (c : Config) (output : Lane → Cmac.Output (childConfig c)) : Output c :=
  ⟨pack4 (fun lane => (output (sourceLaneAt (laneIndex lane))).accOut),
    (output sourcePublicValidLane).validOut⟩

theorem wired_collect_refines (c : Config) (output : Lane → Cmac.Output (childConfig c)) :
    wiredCollect c output = collect c output := by
  simp only [wiredCollect, collect, source_lane_at, source_public_valid_lane]

def runWired (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : State c :=
  fun lane => Cmac.run (childConfig c) (initial lane) (fun k => wiredInput c (input k) lane) t

def executeWired (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  wiredCollect c (fun lane => (runWired c initial input t lane).mux.stage1)

theorem source_execution_refines_run (c : Config) (initial : Startup c) (input : Nat → Input c) :
    runWired c initial input = run c initial input := by
  funext t lane
  change Cmac.run (childConfig c) (initial lane) (fun k => wiredInput c (input k) lane) t =
    Cmac.run (childConfig c) (initial lane) (childTrace c input lane) t
  apply congrArg (fun trace => Cmac.run (childConfig c) (initial lane) trace t)
  funext k
  exact wired_input_refines_projection c (input k) lane

theorem source_execution_refines_execute (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) : executeWired c initial input t = execute c initial input t := by
  simp only [executeWired, wired_collect_refines, source_execution_refines_run]
  rfl

theorem execution_observes_state (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    execute c initial input t = collect c (fun lane => (run c initial input t lane).mux.stage1) := by rfl

/-- Public mathematical specification is the independent mathematical CMAC
sum/control specification in each polarization, followed by the source concat.
It calls neither wrapper/child execute nor wrapper/child run. -/
def specification (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  collect c (fun lane => Cmac.specification (childConfig c) (initial lane) (childTrace c input lane) t)

def resetStream (c : Config) (input : Nat → Input c) : Nat → Bool :=
  Cmac.History.boundary c.accLen
    (Cmac.History.delayBool (latency c - 1) (fun t => (input t).sync))

def specifiedReset (c : Config) (input : Nat → Input c) : Nat → Bool :=
  Cmac.History.boundarySpec c.accLen (fun t =>
    if t < latency c - 1 then false else (input (t - (latency c - 1))).sync)

theorem child_reset_shared (c : Config) (input : Nat → Input c) (lane : Lane) :
    Cmac.resetStream (childConfig c) (childTrace c input lane) = resetStream c input := by rfl

theorem child_specified_reset_shared (c : Config) (input : Nat → Input c) (lane : Lane) :
    Cmac.specifiedReset (childConfig c) (childTrace c input lane) = specifiedReset c input := by rfl

theorem reset_refines_specification (c : Config) (input : Nat → Input c) :
    resetStream c input = specifiedReset c input := by
  exact Cmac.reset_refines_specification (childConfig c) (childTrace c input .lh)

theorem public_output_contract (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    execute c initial input (t + 2) = specification c initial input t := by
  have h : (fun lane => Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) (t + 2)) =
      (fun lane => Cmac.specification (childConfig c) (initial lane) (childTrace c input lane) t) := by
    funext lane
    exact Cmac.public_output_contract (childConfig c) (initial lane) (childTrace c input lane) t
  exact congrArg (collect c) h

theorem wired_public_contract (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    executeWired c initial input (t + 2) = specification c initial input t := by
  rw [source_execution_refines_execute, public_output_contract]

theorem state_contract (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    (run c initial input t lane).realAcc = BitVec.ofInt (componentWidth c)
      (Cmac.specifiedSums (childConfig c) (initial lane) (childTrace c input lane) t).1 ∧
    (run c initial input t lane).imagAcc = BitVec.ofInt (componentWidth c)
      (Cmac.specifiedSums (childConfig c) (initial lane) (childTrace c input lane) t).2 := by
  exact Cmac.state_contract (childConfig c) (initial lane) (childTrace c input lane) t

/-- Exact old-state transition: the boundary loads the current product into
the accumulator while the output mux selects the pre-update accumulated word. -/
theorem state_transition_contract (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    run c initial input (t + 1) lane =
      Cmac.History.circuitStep (Cmac.localOutput (childConfig c)) (run c initial input t lane)
        (resetStream c input t)
        (Cmac.products (childConfig c) (initial lane) (childTrace c input lane) t)
        (Cmac.forwardOutput (childConfig c) (projectInput c (input t) lane)) := by
  simp only [run, Cmac.run_refines_components]
  rfl

theorem mux_register_alignment (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    (run c initial input (t + 1) lane).mux.stage1 = (run c initial input t lane).mux.stage0 := by
  rw [state_transition_contract]
  rfl

theorem mux_state_contract (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    (run c initial input (t + 1) lane).mux.stage0 =
        Cmac.specification (childConfig c) (initial lane) (childTrace c input lane) t ∧
    (run c initial input (t + 2) lane).mux.stage1 =
        Cmac.specification (childConfig c) (initial lane) (childTrace c input lane) t := by
  have output := Cmac.public_output_contract (childConfig c) (initial lane) (childTrace c input lane) t
  refine ⟨?_, output⟩
  have alignment := mux_register_alignment c initial input (t + 1) lane
  have aligned : (run c initial input (t + 2) lane).mux.stage1 =
      (run c initial input (t + 1) lane).mux.stage0 := by simpa [Nat.add_assoc] using alignment
  exact aligned.symm.trans output

theorem startup_contract (c : Config) (initial : Startup c) (input : Nat → Input c) :
    execute c initial input 0 = collect c (fun lane => (initial lane).mux1) ∧
    execute c initial input 1 = collect c (fun lane => (initial lane).mux0) := by
  constructor
  · apply congrArg (collect c)
    funext lane
    exact (Cmac.startup_contract (childConfig c) (initial lane) (childTrace c input lane)).1
  · apply congrArg (collect c)
    funext lane
    exact (Cmac.startup_contract (childConfig c) (initial lane) (childTrace c input lane)).2

theorem unpack_execute (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    unpack4 (resultWordWidth c) (execute c initial input t).accOut lane =
      (Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) t).accOut := by
  exact congrFun (split_pack4 (w := resultWordWidth c)
    (fun lane => (Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) t).accOut)) lane

def decodeOutput (c : Config) (output : Output c) (lane : Lane) : Int × Int :=
  Cmac.decodeComplex (Cmac.splitWord (Cmac.outputWidth (childConfig c))
    (unpack4 (resultWordWidth c) output.accOut lane))

theorem decode_execute (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : Lane) :
    decodeOutput c (execute c initial input t) lane =
      Cmac.decodeOutput (childConfig c)
        (Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) t) := by
  unfold decodeOutput
  rw [unpack_execute]
  rfl

structure FamilyContract (c : Config) (initial : Startup c) (input : Nat → Input c) : Prop where
  all_outputs : ∀ t, execute c initial input (t + 2) = specification c initial input t
  all_states : ∀ t lane,
    (run c initial input t lane).realAcc = BitVec.ofInt (componentWidth c)
      (Cmac.specifiedSums (childConfig c) (initial lane) (childTrace c input lane) t).1 ∧
    (run c initial input t lane).imagAcc = BitVec.ofInt (componentWidth c)
      (Cmac.specifiedSums (childConfig c) (initial lane) (childTrace c input lane) t).2
  startup : execute c initial input 0 = collect c (fun lane => (initial lane).mux1) ∧
    execute c initial input 1 = collect c (fun lane => (initial lane).mux0)
  control : ∀ lane t, Cmac.resetStream (childConfig c) (childTrace c input lane) t =
    specifiedReset c input t
  products : ∀ lane t, Cmac.products (childConfig c) (initial lane) (childTrace c input lane) t =
    Cmac.specifiedProducts (childConfig c) (initial lane) (childTrace c input lane) t

/-- Unconditional all-clock theorem over the represented circuit, including
arbitrary startup and histories. Legal identifies the resolved-model admissible subset. -/
theorem family_contract (c : Config) (initial : Startup c) (input : Nat → Input c) :
    FamilyContract c initial input := by
  refine ⟨public_output_contract c initial input, state_contract c initial input,
    startup_contract c initial input, ?_, ?_⟩
  · intro lane t
    exact congrFun (Cmac.reset_refines_specification (childConfig c) (childTrace c input lane)) t
  · intro lane t
    exact congrFun (Cmac.product_refines_specification (childConfig c)
      (initial lane) (childTrace c input lane)) t

theorem run_prefix (c : Config) (initial : Startup c) (a b : Nat → Input c) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : run c initial a t = run c initial b t := by
  funext lane
  apply Cmac.run_prefix
  intro k hk
  unfold childTrace
  rw [same k hk]

theorem execute_prefix (c : Config) (initial : Startup c) (a b : Nat → Input c) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : execute c initial a t = execute c initial b t := by
  rw [execution_observes_state, execution_observes_state, run_prefix c initial a b t same]

/-- Every lane is selected locally at the same boundary, including the three
whose valid outputs are intentionally terminated in the source graph. -/
theorem synchronized_local_selection (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (selected : resetStream c input t = true) (lane : Lane) :
    (Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) (t + 2)).validOut = true := by
  exact Cmac.local_boundary_valid (childConfig c) (initial lane) (childTrace c input lane) t selected

theorem valid_formula (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    (execute c initial input (t + 2)).validOut =
      if specifiedReset c input t then true else (input t).validIn := by
  change (Cmac.execute (childConfig c) (initial .lh) (childTrace c input .lh) (t + 2)).validOut = _
  rw [Cmac.public_output_contract]
  unfold Cmac.specification
  simp only [child_specified_reset_shared]
  split <;> simp_all [childTrace, projectInput]

theorem local_boundary_valid (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (selected : resetStream c input t = true) :
    (execute c initial input (t + 2)).validOut = true := by
  exact synchronized_local_selection c initial input t selected .lh

theorem chain_valid_routing (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (chain : resetStream c input t = false) (lane : Lane) :
    (Cmac.execute (childConfig c) (initial lane) (childTrace c input lane) (t + 2)).validOut =
      if lane = .lh then (input t).validIn else false := by
  rw [Cmac.chain_slot_contract (childConfig c) (initial lane) (childTrace c input lane) t chain]
  rfl

def chainDecoded (c : Config) (input : Input c) (lane : Lane) : Int × Int :=
  Cmac.decodeComplex (Cmac.splitWord (componentWidth c)
    (unpack4 (chainWordWidth c) input.accIn lane))

theorem chain_slot_decoded_scaled (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (chain : resetStream c input t = false) (lane : Lane) :
    decodeOutput c (execute c initial input (t + 2)) lane =
      ((chainDecoded c (input t) lane).1 * 2 ^ Cmac.chainShift (childConfig c),
       (chainDecoded c (input t) lane).2 * 2 ^ Cmac.chainShift (childConfig c)) := by
  rw [decode_execute,
    Cmac.chain_slot_contract (childConfig c) (initial lane) (childTrace c input lane) t chain]
  have result := Cmac.Numerics.chain_packed_decode (childConfig c)
    (Cmac.splitWord (componentWidth c) (unpack4 (chainWordWidth c) (input t).accIn lane))
  simpa [Cmac.decodeOutput, Cmac.forwardOutput, childTrace, projectInput, chainDecoded,
    Cmac.decodeComplex, Cmac.Numerics.splitWord, Cmac.splitWord,
    Cmac.accumulatorWidth, componentWidth, childConfig] using result

theorem chain_slot_decoded (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1)
    (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (chain : resetStream c input t = false) (lane : Lane) :
    decodeOutput c (execute c initial input (t + 2)) lane = chainDecoded c (input t) lane := by
  rw [chain_slot_decoded_scaled c initial input t chain lane, child_chain_shift c hbp]
  simp

/-- Neither chain payload nor valid metadata can seed, enable, stall, or reset
any arithmetic accumulator, for any clock or arbitrary control history. -/
theorem valid_chain_independent_state (c : Config) (initial : Startup c)
    (input : Nat → Input c) (chain : Nat → BitVec (quadWidth (chainWordWidth c)))
    (valid : Nat → Bool) (t : Nat) (lane : Lane) :
    let altered := fun k => {input k with accIn := chain k, validIn := valid k}
    (run c initial altered t lane).realAcc = (run c initial input t lane).realAcc ∧
    (run c initial altered t lane).imagAcc = (run c initial input t lane).imagAcc := by
  dsimp
  have a := state_contract c initial (fun k => {input k with accIn := chain k, validIn := valid k}) t lane
  have b := state_contract c initial input t lane
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem sync_to_local_delivery (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (pulse : (input t).sync = true) :
    (execute c initial input (t + (latency c - 1) + 2 + 2)).validOut = true := by
  exact Cmac.sync_to_local_delivery (childConfig c) (initial .lh) (childTrace c input .lh) t pulse

/-- Independent exact signed complex product in the polarization named by lane. -/
def inputVisibility (c : Config) (input : Input c) (lane : Lane) : Int × Int :=
  Cmac.visibility
    (Cmac.decodeComplex (Cmac.splitWord c.width (polarization c input.a1 (aHigh lane))))
    (Cmac.decodeComplex (Cmac.splitWord c.width (polarization c input.a2 (bHigh lane))))

def inputWindow (c : Config) (input : Nat → Input c) (lane : Lane) (first length : Nat) : Int × Int :=
  (Cmac.History.intervalSum (fun t => (inputVisibility c (input t) lane).1) first length,
   Cmac.History.intervalSum (fun t => (inputVisibility c (input t) lane).2) first length)

theorem child_visibility (c : Config) (input : Input c) (lane : Lane) :
    Cmac.inputVisibility (childConfig c) (projectInput c input lane) = inputVisibility c input lane := by rfl

theorem child_window (c : Config) (input : Nat → Input c) (lane : Lane) (first length : Nat) :
    Cmac.inputWindow (childConfig c) (childTrace c input lane) first length =
      inputWindow c input lane first length := by rfl

theorem child_latency (c : Config) : Cmac.productLatency (childConfig c) = latency c := by rfl

theorem child_period (c : Config) : (childConfig c).accLen = c.accLen := by rfl

theorem input_product_no_loss (c : Config) (h : Legal c) (input : Input c) (lane : Lane) :
    Cmac.inputProduct (childConfig c) (projectInput c input lane) = inputVisibility c input lane := by
  exact Cmac.input_product_no_loss (childConfig c) (child_legal c h) (projectInput c input lane)

theorem input_product_delivery (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) (lane : Lane) :
    Cmac.products (childConfig c) (initial lane) (childTrace c input lane) (t + latency c) =
      inputVisibility c (input t) lane := by
  unfold Cmac.products
  rw [child_latency, Cmac.pipeline_delivery]
  exact input_product_no_loss c h (input t) lane

theorem window_encoding_exact (c : Config) (h : Legal c) (input : Nat → Input c)
    (lane : Lane) (first length : Nat) (bound : length ≤ c.accLen) :
    (BitVec.ofInt (componentWidth c) (inputWindow c input lane first length).1).toInt =
        (inputWindow c input lane first length).1 ∧
    (BitVec.ofInt (componentWidth c) (inputWindow c input lane first length).2).toInt =
        (inputWindow c input lane first length).2 := by
  exact Cmac.input_window_encoding_exact (childConfig c) (child_legal c h)
    (childTrace c input lane) first length bound

/-- All four physical result words decode to their respective original-input
visibility sums. A sync at start defines frames strictly after that input clock.
The only schedule premise is no later sync; validity and chain data are arbitrary. -/
theorem after_sync_decoded_scaled_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (start : Nat) (pulse : (input start).sync = true)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (frame : Nat) :
    (execute c initial input (start + latency c + c.accLen * (frame + 1) + 3)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (start + latency c + c.accLen * (frame + 1) + 3)) lane =
      ((inputWindow c input lane (start + 1 + c.accLen * frame) c.accLen).1 *
         2 ^ Cmac.localShift (childConfig c),
       (inputWindow c input lane (start + 1 + c.accLen * frame) c.accLen).2 *
         2 ^ Cmac.localShift (childConfig c)) := by
  have result (lane : Lane) := Cmac.after_sync_decoded_contract (childConfig c) (child_legal c h)
    (initial lane) (childTrace c input lane) start pulse quiet frame
  refine ⟨(result .lh).1, ?_⟩
  intro lane
  rw [decode_execute]
  simpa only [child_latency, child_period, child_window] using (result lane).2.1

theorem after_sync_decoded_contract (c : Config) (h : Legal c)
    (hbp : c.binPtIn = (c.width : Int) - 1) (initial : Startup c)
    (input : Nat → Input c) (start : Nat) (pulse : (input start).sync = true)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (frame : Nat) :
    (execute c initial input (start + latency c + c.accLen * (frame + 1) + 3)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (start + latency c + c.accLen * (frame + 1) + 3)) lane =
      inputWindow c input lane (start + 1 + c.accLen * frame) c.accLen := by
  obtain ⟨hv, hd⟩ := after_sync_decoded_scaled_contract c h initial input start pulse quiet frame
  refine ⟨hv, fun lane => ?_⟩
  rw [hd lane, child_local_shift c hbp]
  simp

/-- Arbitrary repeated sync may shorten windows. The latest reset and pipeline
fill identify the exact contributing interval, and its length bound/no-wrap
property are conclusions, not arithmetic or scheduler assumptions. -/
theorem arbitrary_sync_decoded_scaled_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : resetStream c input t = true)
    (latest : Cmac.History.lastReset (resetStream c input) t = some first)
    (filled : latency c ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (execute c initial input (t + 2)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (t + 2)) lane =
      ((inputWindow c input lane (first - latency c) (t - first)).1 *
         2 ^ Cmac.localShift (childConfig c),
       (inputWindow c input lane (first - latency c) (t - first)).2 *
         2 ^ Cmac.localShift (childConfig c)) := by
  have result (lane : Lane) := Cmac.arbitrary_sync_decoded_contract (childConfig c) (child_legal c h)
    (initial lane) (childTrace c input lane) t first selected latest filled
  refine ⟨(result .lh).1, (result .lh).2.1, (result .lh).2.2.1, ?_⟩
  intro lane
  rw [decode_execute]
  simpa only [child_latency, child_window] using (result lane).2.2.2

theorem arbitrary_sync_decoded_contract (c : Config) (h : Legal c)
    (hbp : c.binPtIn = (c.width : Int) - 1) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : resetStream c input t = true)
    (latest : Cmac.History.lastReset (resetStream c input) t = some first)
    (filled : latency c ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (execute c initial input (t + 2)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (t + 2)) lane =
      inputWindow c input lane (first - latency c) (t - first) := by
  obtain ⟨hp, hl, hv, hd⟩ := arbitrary_sync_decoded_scaled_contract c h initial input t first
    selected latest filled
  refine ⟨hp, hl, hv, fun lane => ?_⟩
  rw [hd lane, child_local_shift c hbp]
  simp

def frameInputClock (c : Config) (start frame : Nat) (slot : Fin c.accLen) : Nat :=
  start + 1 + c.accLen * frame + slot.val

def frameOutputClock (c : Config) (start frame : Nat) : Nat :=
  start + latency c + c.accLen * (frame + 1) + 3

theorem frame_input_identity (c : Config) (hn : 0 < c.accLen) (start f g : Nat)
    (i j : Fin c.accLen) :
    frameInputClock c start f i = frameInputClock c start g j ↔ f = g ∧ i = j := by
  exact Cmac.frame_input_identity (childConfig c) hn start f g i j

theorem lane_event_identity (c : Config) (hn : 0 < c.accLen) (start f g : Nat)
    (i j : Fin c.accLen) (a b : Lane) :
    (a, frameInputClock c start f i) = (b, frameInputClock c start g j) ↔
      a = b ∧ f = g ∧ i = j := by
  rw [Prod.mk.injEq, frame_input_identity c hn]

theorem frame_input_order (c : Config) (start frame : Nat) (i j : Fin c.accLen) :
    frameInputClock c start frame i < frameInputClock c start frame j ↔ i.val < j.val := by
  exact Cmac.frame_input_order (childConfig c) start frame i j

theorem frame_input_total (c : Config) (hn : 0 < c.accLen) (start t : Nat) (later : start < t) :
    ∃ frame, ∃ slot : Fin c.accLen, frameInputClock c start frame slot = t := by
  exact Cmac.frame_input_total (childConfig c) hn start t later

theorem frame_output_order (c : Config) (hn : 0 < c.accLen) (start f g : Nat) :
    frameOutputClock c start f < frameOutputClock c start g ↔ f < g := by
  exact Cmac.frame_output_order (childConfig c) hn start f g

/-- Every arbitrary sync history produces local valid outputs beyond every
deadline. No output promise, no input-valid restriction and no fairness premise. -/
theorem all_sync_local_progress (c : Config) (initial : Startup c) (input : Nat → Input c)
    (hn : 0 < c.accLen) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      (execute c initial input (t + 2)).validOut = true := by
  exact Cmac.all_sync_local_progress (childConfig c) (initial .lh) (childTrace c input .lh) hn deadline

/-- Progress identifies a local integration boundary, so incoming chain-valid
cannot masquerade as the promised production event. -/
theorem local_event_progress (c : Config) (initial : Startup c) (input : Nat → Input c)
    (hn : 0 < c.accLen) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧ resetStream c input t = true ∧
      (execute c initial input (t + 2)).validOut = true := by
  obtain ⟨gap, positive, bounded, pulse⟩ := Cmac.History.boundary_within_period c.accLen hn
    (Cmac.History.delayBool (latency c - 1) (fun t => (input t).sync)) deadline
  refine ⟨deadline + gap, by omega, by omega, pulse, ?_⟩
  exact local_boundary_valid c initial input (deadline + gap) pulse

def zeroInput (c : Config) : Input c := ⟨0, 0, 0, false, false⟩
def zeroStartup (c : Config) : Startup c := fun _ => Cmac.zeroStartup (childConfig c)

theorem productive_witness (n width m d : Nat) (point : Int) (i : Cmac.MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) (hlo : 0 ≤ point) (hhi : point ≤ (width + 1 : Int))
    (deadline : Nat) :
    Legal (witnessConfig n width m d point i) ∧
    ∃ t, deadline < t ∧ t ≤ deadline + n ∧
      (execute (witnessConfig n width m d point i) (zeroStartup _)
        (fun _ => zeroInput _) (t + 2)).validOut = true := by
  exact ⟨legal_witness n width m d point i hn hl hlo hhi,
    all_sync_local_progress (witnessConfig n width m d point i)
      (zeroStartup _) (fun _ => zeroInput _) hn deadline⟩

def stagedStartup (c : Config) (initial : Startup c)
    (four : Lane → Nat → (Int × Int) × (Int × Int))
    (add : Lane → Nat → Int × Int) : Startup c :=
  fun lane => Cmac.stagedStartup (childConfig c) (initial lane) (four lane) (add lane)

def runStaged (c : Config) (initial : Startup c)
    (four : Lane → Nat → (Int × Int) × (Int × Int))
    (add : Lane → Nat → Int × Int) (input : Nat → Input c) (t : Nat) : State c :=
  fun lane => Cmac.runStaged (childConfig c) (initial lane) (four lane) (add lane)
    (childTrace c input lane) t

/-- The separately expanded real multiplier/add-sub/convert child pipelines
refine the public executable model through an input-independent startup map. -/
theorem staged_execution_refines_run (c : Config) (initial : Startup c)
    (four : Lane → Nat → (Int × Int) × (Int × Int))
    (add : Lane → Nat → Int × Int) (input : Nat → Input c) :
    runStaged c initial four add input = run c (stagedStartup c initial four add) input := by
  funext t lane
  exact congrFun (Cmac.staged_execution_refines_run (childConfig c) (initial lane)
    (four lane) (add lane) (childTrace c input lane)) t

theorem staged_public_contract (c : Config) (initial : Startup c)
    (four : Lane → Nat → (Int × Int) × (Int × Int))
    (add : Lane → Nat → Int × Int) (input : Nat → Input c) (t : Nat) :
    collect c (fun lane => (runStaged c initial four add input (t + 2) lane).mux.stage1) =
      specification c (stagedStartup c initial four add) input t := by
  rw [staged_execution_refines_run]
  exact public_output_contract c (stagedStartup c initial four add) input t

def distinguishingConfig : Config := ⟨1, 4, 3, 1, 0, .embedded⟩

def distinguishingInput : Input distinguishingConfig :=
  ⟨Cmac.pack (Cmac.pack 1 2) (Cmac.pack 3 1),
    Cmac.pack (Cmac.pack 2 0) (Cmac.pack 1 1),
    pack4 (fun lane => match lane with | .hh => 5 | .ll => 7 | .hl => 9 | .lh => 11),
    false, false⟩

/-- Fixed-upstream CASPER-394 contract: `cmult_init.m` documents conjugating B,
matching the ordered subtract and all four polarization products A * conj(B). -/
theorem polarization_and_conjugation_witness :
    (∀ a b : Int × Int, Cmac.multiplyNetwork a b = Cmac.complexMul a (Cmac.conjugate b) ∧
      Cmac.visibility a b = (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2)) ∧
    inputVisibility distinguishingConfig distinguishingInput .hh = (2, 4) ∧
    inputVisibility distinguishingConfig distinguishingInput .ll = (4, -2) ∧
    inputVisibility distinguishingConfig distinguishingInput .hl = (3, 1) ∧
    inputVisibility distinguishingConfig distinguishingInput .lh = (6, 2) := by
  refine ⟨fun a b => ⟨(Cmac.conjugation_sign_witness a b).1,
    (Cmac.multiply_refines_visibility a b).symm.trans (Cmac.conjugation_sign_witness a b).2⟩, ?_⟩
  decide

def distinguishingTrace (t : Nat) : Input distinguishingConfig :=
  {distinguishingInput with sync := decide (t = 0)}

/-- False input-valid does not discard arithmetic samples; four unequal results
simultaneously distinguish conjugation and all four concat positions. -/
theorem invalid_samples_contribute_witness :
    distinguishingInput.validIn = false ∧
    (execute distinguishingConfig (zeroStartup _) distinguishingTrace 5).validOut = true ∧
    decodeOutput distinguishingConfig (execute distinguishingConfig (zeroStartup _) distinguishingTrace 5) .hh = (2, 4) ∧
    decodeOutput distinguishingConfig (execute distinguishingConfig (zeroStartup _) distinguishingTrace 5) .ll = (4, -2) ∧
    decodeOutput distinguishingConfig (execute distinguishingConfig (zeroStartup _) distinguishingTrace 5) .hl = (3, 1) ∧
    decodeOutput distinguishingConfig (execute distinguishingConfig (zeroStartup _) distinguishingTrace 5) .lh = (6, 2) := by decide

theorem chain_delay_and_startup_witness :
    (execute distinguishingConfig (zeroStartup _) (fun _ => {distinguishingInput with validIn := true}) 0).validOut = false ∧
    (execute distinguishingConfig (zeroStartup _) (fun _ => {distinguishingInput with validIn := true}) 1).validOut = false ∧
    (execute distinguishingConfig (zeroStartup _) (fun _ => {distinguishingInput with validIn := true}) 2).validOut = true ∧
    (execute distinguishingConfig (zeroStartup _) (fun _ => {distinguishingInput with validIn := true}) 2).accOut.toNat =
      distinguishingInput.accIn.toNat := by decide

def integerPointConfig : Config := ⟨1, 4, 0, 1, 0, .embedded⟩

def integerPointInput : Input integerPointConfig :=
  ⟨distinguishingInput.a1, distinguishingInput.a2, distinguishingInput.accIn, false, false⟩

def integerPointTrace (t : Nat) : Input integerPointConfig :=
  {integerPointInput with sync := decide (t = 0)}

/-- Fix #21: propagating bin_pt_in to all four child CMACs makes bin_pt_in
genuinely control output binary-point alignment (shifting Fix_4_0 products by
2^(6 - 0) = 64 to align with the Fix_{2n-2} chain port). -/
theorem bin_point_propagates_to_output :
    Legal distinguishingConfig ∧ Legal integerPointConfig ∧
    resultWordWidth distinguishingConfig = 18 ∧
    resultWordWidth integerPointConfig = 30 ∧
    decodeOutput integerPointConfig (execute integerPointConfig (zeroStartup _) integerPointTrace 5) .hh =
      (2 * 64, 4 * 64) ∧
    decodeOutput integerPointConfig (execute integerPointConfig (zeroStartup _) integerPointTrace 5) .ll =
      (4 * 64, -2 * 64) ∧
    decodeOutput integerPointConfig (execute integerPointConfig (zeroStartup _) integerPointTrace 5) .hl =
      (3 * 64, 1 * 64) ∧
    decodeOutput integerPointConfig (execute integerPointConfig (zeroStartup _) integerPointTrace 5) .lh =
      (6 * 64, 2 * 64) := by decide

end Casper.DualPolCmac

namespace Casper.DualPolCmac
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (join (single (packed ((c.width + c.width) + (c.width + c.width))))
             (single (packed ((c.width + c.width) + (c.width + c.width)))))
       (join (single (packed (quadWidth (chainWordWidth c)))) (single flagTy))

/-- Validity is a separate output. The sync input controls accumulation. -/
def outputs (c : Config) : Ports :=
  noSync (join (single (packed (quadWidth (resultWordWidth c)))) (single flagTy))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨(x t).data (.inl (.inl ())), (x t).data (.inl (.inr ())),
   (x t).data (.inr (.inl ())), (x t).sync, ((x t).data (.inr (.inr ()))).getLsbD 0⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.accOut) (fun _ => BitVec.ofBool y.validOut), false⟩

def block (c : Config) (initial : Startup c) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute c initial (encode c x) t)⟩

theorem spec (c : Config) (initial : Startup c) :
    Spec (block c initial) (fun x t => decode c (match t with
      | 0 => (collect c (fun lane => (initial lane).mux1))
      | 1 => (collect c (fun lane => (initial lane).mux0))
      | k + 2 => specification c initial (encode c x) k)) := by
  intro x
  have h := family_contract c initial (encode c x)
  funext t
  match t with
  | 0 => exact congrArg (decode c) h.startup.1
  | 1 => exact congrArg (decode c) h.startup.2
  | k + 2 => exact congrArg (decode c) (h.all_outputs k)

end Simulink
end Casper.DualPolCmac
