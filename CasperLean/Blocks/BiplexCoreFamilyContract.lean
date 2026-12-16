import CasperLean.Core.Ports
import CasperLean.Blocks.BiplexCoreFamilyConfig
import CasperLean.Blocks.FftStageNFamilyContract

/-!
Executable cascade for the complete resolved `biplex_core` generator. Each
generated stage is the accepted fft_stage_n interpreter, including its actual
storage, arithmetic, coefficients, sideband delays and boundary behavior. The
public specification existentially composes independent accepted child
contracts; no child correctness or desired output behavior is a hypothesis.

The stage interpreter accepts total words. At a parent-child boundary this
model resolves absent numerical words to zero and absent control values to
false. These are explicit model conventions, not physical valid signals or a
claim about unset vendor initialization. Ghost lineage records absent-word
substitution separately from both original events and storage startup.

The theorem covers this recursive represented circuit, not the historical
Netlist.run generator and not an unconditional ideal-DFT claim. In particular,
the source broadcasts current shift to all stages, does not flush buffers on
sync, and does not align accumulated overflow with one arithmetic event.
-/
namespace Casper.Blocks.BiplexCoreFamily

abbrev StageConfig := FftStageNFamily.Config
abbrev StagePolicy := FftStageNFamily.Policy
abbrev StageCoefficients (c : StageConfig) := FftStageNFamily.CoefficientData c
abbrev StageOutput := FftStageNFamily.Output
abbrev PackedWord := Casper.ButterflyDirectFamily.PackedWord

/-! A socket-level specification. The graph is serialized by the generator as
string pairs. Here the driver and consumer remain distinct typed sockets until
comparison, so membership of both blocks can be proved independently. -/
structure Link where
  driver : Port
  consumer : Port

def Port.address (p : Port) : String := p.name ++ "/" ++ toString p.number

def Link.wire (l : Link) : String × String := (l.driver.address, l.consumer.address)

def requiredStage (i : Nat) : String := "fft_stage_" ++ toString (i + 1)

def requiredNodes (p : Parameters) : List String :=
  ["sync", "shift", "pol1", "pol2", "Constant", "out1", "out2", "of", "sync_out"] ++
    (List.range p.fftSize.toNat).map requiredStage ++
    if p.async then ["en", "dvalid"] else []

def entryLinks (async : Bool) : List Link :=
  [⟨⟨1,"pol1"⟩, ⟨1,"fft_stage_1"⟩⟩, ⟨⟨1,"pol2"⟩, ⟨2,"fft_stage_1"⟩⟩,
   ⟨⟨1,"Constant"⟩, ⟨3,"fft_stage_1"⟩⟩, ⟨⟨1,"sync"⟩, ⟨4,"fft_stage_1"⟩⟩,
   ⟨⟨1,"shift"⟩, ⟨5,"fft_stage_1"⟩⟩] ++
   if async then [⟨⟨1,"en"⟩, ⟨6,"fft_stage_1"⟩⟩] else []

def cascadeLinks (async : Bool) (i : Nat) : List Link :=
  let a := requiredStage i
  let b := requiredStage (i + 1)
  [⟨⟨1,a⟩, ⟨1,b⟩⟩, ⟨⟨2,a⟩, ⟨2,b⟩⟩, ⟨⟨3,a⟩, ⟨3,b⟩⟩, ⟨⟨4,a⟩, ⟨4,b⟩⟩,
   ⟨⟨1,"shift"⟩, ⟨5,b⟩⟩] ++ if async then [⟨⟨5,a⟩, ⟨6,b⟩⟩] else []

def exitLinks (async : Bool) (last : Nat) : List Link :=
  let stage := requiredStage last
  [⟨⟨1,stage⟩, ⟨1,"out1"⟩⟩, ⟨⟨2,stage⟩, ⟨1,"out2"⟩⟩,
   ⟨⟨3,stage⟩, ⟨1,"of"⟩⟩, ⟨⟨4,stage⟩, ⟨1,"sync_out"⟩⟩] ++
   if async then [⟨⟨5,stage⟩, ⟨1,"dvalid"⟩⟩] else []

def requiredLinks (p : Parameters) : List Link :=
  let last := p.fftSize.toNat - 1
  entryLinks p.async ++ (List.range last).flatMap (cascadeLinks p.async) ++
    exitLinks p.async last

theorem all_nodes (c : Config) : sourceNodes c.source = requiredNodes c.source := by
  rw [sourceNodes, ite_eq_right c.nonempty]
  rfl

theorem all_wires (c : Config) :
    sourceWires c.source = (requiredLinks c.source).map Link.wire := by
  rw [sourceWires, ite_eq_right c.nonempty]
  simp only [requiredLinks, List.map_append, List.map_flatMap]
  have step : betweenStageWires c.source = fun i => (cascadeLinks c.source.async i).map Link.wire := by
    funext i
    cases ha : c.source.async <;> simp [betweenStageWires, ha, cascadeLinks, Link.wire, Port.address, stagePort, stageName, requiredStage] <;> decide
  rw [step]
  cases ha : c.source.async <;> simp [firstStageWires, lastStageWires, ha, entryLinks, exitLinks, Link.wire, Port.address, stagePort, stageName, requiredStage] <;> decide

theorem stage_node_present (c : Config) (i : Nat) (hi : i < c.source.fftSize.toNat) :
    requiredStage i ∈ sourceNodes c.source := by
  rw [all_nodes]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

def Link.endpoints (nodes : List String) (link : Link) : Prop :=
  link.driver.name ∈ nodes ∧ link.consumer.name ∈ nodes ∧
  0 < link.driver.number ∧ 0 < link.consumer.number

theorem every_link_connected (c : Config) (l : Link) (h : l ∈ requiredLinks c.source) :
    l.endpoints (sourceNodes c.source) := by
  have hs := c.sizeLowerBound
  have first : "fft_stage_1" ∈ sourceNodes c.source :=
    stage_node_present c 0 (by omega)
  have last := stage_node_present c (c.source.fftSize.toNat - 1) (by omega)
  have ports : ∀ n ∈ ["sync", "shift", "pol1", "pol2", "Constant", "out1", "out2", "of", "sync_out"],
      n ∈ sourceNodes c.source := by
    intro n hn
    rw [all_nodes]
    exact List.mem_append_left _ (List.mem_append_left _ hn)
  have sync := ports "sync" (by simp)
  have shift := ports "shift" (by simp)
  have pol1 := ports "pol1" (by simp)
  have pol2 := ports "pol2" (by simp)
  have init := ports "Constant" (by simp)
  have out1 := ports "out1" (by simp)
  have out2 := ports "out2" (by simp)
  have ofl := ports "of" (by simp)
  have syncOut := ports "sync_out" (by simp)
  have side : c.source.async = true →
      "en" ∈ sourceNodes c.source ∧ "dvalid" ∈ sourceNodes c.source := by
    intro ha
    simp [all_nodes, requiredNodes, ha]
  simp only [requiredLinks, List.mem_append, List.mem_flatMap, List.mem_range] at h
  rcases h with (entry | ⟨i, hi, mid⟩) | exit
  · cases ha : c.source.async with
    | false =>
      simp [entryLinks, ha] at entry
      rcases entry with rfl|rfl|rfl|rfl|rfl <;>
        simp [Link.endpoints, first, pol1, pol2, init, sync, shift]
    | true =>
      have en := (side ha).1
      simp [entryLinks, ha] at entry
      rcases entry with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Link.endpoints, first, pol1, pol2, init, sync, shift, en]
  · have a := stage_node_present c i (by omega)
    have b := stage_node_present c (i + 1) (by omega)
    cases ha : c.source.async with
    | false =>
      simp [cascadeLinks, ha] at mid
      rcases mid with rfl|rfl|rfl|rfl|rfl <;> simp [Link.endpoints, a, b, shift]
    | true =>
      simp [cascadeLinks, ha] at mid
      rcases mid with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Link.endpoints, a, b, shift]
  · cases ha : c.source.async with
    | false =>
      simp [exitLinks, ha] at exit
      rcases exit with rfl|rfl|rfl|rfl <;> simp [Link.endpoints, last, out1, out2, ofl, syncOut]
    | true =>
      have valid := (side ha).2
      simp [exitLinks, ha] at exit
      rcases exit with rfl|rfl|rfl|rfl|rfl <;>
        simp [Link.endpoints, last, out1, out2, ofl, syncOut, valid]

theorem every_wire_connected (c : Config) (wire : String × String)
    (h : wire ∈ sourceWires c.source) :
    ∃ l : Link, l.wire = wire ∧ l.endpoints (sourceNodes c.source) := by
  rw [all_wires] at h
  obtain ⟨l, hl, eqn⟩ := List.mem_map.mp h
  exact ⟨l, eqn, every_link_connected c l hl⟩

theorem every_output_driven (c : Config) (port : Port) (h : port ∈ outputPorts c.source) :
    ∃ k : Nat, 0 < k ∧
      (stagePort (c.source.fftSize.toNat - 1) k, port.name ++ "/1") ∈ sourceWires c.source := by
  rw [outputPorts, ite_eq_right c.nonempty] at h
  rw [sourceWires, ite_eq_right c.nonempty]
  cases ha : c.source.async with
  | false =>
    simp [ha] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨4, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨1, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨2, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨3, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
  | true =>
    simp [ha] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨4, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨1, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨2, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨3, by decide, List.mem_append_right _ (by simp [lastStageWires])⟩
    · exact ⟨5, by decide, List.mem_append_right _ (by simp [lastStageWires, ha])⟩

/-- Runtime data contains resolved primitive policy and coefficient data only.
It cannot carry a theorem claiming that a child produces the desired outputs. -/
inductive Environment : List StageConfig → Type
  | nil : Environment []
  | cons {stage : StageConfig} {rest : List StageConfig}
      (policy : StagePolicy) (coefficients : StageCoefficients stage)
      (tail : Environment rest) : Environment (stage :: rest)

structure Input where
  sync : Bool := false
  shift : Nat := 0
  pol1 : Nat := 0
  pol2 : Nat := 0
  enable : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- `second=false` identifies pol1/plus; true identifies pol2/minus.
An arithmetic node records exact operand event ancestry, not payload equality. -/
inductive Lineage
  | input (clock : Nat) (second : Bool)
  | startup
  | absentWire (clock : Nat) (second : Bool)
  | arithmetic (stage : Int) (second : Bool) (twiddleClock : Nat)
      (a bReal bImag : Lineage)
  deriving DecidableEq

structure Trace where
  values : Nat → StageOutput
  lineage : Nat → Bool → Lineage

def wordBits (word : Option PackedWord) : Nat :=
  match word with
  | none => 0
  | some value => value.bits

def selectedWord (output : StageOutput) (second : Bool) : Option PackedWord :=
  if second then output.minus else output.plus

/-- Source ports1--4 chain directly; port5 receives the external shift at the
same clock. Only asynchronous mode connects valid to the next enable. -/
def connect (async : Bool) (shift : Nat → Nat) (previous : Nat → StageOutput)
    (t : Nat) : FftStageNFamily.Input :=
  { in1 := wordBits (previous t).plus
    in2 := wordBits (previous t).minus
    ofIn := wordBits (previous t).overflow
    sync := (previous t).sync.getD false
    shift := shift t
    enable := if async then ((previous t).valid.getD none).getD false else true }

/-- Boundary-only packaging of the root ports and its unsigned zero constant.
This is not an additional arithmetic or delay stage. -/
def seedValues (p : Parameters) (input : Nat → Input) (t : Nat) : StageOutput :=
  { plus := some ⟨2 * p.nInputs.toNat * (inputWidth p).toNat, (input t).pol1⟩
    minus := some ⟨2 * p.nInputs.toNat * (inputWidth p).toNat, (input t).pol2⟩
    overflow := some ⟨p.nInputs.toNat, 0⟩
    sync := some (input t).sync
    valid := if p.async then some (some (input t).enable) else none }

def seedTrace (p : Parameters) (input : Nat → Input) : Trace :=
  ⟨seedValues p input, fun t second => .input t second⟩

def resolveOrigin (previous : Trace) : Option FftStageNFamily.Origin → Lineage
  | none => .startup
  | some origin =>
      if (selectedWord (previous.values origin.clock) origin.secondInput).isSome then
        previous.lineage origin.clock origin.secondInput
      else .absentWire origin.clock origin.secondInput

def renderLineage (stage : StageConfig) (previous : Trace) (second : Bool) :
    Option FftStageNFamily.Contributors → Lineage
  | none => .startup
  | some contributors =>
      .arithmetic stage.source.fftStage second contributors.twiddleClock
        (resolveOrigin previous contributors.a)
        (resolveOrigin previous contributors.bReal)
        (resolveOrigin previous contributors.bImag)

def stageLineage (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) (t : Nat) (second : Bool) : Lineage :=
  renderLineage stage previous second
    (FftStageNFamily.contributors stage policy coefficients input t)

/-- Accepted child event specification: storage is replaced by the independent
enabled-history/last-writer frontend. The accepted butterfly event tracker
then accounts for coefficient and arithmetic pipelines. -/
def contributorSpecification (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (t : Nat) : Option FftStageNFamily.Contributors :=
  let front := FftStageNFamily.frontSpecification stage policy input
  let child := Casper.ButterflyDirectFamily.trace stage.butterfly coefficients
    (FftStageNFamily.butterflyInput front)
  (Casper.ButterflyDirectFamily.contributors stage.butterfly child.twiddle t).map
    (FftStageNFamily.parentContributors front)

def stageLineageSpecification (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) (t : Nat) (second : Bool) : Lineage :=
  renderLineage stage previous second
    (contributorSpecification stage policy coefficients input t)

def executeStage (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) : Trace :=
  let input := connect async shift previous.values
  ⟨FftStageNFamily.execute stage policy coefficients input,
    stageLineage stage policy coefficients input previous⟩

def specifiedStage (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (values : Nat → StageOutput) : Trace :=
  ⟨values, stageLineageSpecification stage policy coefficients
    (connect async shift previous.values) previous⟩

def cascade : {stages : List StageConfig} → Environment stages → Bool →
    (Nat → Nat) → Trace → Trace
  | _, .nil, _, _, previous => previous
  | _, @Environment.cons stage _ policy coefficients tail, async, shift, previous =>
      cascade tail async shift (executeStage stage policy coefficients async shift previous)

/-- Independent composition relation. Its recursive clause uses the accepted
child relation and wiring; it never invokes cascade, executeStage, or execute.
Child memory, arithmetic and scheduling laws are conclusions of the proof. -/
def CascadeContract : {stages : List StageConfig} → Environment stages → Bool →
    (Nat → Nat) → Trace → Trace → Prop
  | _, .nil, _, _, previous, output => output = previous
  | _, @Environment.cons stage _ policy coefficients tail, async, shift, previous, output =>
      ∃ values, FftStageNFamily.FamilyContract stage policy coefficients
        (connect async shift previous.values) values ∧
        CascadeContract tail async shift
          (specifiedStage stage policy coefficients async shift previous values) output

/-- The root fixes the overflow input bus width. Only the selector position
remains an externally resolved primitive policy. Every later input width is
the previous OR output width, with one overflow bit per lane for both numerical modes. -/
def overflowWidthAfter (incoming : Nat) (stage : StageConfig) : Nat :=
  max incoming (Casper.ButterflyDirectFamily.overflowPortWidth stage.butterfly.source).toNat

def normalizeEnvironment : {stages : List StageConfig} → Nat →
    Environment stages → Environment stages
  | _, _, .nil => .nil
  | _, incoming, @Environment.cons stage _ policy coefficients tail =>
      .cons { policy with overflowInputWidth := incoming } coefficients
        (normalizeEnvironment (overflowWidthAfter incoming stage) tail)

def execute (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) : Trace :=
  cascade (normalizeEnvironment c.source.nInputs.toNat environment)
    c.source.async (fun t => (input t).shift) (seedTrace c.source input)

def FamilyContract (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (output : Trace) : Prop :=
  CascadeContract (normalizeEnvironment c.source.nInputs.toNat environment)
    c.source.async (fun t => (input t).shift)
    (seedTrace c.source input) output

theorem contributor_specification (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (t : Nat) : FftStageNFamily.contributors stage policy coefficients input t =
      contributorSpecification stage policy coefficients input t :=
  FftStageNFamily.contributor_history_contract stage policy coefficients input t

theorem lineage_function_contract (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) : stageLineage stage policy coefficients input previous =
      stageLineageSpecification stage policy coefficients input previous := by
  funext t second
  simp only [stageLineage, stageLineageSpecification, contributor_specification]

theorem execute_stage_correspondence (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) :
    executeStage stage policy coefficients async shift previous =
      specifiedStage stage policy coefficients async shift previous
        (FftStageNFamily.execute stage policy coefficients
          (connect async shift previous.values)) := by
  simp only [executeStage, specifiedStage, lineage_function_contract]

/-- All configurations, all resolved coefficient data, all primitive policies,
and all unbounded histories. No fairness or correct-child-output assumption
is required for the actual behavior, including startup, stalls and resets. -/
theorem cascade_contract {stages : List StageConfig} (environment : Environment stages)
    (async : Bool) (shift : Nat → Nat) (previous : Trace) :
    CascadeContract environment async shift previous (cascade environment async shift previous) := by
  induction environment generalizing previous with
  | nil => rfl
  | @cons stage rest policy coefficients tail ih =>
      refine ⟨FftStageNFamily.execute stage policy coefficients
        (connect async shift previous.values),
        FftStageNFamily.family_contract stage policy coefficients
          (connect async shift previous.values), ?_⟩
      have h := ih (executeStage stage policy coefficients async shift previous)
      simpa only [cascade, execute_stage_correspondence] using h

theorem family_contract (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) : FamilyContract c environment input (execute c environment input) :=
  cascade_contract (normalizeEnvironment c.source.nInputs.toNat environment)
    c.source.async (fun t => (input t).shift) (seedTrace c.source input)

theorem resolved_source_contract (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c) (environment : Environment c.stages)
    (input : Nat → Input) :
    c.source = p ∧ FamilyContract c environment input (execute c environment input) :=
  ⟨resolve_source p c resolved, family_contract c environment input⟩

theorem empty_has_no_ports_or_graph (p : Parameters)
    (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    inputPorts p = [] ∧ outputPorts p = [] ∧ sourceNodes p = [] ∧ sourceWires p = [] := by
  simp [inputPorts, outputPorts, sourceNodes, sourceWires, h]

theorem public_port_counts (p : Parameters) (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    (inputPorts p).length = (if p.async then 5 else 4) ∧
    (outputPorts p).length = (if p.async then 5 else 4) := by
  cases ha : p.async <;> simp [inputPorts, outputPorts, h, ha]

theorem source_node_count (p : Parameters) (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    (sourceNodes p).length = p.fftSize.toNat + 9 + (if p.async then 2 else 0) := by
  cases ha : p.async <;> simp [sourceNodes, h, ha] <;> omega

theorem source_initial_overflow_and_controls (p : Parameters) :
    ("Constant/1", stagePort 0 3) ∈ firstStageWires p ∧
    ("sync/1", stagePort 0 4) ∈ firstStageWires p ∧
    ("shift/1", stagePort 0 5) ∈ firstStageWires p := by simp [firstStageWires]

theorem sequential_stage_source_wiring (p : Parameters) (index : Nat) :
    (stagePort index 1, stagePort (index + 1) 1) ∈ betweenStageWires p index ∧
    (stagePort index 2, stagePort (index + 1) 2) ∈ betweenStageWires p index ∧
    (stagePort index 3, stagePort (index + 1) 3) ∈ betweenStageWires p index ∧
    (stagePort index 4, stagePort (index + 1) 4) ∈ betweenStageWires p index ∧
    ("shift/1", stagePort (index + 1) 5) ∈ betweenStageWires p index := by
  simp [betweenStageWires]

theorem async_valid_drives_next_enable (p : Parameters) (index : Nat)
    (h : p.async = true) :
    (stagePort index 5, stagePort (index + 1) 6) ∈ betweenStageWires p index ∧
    ("en/1", stagePort 0 6) ∈ firstStageWires p ∧
    (stagePort (p.fftSize.toNat - 1) 5, "dvalid/1") ∈ lastStageWires p := by
  simp [betweenStageWires, firstStageWires, lastStageWires, h]

theorem exact_public_output_wiring (p : Parameters) :
    (stagePort (p.fftSize.toNat - 1) 1, "out1/1") ∈ lastStageWires p ∧
    (stagePort (p.fftSize.toNat - 1) 2, "out2/1") ∈ lastStageWires p ∧
    (stagePort (p.fftSize.toNat - 1) 3, "of/1") ∈ lastStageWires p ∧
    (stagePort (p.fftSize.toNat - 1) 4, "sync_out/1") ∈ lastStageWires p := by
  simp [lastStageWires]

theorem source_wiring_contract (p : Parameters) (input : Nat → Input) (t : Nat) :
    let first := connect p.async (fun s => (input s).shift) (seedTrace p input).values t
    first.in1 = (input t).pol1 ∧ first.in2 = (input t).pol2 ∧ first.ofIn = 0 ∧
    first.sync = (input t).sync ∧ first.shift = (input t).shift ∧
    first.enable = (if p.async then (input t).enable else true) := by
  cases ha : p.async <;> simp [connect, seedTrace, seedValues, wordBits, ha]

theorem interstage_wiring_contract (async : Bool) (shift : Nat → Nat)
    (previous : Nat → StageOutput) (t : Nat) :
    (connect async shift previous t).in1 = wordBits (previous t).plus ∧
    (connect async shift previous t).in2 = wordBits (previous t).minus ∧
    (connect async shift previous t).ofIn = wordBits (previous t).overflow ∧
    (connect async shift previous t).sync = (previous t).sync.getD false ∧
    (connect async shift previous t).shift = shift t ∧
    (connect async shift previous t).enable =
      (if async then ((previous t).valid.getD none).getD false else true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem present_wire_has_no_value_loss (async : Bool) (shift : Nat → Nat)
    (previous : Nat → StageOutput) (t : Nat) (a b : PackedWord)
    (ha : (previous t).plus = some a) (hb : (previous t).minus = some b) :
    (connect async shift previous t).in1 = a.bits ∧
      (connect async shift previous t).in2 = b.bits := by
  simp [connect, ha, hb, wordBits]

theorem present_wire_preserves_lineage (previous : Trace) (clock : Nat) (second : Bool)
    (word : PackedWord) (h : selectedWord (previous.values clock) second = some word) :
    resolveOrigin previous (some ⟨clock, second⟩) = previous.lineage clock second := by
  simp [resolveOrigin, h]

theorem absent_wire_is_explicit (previous : Trace) (clock : Nat) (second : Bool)
    (h : selectedWord (previous.values clock) second = none) :
    wordBits (selectedWord (previous.values clock) second) = 0 ∧
      resolveOrigin previous (some ⟨clock, second⟩) = .absentWire clock second := by
  simp [wordBits, resolveOrigin, h]

theorem root_events_have_distinct_identity (p : Parameters) (input : Nat → Input)
    (t u : Nat) (first second : Bool) :
    (seedTrace p input).lineage t first = (seedTrace p input).lineage u second ↔
      t = u ∧ first = second := by
  simp [seedTrace]

def appendEnvironment : {first second : List StageConfig} →
    Environment first → Environment second → Environment (first ++ second)
  | _, _, .nil, right => right
  | _, _, .cons policy coefficients tail, right =>
      .cons policy coefficients (appendEnvironment tail right)

theorem cascade_append {first second : List StageConfig}
    (left : Environment first) (right : Environment second) (async : Bool)
    (shift : Nat → Nat) (previous : Trace) :
    cascade (appendEnvironment left right) async shift previous =
      cascade right async shift (cascade left async shift previous) := by
  induction left generalizing previous with
  | nil => rfl
  | cons policy coefficients tail ih =>
      exact ih (executeStage _ policy coefficients async shift previous)

/-- Exact final-stage arithmetic is inherited after all earlier stage outputs
have been connected. This retains quantization, packing, errors, and the real
control sample clock, including the fixed add-pipeline misalignment. -/
theorem cascade_final_data_delivery {priorStages : List StageConfig}
    (before : Environment priorStages) (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (event : Nat) :
    let upstream := cascade before async shift previous
    let input := connect async shift upstream.values
    let childInput := FftStageNFamily.butterflyInput
      (FftStageNFamily.frontSpecification stage policy input)
    let twiddle := Casper.ButterflyDirectFamily.executeTwiddle stage.butterfly coefficients childInput
    let twiddleClock := event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients
    ∃ result, Casper.ButterflyDirectFamily.SampleContract stage.butterfly
        (FftStageNFamily.clockSpec (Casper.ButterflyDirectFamily.selectCycles stage.butterfly) (fun t => (childInput t).shift) false
          (twiddleClock + Casper.ButterflyDirectFamily.adderCycles stage.butterfly))
        (twiddle twiddleClock).a (twiddle twiddleClock).b result ∧
      ((cascade (appendEnvironment before (.cons policy coefficients .nil)) async shift previous).values
        (event + FftStageNFamily.arithmeticLatency stage coefficients)).plus =
        Casper.ButterflyDirectFamily.splitPlus
          (Casper.ButterflyDirectFamily.publicBusWidth stage.butterfly) result.data ∧
      ((cascade (appendEnvironment before (.cons policy coefficients .nil)) async shift previous).values
        (event + FftStageNFamily.arithmeticLatency stage coefficients)).minus =
        Casper.ButterflyDirectFamily.splitMinus
          (Casper.ButterflyDirectFamily.publicBusWidth stage.butterfly) result.data := by
  simpa only [cascade_append, cascade, executeStage] using
    FftStageNFamily.stage_data_delivery stage policy coefficients
      (connect async shift (cascade before async shift previous).values) event

/-- Every frontend arithmetic event has one exact delivery clock. The complete
ancestry distinguishes duplicate payloads and any missing-word substitution. -/
theorem stage_lineage_delivery (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) (event : Nat) (second : Bool) :
    stageLineage stage policy coefficients input previous
      (event + FftStageNFamily.arithmeticLatency stage coefficients) second =
      .arithmetic stage.source.fftStage second
        (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
        (resolveOrigin previous ((FftStageNFamily.frontSpecification stage policy input).a event).origin)
        (resolveOrigin previous ((FftStageNFamily.frontSpecification stage policy input).b event).origin)
        (resolveOrigin previous ((FftStageNFamily.frontSpecification stage policy input).b event).origin) := by
  unfold stageLineage
  rw [FftStageNFamily.stage_contributor_delivery]
  rfl

theorem arithmetic_delivery_no_duplication (stage : StageConfig)
    (coefficients : StageCoefficients stage) (first second : Nat)
    (h : first + FftStageNFamily.arithmeticLatency stage coefficients =
      second + FftStageNFamily.arithmeticLatency stage coefficients) : first = second := by
  omega

theorem arithmetic_delivery_preserves_order (stage : StageConfig)
    (coefficients : StageCoefficients stage) (first second : Nat) :
    first + FftStageNFamily.arithmeticLatency stage coefficients <
      second + FftStageNFamily.arithmeticLatency stage coefficients ↔ first < second := by
  omega

/-- Service of the first source buffer is stated solely in terms of enable
admissions or RAM addresses and prior writes. No payload or output is assumed. -/
def FirstBufferService (stage : StageConfig) (input : Nat → FftStageNFamily.Input)
    (event time : Nat) : Prop :=
  if FftStageNFamily.effectiveBram stage.source then
    ∃ read, time = read + stage.bram ∧
      FftStageNFamily.RamService stage.depth stage.fan
        (FftStageNFamily.inputEnable stage input) event read
  else FftStageNFamily.QueueService (FftStageNFamily.frontEnableSpec stage input)
    stage.depth (event + stage.fan) time

def SecondBufferService (stage : StageConfig) (input : Nat → FftStageNFamily.Input)
    (event time : Nat) : Prop :=
  if FftStageNFamily.effectiveBram stage.source then
    ∃ read, time = read + stage.bram ∧
      FftStageNFamily.RamService stage.depth stage.fan
        (FftStageNFamily.muxEnableSpec stage input) event read
  else FftStageNFamily.QueueService (FftStageNFamily.backEnableSpec stage input)
    stage.depth (event + stage.fan) time

def InputPortService (stage : StageConfig) (input : Nat → FftStageNFamily.Input)
    (origin : FftStageNFamily.Origin) (time : Nat) : Prop :=
  if origin.secondInput then FirstBufferService stage input origin.clock time
  else time = origin.clock + (stage.fan + stage.bram)

/-- Mux selection comes from reset/enable event counts, not a claim about data
arrival. The two routes are complementary as in the pinned stage source. -/
def UpperService (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) : Prop :=
  ∃ sample, time = sample + stage.mux ∧
    FftStageNFamily.selectedUpper policy (FftStageNFamily.phaseSpec stage input sample) =
      origin.secondInput ∧ InputPortService stage input origin sample

def LowerService (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) : Prop :=
  ∃ sample, time = sample + stage.mux ∧
    FftStageNFamily.selectedUpper policy (FftStageNFamily.phaseSpec stage input sample) =
      !origin.secondInput ∧ InputPortService stage input origin sample

def FrontAService (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) : Prop :=
  ∃ middle, UpperService stage policy input origin middle ∧
    SecondBufferService stage input middle time

def FrontBService (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) : Prop :=
  ∃ middle, time = middle + (stage.fan + stage.bram) ∧
    LowerService stage policy input origin middle

theorem first_buffer_service_progress (stage : StageConfig)
    (input : Nat → FftStageNFamily.Input) (event time : Nat)
    (service : FirstBufferService stage input event time) :
    (FftStageNFamily.firstBufferSpec stage input time).origin = some ⟨event, true⟩ := by
  cases hb : FftStageNFamily.effectiveBram stage.source with
  | false =>
      simp only [FirstBufferService, hb, Bool.false_eq_true, ite_false] at service
      simp only [FftStageNFamily.firstBufferSpec, hb, Bool.false_eq_true, ite_false]
      rw [← FftStageNFamily.enabled_delay_contract,
        FftStageNFamily.queue_service_delivery _ _ _ _ _ _ service,
        FftStageNFamily.service_clock_spec_delivery]
      rfl
  | true =>
      simp only [FirstBufferService, hb, ite_true] at service
      obtain ⟨read, rfl, hs⟩ := service
      simp only [FftStageNFamily.firstBufferSpec, hb, ite_true]
      rw [← FftStageNFamily.ram_history_contract,
        FftStageNFamily.ram_service_delivery _ _ _ _ _ _ _ _ hs]
      rfl

theorem second_buffer_service_progress (stage : StageConfig)
    (input : Nat → FftStageNFamily.Input) (upper : Nat → FftStageNFamily.Token)
    (event time : Nat) (service : SecondBufferService stage input event time) :
    (FftStageNFamily.secondBufferSpec stage input upper time).origin = (upper event).origin := by
  cases hb : FftStageNFamily.effectiveBram stage.source with
  | false =>
      simp only [SecondBufferService, hb, Bool.false_eq_true, ite_false] at service
      simp only [FftStageNFamily.secondBufferSpec, hb, Bool.false_eq_true, ite_false]
      rw [← FftStageNFamily.enabled_delay_contract,
        FftStageNFamily.queue_service_delivery _ _ _ _ _ _ service,
        FftStageNFamily.service_clock_spec_delivery]
      rfl
  | true =>
      simp only [SecondBufferService, hb, ite_true] at service
      obtain ⟨read, rfl, hs⟩ := service
      simp only [FftStageNFamily.secondBufferSpec, hb, ite_true]
      rw [← FftStageNFamily.ram_history_contract,
        FftStageNFamily.ram_service_delivery _ _ _ _ _ _ _ _ hs]
      rfl

theorem direct_service_progress (stage : StageConfig)
    (input : Nat → FftStageNFamily.Input) (event : Nat) :
    (FftStageNFamily.directSpec stage input (event + (stage.fan + stage.bram))).origin =
      some ⟨event, false⟩ := by
  rw [FftStageNFamily.directSpec, FftStageNFamily.service_clock_spec_delivery]
  rfl

theorem upper_service_progress (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) (service : UpperService stage policy input origin time) :
    (FftStageNFamily.upperSpec stage policy input time).origin = some origin := by
  rcases origin with ⟨event, second⟩
  obtain ⟨sample, rfl, select, admission⟩ := service
  unfold FftStageNFamily.upperSpec
  rw [FftStageNFamily.service_clock_spec_delivery]
  cases second with
  | false =>
      change sample = event + (stage.fan + stage.bram) at admission
      rw [select]
      simpa only [Bool.false_eq_true, ite_false, admission] using
        direct_service_progress stage input event
  | true =>
      change FirstBufferService stage input event sample at admission
      rw [select]
      simpa only [ite_true] using first_buffer_service_progress stage input event sample admission

theorem lower_service_progress (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) (service : LowerService stage policy input origin time) :
    (FftStageNFamily.lowerSpec stage policy input time).origin = some origin := by
  rcases origin with ⟨event, second⟩
  obtain ⟨sample, rfl, select, admission⟩ := service
  unfold FftStageNFamily.lowerSpec
  rw [FftStageNFamily.service_clock_spec_delivery]
  cases second with
  | false =>
      change sample = event + (stage.fan + stage.bram) at admission
      rw [select]
      simpa only [Bool.not_false, ite_true, admission] using
        direct_service_progress stage input event
  | true =>
      change FirstBufferService stage input event sample at admission
      rw [select]
      simpa only [Bool.not_true, Bool.false_eq_true, ite_false] using
        first_buffer_service_progress stage input event sample admission

theorem front_a_service_progress (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) (service : FrontAService stage policy input origin time) :
    ((FftStageNFamily.frontSpecification stage policy input).a time).origin = some origin := by
  obtain ⟨middle, upper, buffer⟩ := service
  change (FftStageNFamily.secondBufferSpec stage input
    (FftStageNFamily.upperSpec stage policy input) time).origin = some origin
  rw [second_buffer_service_progress stage input _ middle time buffer]
  exact upper_service_progress stage policy input origin middle upper

theorem front_b_service_progress (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (origin : FftStageNFamily.Origin)
    (time : Nat) (service : FrontBService stage policy input origin time) :
    ((FftStageNFamily.frontSpecification stage policy input).b time).origin = some origin := by
  obtain ⟨middle, rfl, lower⟩ := service
  change (FftStageNFamily.clockSpec (stage.fan + stage.bram)
    (FftStageNFamily.lowerSpec stage policy input) FftStageNFamily.zeroToken
      (middle + (stage.fan + stage.bram))).origin = some origin
  rw [FftStageNFamily.service_clock_spec_delivery]
  exact lower_service_progress stage policy input origin middle lower

/-- Conditional progress is a consequence of control-side buffer/mux service.
The conclusion identifies the exact earlier events in both arithmetic buses;
it does not identify arbitrary equal payloads or assume a desired output. -/
theorem stage_service_lineage_delivery (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) (event : Nat) (a b : FftStageNFamily.Origin)
    (serviceA : FrontAService stage policy input a event)
    (serviceB : FrontBService stage policy input b event) (second : Bool) :
    stageLineage stage policy coefficients input previous
      (event + FftStageNFamily.arithmeticLatency stage coefficients) second =
      .arithmetic stage.source.fftStage second
        (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
        (resolveOrigin previous (some a)) (resolveOrigin previous (some b))
        (resolveOrigin previous (some b)) := by
  rw [stage_lineage_delivery, front_a_service_progress stage policy input a event serviceA,
    front_b_service_progress stage policy input b event serviceB]

/-- Finite input-side service witnesses determine eventual contribution
lineage. Numerical errors may still suppress the corresponding data word;
actual word presence is handled separately by the arithmetic progress laws. -/
theorem stage_eventual_lineage_delivery (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (previous : Trace) (a b : FftStageNFamily.Origin)
    (service : ∃ event, FrontAService stage policy input a event ∧
      FrontBService stage policy input b event) (second : Bool) :
    ∃ event time, time = event + FftStageNFamily.arithmeticLatency stage coefficients ∧
      stageLineage stage policy coefficients input previous time second =
        .arithmetic stage.source.fftStage second
          (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
          (resolveOrigin previous (some a)) (resolveOrigin previous (some b))
          (resolveOrigin previous (some b)) := by
  obtain ⟨event, ha, hb⟩ := service
  exact ⟨event, event + FftStageNFamily.arithmeticLatency stage coefficients, rfl,
    stage_service_lineage_delivery stage policy coefficients input previous event a b ha hb second⟩

theorem cascade_final_service_lineage {priorStages : List StageConfig}
    (before : Environment priorStages) (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (event : Nat) (a b : FftStageNFamily.Origin)
    (serviceA : FrontAService stage policy
      (connect async shift (cascade before async shift previous).values) a event)
    (serviceB : FrontBService stage policy
      (connect async shift (cascade before async shift previous).values) b event) (second : Bool) :
    (cascade (appendEnvironment before (.cons policy coefficients .nil)) async shift previous).lineage
      (event + FftStageNFamily.arithmeticLatency stage coefficients) second =
      .arithmetic stage.source.fftStage second
        (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
        (resolveOrigin (cascade before async shift previous) (some a))
        (resolveOrigin (cascade before async shift previous) (some b))
        (resolveOrigin (cascade before async shift previous) (some b)) := by
  simpa only [cascade_append, cascade, executeStage] using
    stage_service_lineage_delivery stage policy coefficients
      (connect async shift (cascade before async shift previous).values)
      (cascade before async shift previous) event a b serviceA serviceB second

def lastDataWidth : List StageConfig → Nat
  | [] => 0
  | [stage] => Casper.ButterflyDirectFamily.publicBusWidth stage.butterfly
  | _ :: next :: rest => lastDataWidth (next :: rest)

theorem cascade_data_shape {stages : List StageConfig} (environment : Environment stages)
    (nonempty : stages ≠ []) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (t : Nat) (word : PackedWord) :
    (((cascade environment async shift previous).values t).plus = some word →
      word.width = lastDataWidth stages ∧ word.bits < 2 ^ lastDataWidth stages) ∧
    (((cascade environment async shift previous).values t).minus = some word →
      word.width = lastDataWidth stages ∧ word.bits < 2 ^ lastDataWidth stages) := by
  induction environment generalizing previous with
  | nil => exact False.elim (nonempty rfl)
  | @cons stage rest policy coefficients tail ih =>
      cases tail with
      | nil =>
          exact FftStageNFamily.public_data_shape stage policy coefficients
            (connect async shift previous.values) t word
      | @cons next remaining nextPolicy nextCoefficients remainingEnvironment =>
          exact ih (by simp) (executeStage stage policy coefficients async shift previous)

theorem public_data_shape (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (t : Nat) (word : PackedWord) :
    (((execute c environment input).values t).plus = some word →
      word.width = lastDataWidth c.stages ∧ word.bits < 2 ^ lastDataWidth c.stages) ∧
    (((execute c environment input).values t).minus = some word →
      word.width = lastDataWidth c.stages ∧ word.bits < 2 ^ lastDataWidth c.stages) := by
  have hn : c.stages ≠ [] := by
    intro he
    have h := c.at_least_two_stages
    simp [he] at h
  exact cascade_data_shape (normalizeEnvironment c.source.nInputs.toNat environment) hn c.source.async
    (fun t => (input t).shift) (seedTrace c.source input) t word

def run (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (length : Nat) : List StageOutput :=
  (List.range length).map (execute c environment input).values

theorem run_length (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (length : Nat) :
    (run c environment input length).length = length := by simp [run]

theorem run_prefix (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (length : Nat) :
    run c environment input (length + 1) = run c environment input length ++
      [(execute c environment input).values length] := by
  simp [run, List.range_succ, List.map_append]

/-- Zero coefficients are concrete resolved environmental data for witnesses;
they are not asserted to be the mathematical FFT roots of unity. -/
def zeroCoefficientEnvironment : (stages : List StageConfig) → Environment stages
  | [] => .nil
  | stage :: rest => .cons (FftStageNFamily.conventionalPolicy stage)
      (FftStageNFamily.zeroCoefficients stage.butterfly.twiddle)
      (zeroCoefficientEnvironment rest)

def usefulInput : Nat → Input :=
  fun t => { pol1 := 8, pol2 := 16, sync := decide (t = 0), enable := true }

theorem root_shift_is_not_retimed (async : Bool) (shift : Nat → Nat)
    (previous : Nat → StageOutput) (t : Nat) :
    (connect async shift previous t).shift = shift t := rfl

theorem asynchronous_valid_is_the_next_enable (shift : Nat → Nat)
    (previous : Nat → StageOutput) (t : Nat) :
    (connect true shift previous t).enable = ((previous t).valid.getD none).getD false := rfl

theorem synchronous_mode_ignores_valid (shift : Nat → Nat)
    (previous : Nat → StageOutput) (t : Nat) :
    (connect false shift previous t).enable = true := rfl

/-- The source OR samples preceding-stage overflow now and adds one clock;
it does not align that overflow with the local arithmetic operand identity. -/
theorem overflow_preserves_source_timing (stage : StageConfig) (policy : StagePolicy)
    (input : Nat → FftStageNFamily.Input) (child : Nat → StageOutput) (t : Nat) :
    (FftStageNFamily.observe stage policy input child (t + 1)).overflow =
      FftStageNFamily.joinedOverflow policy input child t :=
  FftStageNFamily.overflow_one_clock_uncompensated stage policy input child t

theorem fixed_pipeline_alignment (stage : StageConfig)
    (fixed : stage.butterfly.source.floating = false) :
    (Casper.ButterflyDirectFamily.controlTailCycles stage.butterfly : Int) =
      Casper.ButterflyDirectFamily.effectiveAddLatency stage.butterfly.source +
        2 * max 0 stage.butterfly.source.addPipeLatency +
        Casper.ButterflyDirectFamily.muxLatency stage.butterfly.source +
        stage.butterfly.source.convLatency ∧
    Casper.ButterflyDirectFamily.controlTailCycles stage.butterfly =
      Casper.ButterflyDirectFamily.dataTailCycles stage.butterfly :=
  Casper.ButterflyDirectFamily.fixed_banks_counted stage.butterfly fixed

/-- This inspects primitive overflow selectors, not inputs or machine outputs. -/
def NoErrorConversion : Option Casper.BusConvertFamily.Configuration → Prop
  | none => True
  | some c => ∀ lane ∈ c.lanes, lane.overflow ≠ .error

structure ArithmeticAdmissible (c : Casper.ButterflyDirectFamily.Config) : Prop where
  plus : Casper.BusAddsubFamily.NoFlagArithmetic (Casper.ButterflyDirectFamily.plusCircuit c)
  minus : Casper.BusAddsubFamily.NoFlagArithmetic (Casper.ButterflyDirectFamily.minusCircuit c)
  norm0 : NoErrorConversion c.norm0
  norm1 : NoErrorConversion c.norm1
  final : NoErrorConversion c.converter

open Casper.ButterflyDirectFamily in
theorem conversion_components_present (input : PackedWord) (offset : Nat)
    (lanes : List Casper.BusConvertFamily.LaneConfig)
    (total : ∀ lane ∈ lanes, lane.overflow ≠ .error) :
    ∃ words, Casper.BusConvertFamily.gatherFields (componentValues input offset lanes) = some words := by
  induction lanes generalizing offset with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      have head := total lane (by simp)
      obtain ⟨words, hw⟩ := ih (offset + lane.nIn)
        (fun other ho => total other (List.mem_cons_of_mem _ ho))
      have present : ∃ value,
          Casper.BusConvertFamily.laneConversion lane.requestedTypeOut lane.quantization lane.overflow
            lane.nOut lane.bpIn lane.bpOut
            (Casper.BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
              (sliceComponent input offset lane.nIn)) = some value := by
        cases ho : lane.overflow with
        | wrap => cases lane.requestedTypeOut <;> simp [Casper.BusConvertFamily.laneConversion,
            Casper.BusConvertFamily.conversion, Casper.BusConvertFamily.unsignedConversion]
        | saturate => cases lane.requestedTypeOut <;> simp [Casper.BusConvertFamily.laneConversion,
            Casper.BusConvertFamily.conversion, Casper.BusConvertFamily.unsignedConversion]
        | error => exact False.elim (head ho)
      obtain ⟨value, hv⟩ := present
      refine ⟨(lane.nOut, value) :: words, ?_⟩
      simp [componentValues, hv, Casper.BusConvertFamily.gatherFields, hw]

open Casper.ButterflyDirectFamily in
theorem numeric_conversion_present (c : Casper.BusConvertFamily.Configuration)
    (total : NoErrorConversion (some c)) (input : PackedWord) :
    ∃ word, (numericConvert c input).data = some word := by
  obtain ⟨words, hw⟩ := conversion_components_present input 0 c.lanes total
  refine ⟨⟨Casper.BusConvertFamily.packedWidth words, Casper.BusConvertFamily.packWords words⟩, ?_⟩
  simp [numericConvert, assembleConverted, hw]

open Casper.ButterflyDirectFamily in
theorem normalization_present (converter : Option Casper.BusConvertFamily.Configuration)
    (total : NoErrorConversion converter) (input : PackedWord) :
    ∃ word, normalization converter (some input) = some word := by
  cases converter with
  | none => exact ⟨input, rfl⟩
  | some converter =>
      simpa [normalization] using numeric_conversion_present converter total input

open Casper.ButterflyDirectFamily in
theorem final_conversion_present (converter : Option Casper.BusConvertFamily.Configuration)
    (total : NoErrorConversion converter) (input : PackedWord) :
    ∃ word, (finalConversion converter (some input)).data = some word := by
  cases converter with
  | none => exact ⟨input, rfl⟩
  | some converter =>
      simpa [finalConversion] using numeric_conversion_present converter total input

open Casper.ButterflyDirectFamily in
theorem admissible_sample_present (c : Casper.ButterflyDirectFamily.Config)
    (total : ArithmeticAdmissible c) (shift : Bool) (a b : Nat) :
    ∃ word, (sampleConversion c shift (some a) (some b)).data = some word := by
  obtain ⟨plus, hp⟩ := Casper.BusAddsubFamily.evalBus_present (plusCircuit c) total.plus a b
  obtain ⟨minus, hm⟩ := Casper.BusAddsubFamily.evalBus_present (minusCircuit c) total.minus a b
  let combined : PackedWord :=
    ⟨(plusCircuit c).outputWidth + (minusCircuit c).outputWidth,
      (plus % 2 ^ (plusCircuit c).outputWidth) * 2 ^ (minusCircuit c).outputWidth +
        minus % 2 ^ (minusCircuit c).outputWidth⟩
  have hc : concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth
      (Casper.BusAddsubFamily.evalBus (plusCircuit c) (some a, some b))
      (Casper.BusAddsubFamily.evalBus (minusCircuit c) (some a, some b)) = some combined := by
    rw [hp, hm]
    rfl
  unfold sampleConversion
  rw [hc]
  cases shift with
  | false =>
      obtain ⟨normalized, hn⟩ := normalization_present c.norm0 total.norm0 combined
      simpa only [Bool.false_eq_true, ite_false, hn] using
        final_conversion_present c.converter total.final normalized
  | true =>
      obtain ⟨normalized, hn⟩ := normalization_present c.norm1 total.norm1 combined
      simpa only [ite_true, hn] using final_conversion_present c.converter total.final normalized

open Casper.ButterflyDirectFamily in
theorem admissible_downstream_present (c : Casper.ButterflyDirectFamily.Config)
    (total : ArithmeticAdmissible c) (input : Nat → Casper.ButterflyDirectFamily.Input)
    (twiddle : Nat → TwiddleOutput) (event : Nat)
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
            obtain ⟨word, hw⟩ := admissible_sample_present c total
              (shiftSelect c input (event + adderCycles c)) a b
            exact congrArg Option.isSome hw
          change (splitPlus (publicBusWidth c) ((traceAfterTwiddle c input twiddle).data
              (event + dataTailCycles c))).isSome = true ∧
            (splitMinus (publicBusWidth c) ((traceAfterTwiddle c input twiddle).data
              (event + dataTailCycles c))).isSome = true
          simpa only [splitPlus, splitMinus, Option.isSome_map] using And.intro hd hd

/-- These source branches have no numerical-error path in the twiddle. -/
def SimpleTwiddle : Casper.ButterflyDirectFamily.TwiddleConfig → Prop
  | .general _ => False
  | _ => True

open Casper.ButterflyDirectFamily in
theorem simple_twiddle_operands_present (p : Casper.ButterflyDirectFamily.Parameters)
    (twiddle : TwiddleConfig) (data : TwiddleEnvironment twiddle)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (event : Nat)
    (simple : SimpleTwiddle twiddle) :
    let output := executeTwiddleFor p twiddle data input
      (event + twiddleLatencyFor twiddle data)
    output.a.isSome = true ∧ output.b.isSome = true := by
  cases twiddle with
  | passThrough =>
      simp [executeTwiddleFor, twiddleLatencyFor, executeWireTwiddle, pipeline,
        tag, wireTwiddleObservation]
  | coeffZero delay =>
      simp [executeTwiddleFor, twiddleLatencyFor, wire_twiddle_delivery, wireTwiddleObservation]
  | coeffOne delay =>
      simp [executeTwiddleFor, fixedCoeffOne, twiddleLatencyFor, rotateFixed,
        wire_twiddle_delivery, wireTwiddleObservation]
  | quarterTurn c =>
      simp [executeTwiddleFor, twiddleLatencyFor, quarterObservation, generalWord,
        Casper.TwiddleGeneralFamily.quarter_turn_complete_delivery]
  | stageTwo c =>
      simp [executeTwiddleFor, twiddleLatencyFor, stage_twiddle_delivery]
  | general c => exact False.elim simple


/-- Coefficient component width depends only on resolved configuration,
including custom floating lookup conversion and oscillator's literal width. -/
def coefficientComponentWidth : Casper.CoeffGenFamily.Config → Nat
  | .constant c => c.width
  | .lookup c =>
      match c.mode with
      | .cosin _ _ child _ => Casper.Blocks.CosinFamily.outputWordWidth child
      | .explicit _ _ _ _ _ width _ _ _ _ _ _ => width
  | .oscillator c =>
      if c.outputFormat = .fixed then c.child.parameters.nBits.toNat else c.outputWidth

theorem coefficient_present_component_width
    (c : Casper.CoeffGenFamily.Config) (data : Casper.CoeffGenFamily.ResolvedData)
    (miscWidth : Nat) (input : Nat → Casper.CoeffGenFamily.Input) (t : Nat)
    (word : Casper.CoeffGenFamily.ComplexWord)
    (h : (Casper.CoeffGenFamily.execute c data miscWidth input t).coefficient = some word) :
    word.componentWidth = coefficientComponentWidth c := by
  cases c with
  | constant c =>
      simp only [Casper.CoeffGenFamily.execute, Casper.CoeffGenFamily.staticOutput,
        Option.some.injEq] at h
      cases h
      rfl
  | lookup c =>
      cases hm : c.mode with
      | cosin _ raw child ready =>
        have hj : Casper.CoeffGenFamily.joinLookup
            (Casper.Blocks.CosinFamily.dataOutput
              (Casper.Blocks.CosinFamily.generate child
                (Casper.Blocks.CosinFamily.constructedImages child data.tableValues))
              (Casper.CoeffGenFamily.lookupInputsFor child c miscWidth input) false t)
            (Casper.Blocks.CosinFamily.dataOutput
              (Casper.Blocks.CosinFamily.generate child
                (Casper.Blocks.CosinFamily.constructedImages child data.tableValues))
              (Casper.CoeffGenFamily.lookupInputsFor child c miscWidth input) true t) = some word := by
          simpa only [Casper.CoeffGenFamily.execute, Casper.CoeffGenFamily.lookupOutput, hm] using h
        unfold Casper.CoeffGenFamily.joinLookup at hj
        cases hre : Casper.Blocks.CosinFamily.dataOutput
            (Casper.Blocks.CosinFamily.generate child
              (Casper.Blocks.CosinFamily.constructedImages child data.tableValues))
            (Casper.CoeffGenFamily.lookupInputsFor child c miscWidth input) false t with
        | none => simp [hre] at hj
        | some re =>
          have hw := (Casper.Blocks.CosinFamily.resolved_word_contract
            raw child data.tableValues (Casper.CoeffGenFamily.lookupInputsFor child c miscWidth input)
            false t re ready hre).1.2.1
          cases him : Casper.Blocks.CosinFamily.dataOutput
              (Casper.Blocks.CosinFamily.generate child
                (Casper.Blocks.CosinFamily.constructedImages child data.tableValues))
              (Casper.CoeffGenFamily.lookupInputsFor child c miscWidth input) true t with
          | none => simp [hre, him] at hj
          | some im =>
            simp [hre, him] at hj
            subst word
            simpa only [coefficientComponentWidth, hm] using hw
      | explicit _ _ _ _ fmt width _ _ _ _ bramL addrD =>
        by_cases early : t < addrD + bramL <;>
          simp only [Casper.CoeffGenFamily.execute, Casper.CoeffGenFamily.lookupOutput, hm,
            Casper.CoeffGenFamily.explicitLookupAt, early, ite_true, ite_false, Option.some.injEq] at h <;>
          subst word <;> simp only [coefficientComponentWidth, hm]
  | oscillator c =>
      by_cases fixed : c.outputFormat = .fixed <;>
        simp only [Casper.CoeffGenFamily.execute, Casper.CoeffGenFamily.oscillatorPublic,
          fixed, ite_true, ite_false, Option.some.injEq] at h <;>
        subst word <;> simp only [coefficientComponentWidth, fixed, ite_true, ite_false] <;> rfl

theorem coefficient_present_packed_width
    (c : Casper.CoeffGenFamily.Config) (data : Casper.CoeffGenFamily.ResolvedData)
    (miscWidth : Nat) (input : Nat → Casper.CoeffGenFamily.Input) (t : Nat)
    (word : Casper.CoeffGenFamily.ComplexWord)
    (h : (Casper.CoeffGenFamily.execute c data miscWidth input t).coefficient = some word) :
    Casper.CoeffGenFamily.packedWidth word = 2 * coefficientComponentWidth c := by
  simp only [Casper.CoeffGenFamily.packedWidth,
    coefficient_present_component_width c data miscWidth input t word h]

/-- The general twiddle multiplier's A input is the coefficient bus, and this
shape holds at every clock where that input is present, including startup. -/
theorem general_multiplier_coefficient_width
    (c : Casper.TwiddleGeneralFamily.Config) (data : Casper.CoeffGenFamily.ResolvedData)
    (input : Nat → Casper.TwiddleGeneralFamily.Input) (t : Nat)
    (word : Casper.BusMultFamily.Word)
    (h : (Casper.TwiddleGeneralFamily.multiplierInputs c data input).a t = some word) :
    word.width = 2 * coefficientComponentWidth c.coefficient := by
  cases hc : (Casper.TwiddleGeneralFamily.coefficientTrace c data input t).coefficient with
  | none =>
      simp [Casper.TwiddleGeneralFamily.multiplierInputs,
        Casper.TwiddleGeneralFamily.routedInputs, hc] at h
  | some coefficient =>
      simp only [Casper.TwiddleGeneralFamily.multiplierInputs,
        Casper.TwiddleGeneralFamily.routedInputs, hc, Option.map_some,
        Option.some.injEq] at h
      cases h
      exact coefficient_present_packed_width c.coefficient data c.source.miscWidth
        (Casper.TwiddleGeneralFamily.coefficientInput c.source input) t coefficient hc


def MultiplierLaneAdmissible (format : Casper.BusMultFamily.LaneFormat) : Prop :=
  match format.mode with
  | .fixedScalar | .fixedComplex => 0 < format.widthOut ∧ format.overflow ≠ .flagError
  | .floatingScalar | .floatingComplex => True

theorem multiplier_signed_conversion_present (quant : Casper.CmultFamily.Quant)
    (overflow : Casper.CmultFamily.Overflow) (width : Nat) (inPoint outPoint value : Int)
    (positive : 0 < width) (total : overflow ≠ .flagError) :
    ∃ word, Casper.CmultFamily.convertFixedSpec quant overflow width inPoint outPoint value = .ok word := by
  have nonzero : width ≠ 0 := by omega
  cases overflow with
  | wrap => simp [Casper.CmultFamily.convertFixedSpec, nonzero]
  | saturate => simp [Casper.CmultFamily.convertFixedSpec, nonzero]
  | flagError => exact False.elim (total rfl)

theorem multiplier_unsigned_conversion_present (quant : Casper.CmultFamily.Quant)
    (overflow : Casper.CmultFamily.Overflow) (width : Nat) (inPoint outPoint value : Int)
    (positive : 0 < width) (total : overflow ≠ .flagError) :
    ∃ word, Casper.BusMultFamily.convertUnsignedSpec quant overflow width inPoint outPoint value = .ok word := by
  have nonzero : width ≠ 0 := by omega
  cases overflow with
  | wrap => simp [Casper.BusMultFamily.convertUnsignedSpec, nonzero]
  | saturate => simp [Casper.BusMultFamily.convertUnsignedSpec, nonzero]
  | flagError => exact False.elim (total rfl)

theorem multiplier_scalar_conversion_present (signed : Bool) (quant : Casper.CmultFamily.Quant)
    (overflow : Casper.CmultFamily.Overflow) (width : Nat) (inPoint outPoint value : Int)
    (positive : 0 < width) (total : overflow ≠ .flagError) :
    ∃ word, Casper.BusMultFamily.convertScalarSpec signed quant overflow width inPoint outPoint value =
      .ok word := by
  cases signed
  · exact multiplier_unsigned_conversion_present quant overflow width inPoint outPoint value positive total
  · exact multiplier_signed_conversion_present quant overflow width inPoint outPoint value positive total

open Casper.BusMultFamily Casper.CmultFamily in
theorem multiplier_arithmetic_present (format : LaneFormat) (a b : Nat)
    (total : MultiplierLaneAdmissible format) :
    ∃ word, arithmeticSpec format a b = .ok word := by
  cases hm : format.mode with
  | fixedScalar =>
      have ht : 0 < format.widthOut ∧ format.overflow ≠ .flagError := by
        simpa [MultiplierLaneAdmissible, hm] using total
      cases hs : format.signedOut with
      | false =>
          simpa only [arithmeticSpec, hm, convertScalarSpec, hs, Bool.false_eq_true, ite_false] using
            multiplier_unsigned_conversion_present format.quantization format.overflow format.widthOut
              (format.pointA + format.pointB) format.pointOut
              (decodeFixed format.signedA format.widthA a * decodeFixed format.signedB format.widthB b)
              ht.1 ht.2
      | true =>
          simpa only [arithmeticSpec, hm, convertScalarSpec, hs, ite_true] using
            multiplier_signed_conversion_present format.quantization format.overflow format.widthOut
              (format.pointA + format.pointB) format.pointOut
              (decodeFixed format.signedA format.widthA a * decodeFixed format.signedB format.widthB b)
              ht.1 ht.2
  | fixedComplex =>
      have ht : 0 < format.widthOut ∧ format.overflow ≠ .flagError := by
        simpa [MultiplierLaneAdmissible, hm] using total
      let aa := unpackComplex format.widthA a
      let bb := unpackComplex format.widthB b
      obtain ⟨re, hr⟩ := multiplier_scalar_conversion_present format.signedOut format.quantization format.overflow
        format.widthOut (format.pointA + format.pointB) format.pointOut
        (decodeFixed format.signedA format.widthA aa.1 * decodeFixed format.signedB format.widthB bb.1 -
          decodeFixed format.signedA format.widthA aa.2 * decodeFixed format.signedB format.widthB bb.2) ht.1 ht.2
      obtain ⟨im, hi⟩ := multiplier_scalar_conversion_present format.signedOut format.quantization format.overflow
        format.widthOut (format.pointA + format.pointB) format.pointOut
        (decodeFixed format.signedA format.widthA aa.2 * decodeFixed format.signedB format.widthB bb.1 +
          decodeFixed format.signedA format.widthA aa.1 * decodeFixed format.signedB format.widthB bb.2) ht.1 ht.2
      refine ⟨packComplex format.widthOut re im, ?_⟩
      simp only [arithmeticSpec, hm]
      rw [hr, hi]
      rfl
  | floatingScalar => simp [arithmeticSpec, hm]
  | floatingComplex => simp [arithmeticSpec, hm]

open Casper.BusMultFamily in
theorem multiplier_lane_present (c : Resolved) (lane : Lane) (a b : Word)
    (widthA : lane.fieldA.offset + lane.fieldA.width ≤ c.replicationA * a.width)
    (widthB : lane.fieldB.offset + lane.fieldB.width ≤ c.replicationB * b.width)
    (total : MultiplierLaneAdmissible lane.format) :
    ∃ word, laneSpec c lane (a, b) = .ok word := by
  have ha : ∃ value, fieldSpec c.replicationA lane.fieldA a = some value := by
    simp [fieldSpec, widthA]
  have hb : ∃ value, fieldSpec c.replicationB lane.fieldB b = some value := by
    simp [fieldSpec, widthB]
  obtain ⟨av, ha⟩ := ha
  obtain ⟨bv, hb⟩ := hb
  obtain ⟨value, hv⟩ := multiplier_arithmetic_present lane.format av bv total
  refine ⟨value, ?_⟩
  simp [laneSpec, laneWordsSpec, ha, hb, optionResult, hv, liftArithmetic,
    result_ok_bind, result_pure]

open Casper.BusMultFamily in
theorem multiplier_lanes_present (lanes : List Lane) (values : Lane → Except EvalError Nat)
    (total : ∀ lane ∈ lanes, ∃ word, values lane = .ok word) :
    ∃ words, collectWords (lanes.map (fun lane => (lane, values lane))) = .ok words := by
  induction lanes with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      obtain ⟨word, hw⟩ := total lane (by simp)
      obtain ⟨words, hwords⟩ := ih (fun item hi => total item (List.mem_cons_of_mem _ hi))
      refine ⟨⟨lane.format.outputWidth, word⟩ :: words, ?_⟩
      simp [collectWords, hw, hwords, result_ok_bind, result_pure]

open Casper.BusMultFamily in
theorem multiplier_bus_present (c : Resolved) (a b : Word)
    (total : ∀ lane ∈ c.lanes,
      lane.fieldA.offset + lane.fieldA.width ≤ c.replicationA * a.width ∧
      lane.fieldB.offset + lane.fieldB.width ≤ c.replicationB * b.width ∧
      MultiplierLaneAdmissible lane.format) :
    ∃ word, busSpec c (a, b) = .ok word := by
  obtain ⟨words, hw⟩ := multiplier_lanes_present c.lanes
    (fun lane => laneSpec c lane (a, b)) (fun lane hl =>
      multiplier_lane_present c lane a b (total lane hl).1
        (total lane hl).2.1 (total lane hl).2.2)
  exact ⟨packWordsSpec words, by simp [busSpec, hw, mapResult]⟩

open Casper.TwiddleGeneralFamily in
theorem general_conversion_components_present (input : Casper.BusMultFamily.Word) (offset : Nat)
    (lanes : List Casper.BusConvertFamily.LaneConfig)
    (total : ∀ lane ∈ lanes, lane.overflow ≠ .error) :
    ∃ words, Casper.BusConvertFamily.gatherFields (convertComponents input offset lanes) = some words := by
  induction lanes generalizing offset with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      have head := total lane (by simp)
      obtain ⟨words, hw⟩ := ih (offset + lane.nIn)
        (fun other ho => total other (List.mem_cons_of_mem _ ho))
      have present : ∃ value,
          Casper.BusConvertFamily.conversion lane.quantization lane.overflow
            lane.nOut lane.bpIn lane.bpOut
            (Casper.BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
              (converterSlice input offset lane)) = some value := by
        cases ho : lane.overflow with
        | wrap => simp [Casper.BusConvertFamily.conversion]
        | saturate => simp [Casper.BusConvertFamily.conversion]
        | error => exact False.elim (head ho)
      obtain ⟨value, hv⟩ := present
      refine ⟨(lane.nOut, value) :: words, ?_⟩
      simp [convertComponents, hv, Casper.BusConvertFamily.gatherFields, hw]

open Casper.TwiddleGeneralFamily in
theorem general_finish_value_present (c : Casper.TwiddleGeneralFamily.Config)
    (total : NoErrorConversion c.converter) (input : Casper.BusMultFamily.Word) :
    ∃ word, finishValue c (.ok input) = .word word := by
  cases hc : c.converter with
  | none => exact ⟨input, by simp [finishValue, hc]⟩
  | some converter =>
      have ht : ∀ lane ∈ converter.lanes, lane.overflow ≠ .error := by
        simpa [NoErrorConversion, hc] using total
      obtain ⟨words, hw⟩ := general_conversion_components_present input 0 converter.lanes ht
      refine ⟨Casper.BusMultFamily.packWords (words.map fun field => ⟨field.1, field.2⟩), ?_⟩
      simp [finishValue, hc, convertedBus, hw, packageConverted]

/-- Configuration-only numerical admissibility for the general twiddle. The
slice bounds expose its actual inherited input widths; they do not repair a
floating width mismatch or assume any multiplier output value. -/
structure GeneralArithmeticAdmissible (c : Casper.TwiddleGeneralFamily.Config) : Prop where
  lanes : ∀ lane ∈ c.multiplier.lanes,
    lane.fieldA.offset + lane.fieldA.width ≤
      c.multiplier.replicationA * (2 * coefficientComponentWidth c.coefficient) ∧
    lane.fieldB.offset + lane.fieldB.width ≤ c.multiplier.replicationB * c.source.dataWidth ∧
    MultiplierLaneAdmissible lane.format
  conversion : NoErrorConversion c.converter

open Casper.TwiddleGeneralFamily in
theorem general_numeric_delivery (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (input : Nat → Casper.TwiddleGeneralFamily.Input)
    (total : GeneralArithmeticAdmissible c) (event : Nat) :
    ∃ packet word,
      (Casper.TwiddleGeneralFamily.execute c data input (event + totalDataLatency c data)).bwo = some packet ∧
      packet.value = .word word := by
  obtain ⟨coefficient, hc, hm⟩ := coefficient_delivery c data input event
  have hw := coefficient_present_packed_width c.coefficient data c.source.miscWidth
    (coefficientInput c.source input) (event + coefficientLatency c data) coefficient hc
  let a : Casper.BusMultFamily.Word := ⟨Casper.CoeffGenFamily.packedWidth coefficient, coefficient.packed⟩
  let b : Casper.BusMultFamily.Word := ⟨c.source.dataWidth, (input event).bi % 2 ^ c.source.dataWidth⟩
  obtain ⟨product, hp⟩ := multiplier_bus_present c.multiplier a b (by
    intro lane hl
    simpa only [a, b, hw] using total.lanes lane hl)
  obtain ⟨word, hv⟩ := general_finish_value_present c total.conversion product
  let packet : Casper.BusMultFamily.Packet DataResult :=
    ⟨event + coefficientLatency c data, .word word⟩
  refine ⟨packet, word, ?_, rfl⟩
  change executeData c data input (event + totalDataLatency c data) = some packet
  have hd := downstream_delivery c data input (event + coefficientLatency c data)
  simpa [totalDataLatency, Nat.add_assoc, multiplierInputs, routedInputs, hc, hm,
    packedInput_bi, hp, hv, packet, a, b] using hd

def TwiddleAdmissible : Casper.ButterflyDirectFamily.TwiddleConfig → Prop
  | .general c => GeneralArithmeticAdmissible c
  | _ => True

open Casper.ButterflyDirectFamily in
theorem admissible_twiddle_operands_present (p : Casper.ButterflyDirectFamily.Parameters)
    (twiddle : TwiddleConfig) (data : TwiddleEnvironment twiddle)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (event : Nat)
    (total : TwiddleAdmissible twiddle) :
    let output := executeTwiddleFor p twiddle data input
      (event + twiddleLatencyFor twiddle data)
    output.a.isSome = true ∧ output.b.isSome = true := by
  cases twiddle with
  | passThrough => exact simple_twiddle_operands_present p .passThrough data input event trivial
  | coeffZero delay => exact simple_twiddle_operands_present p (.coeffZero delay) data input event trivial
  | coeffOne delay => exact simple_twiddle_operands_present p (.coeffOne delay) data input event trivial
  | quarterTurn c => exact simple_twiddle_operands_present p (.quarterTurn c) data input event trivial
  | stageTwo c => exact simple_twiddle_operands_present p (.stageTwo c) data input event trivial
  | general c =>
      have ha := (general_twiddle_delivery c data input event).1
      obtain ⟨packet, word, hp, hv⟩ := general_numeric_delivery c data (generalInputs input) total event
      change (generalObservation c data (event + Casper.TwiddleGeneralFamily.totalDataLatency c data)
        (Casper.TwiddleGeneralFamily.execute c data (generalInputs input)
          (event + Casper.TwiddleGeneralFamily.totalDataLatency c data))).a.isSome = true ∧
        (generalObservation c data (event + Casper.TwiddleGeneralFamily.totalDataLatency c data)
        (Casper.TwiddleGeneralFamily.execute c data (generalInputs input)
          (event + Casper.TwiddleGeneralFamily.totalDataLatency c data))).b.isSome = true
      constructor
      · rw [ha]
        rfl
      · simp [generalObservation, generalWord, hp, hv]

/-- Actual numeric production from static primitive conditions. Storage mode,
enable stalls and sync history remain arbitrary. The theorem does not claim
that a produced word necessarily contains an admitted non-startup root event. -/
theorem simple_stage_numeric_progress (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (total : ArithmeticAdmissible stage.butterfly) (simple : SimpleTwiddle stage.butterfly.twiddle)
    (event : Nat) :
    (FftStageNFamily.execute stage policy coefficients input
      (event + FftStageNFamily.arithmeticLatency stage coefficients)).plus.isSome = true ∧
    (FftStageNFamily.execute stage policy coefficients input
      (event + FftStageNFamily.arithmeticLatency stage coefficients)).minus.isSome = true := by
  let childInput := FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input)
  have ht := simple_twiddle_operands_present stage.butterfly.source stage.butterfly.twiddle
    coefficients childInput event simple
  have hd := admissible_downstream_present stage.butterfly total childInput
    (Casper.ButterflyDirectFamily.executeTwiddle stage.butterfly coefficients childInput)
    (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients) ht.1 ht.2
  simpa only [FftStageNFamily.execute, FftStageNFamily.observe,
    Casper.ButterflyDirectFamily.execute, FftStageNFamily.arithmeticLatency, Nat.add_assoc] using hd

theorem admissible_stage_numeric_progress (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (total : ArithmeticAdmissible stage.butterfly) (twiddleTotal : TwiddleAdmissible stage.butterfly.twiddle)
    (event : Nat) :
    (FftStageNFamily.execute stage policy coefficients input
      (event + FftStageNFamily.arithmeticLatency stage coefficients)).plus.isSome = true ∧
    (FftStageNFamily.execute stage policy coefficients input
      (event + FftStageNFamily.arithmeticLatency stage coefficients)).minus.isSome = true := by
  let childInput := FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input)
  have ht := admissible_twiddle_operands_present stage.butterfly.source stage.butterfly.twiddle
    coefficients childInput event twiddleTotal
  have hd := admissible_downstream_present stage.butterfly total childInput
    (Casper.ButterflyDirectFamily.executeTwiddle stage.butterfly coefficients childInput)
    (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients) ht.1 ht.2
  simpa only [FftStageNFamily.execute, FftStageNFamily.observe,
    Casper.ButterflyDirectFamily.execute, FftStageNFamily.arithmeticLatency, Nat.add_assoc] using hd

def finalArithmeticLatency : {stages : List StageConfig} → Environment stages → Nat
  | _, .nil => 0
  | _, @Environment.cons stage _ _ coefficients tail =>
      match tail with
      | .nil => FftStageNFamily.arithmeticLatency stage coefficients
      | .cons _ _ _ => finalArithmeticLatency tail

def EndpointAdmissible : List StageConfig → Prop
  | [] => False
  | [stage] => ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle
  | _ :: next :: rest => EndpointAdmissible (next :: rest)

theorem cascade_numeric_progress {stages : List StageConfig} (environment : Environment stages)
    (total : EndpointAdmissible stages) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (event : Nat) :
    ((cascade environment async shift previous).values
      (event + finalArithmeticLatency environment)).plus.isSome = true ∧
    ((cascade environment async shift previous).values
      (event + finalArithmeticLatency environment)).minus.isSome = true := by
  induction environment generalizing previous with
  | nil => exact False.elim total
  | @cons stage rest policy coefficients tail ih =>
      cases tail with
      | nil =>
          exact admissible_stage_numeric_progress stage policy coefficients
            (connect async shift previous.values) total.1 total.2 event
      | @cons next remaining nextPolicy nextCoefficients remainingEnvironment =>
          exact ih total (executeStage stage policy coefficients async shift previous)

theorem public_numeric_progress (c : Config) (environment : Environment c.stages)
    (total : EndpointAdmissible c.stages) (input : Nat → Input) (event : Nat) :
    let normalized := normalizeEnvironment c.source.nInputs.toNat environment
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).plus.isSome = true ∧
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).minus.isSome = true :=
  cascade_numeric_progress (normalizeEnvironment c.source.nInputs.toNat environment)
    total c.source.async (fun t => (input t).shift) (seedTrace c.source input) event


theorem mapped_word_width {α : Type} (values : Option α) (pack : α → PackedWord)
    (width : Nat) (uniform : ∀ value, (pack value).width = width)
    (word : PackedWord) (present : values.map pack = some word) :
    word.width = width := by
  cases values with
  | none => cases present
  | some value =>
      have he : pack value = word := Option.some.inj present
      exact (congrArg (fun result : PackedWord => result.width) he).symm.trans (uniform value)

open Casper.ButterflyDirectFamily in
theorem butterfly_overflow_trace_width (c : Casper.ButterflyDirectFamily.Config)
    (converted : Nat → ConvertedSample) (t : Nat) (word : PackedWord)
    (present : overflowTrace c converted t = some word) :
    word.width = (overflowPortWidth c.source).toNat := by
  cases hc : c.converter with
  | none =>
      have hf := converter_none_is_floating c hc
      have hp : some (⟨c.source.nInputs.toNat, 0⟩ : PackedWord) = some word := by
        simpa only [overflowTrace, hc] using present
      have hw : word.width = c.source.nInputs.toNat :=
        (congrArg (fun result : PackedWord => result.width) (Option.some.inj hp)).symm
      simpa [overflowPortWidth, hf] using hw
  | some cv =>
      have hf := converter_some_is_fixed c cv hc
      have hw : word.width = c.source.nInputs.toNat := by
        cases t with
        | zero =>
            have hp : some (⟨c.source.nInputs.toNat, 0⟩ : PackedWord) = some word := by
              simpa only [overflowTrace, hc, pipeline] using present
            exact (congrArg (fun result : PackedWord => result.width) (Option.some.inj hp)).symm
        | succ t =>
            apply mapped_word_width
              (pipeline (conversionCycles c) (fun s => (converted s).flags) (flagFill c) t)
              (groupedOverflow c.source.nInputs.toNat) c.source.nInputs.toNat
              (fun _ => rfl) word
            simpa only [overflowTrace, hc, pipeline] using present
      simpa [overflowPortWidth, hf] using hw

theorem butterfly_overflow_width (c : Casper.ButterflyDirectFamily.Config)
    (coefficients : Casper.ButterflyDirectFamily.TwiddleEnvironment c.twiddle)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (t : Nat) (word : PackedWord)
    (present : (Casper.ButterflyDirectFamily.execute c coefficients input t).overflow = some word) :
    word.width = (Casper.ButterflyDirectFamily.overflowPortWidth c.source).toNat := by
  exact butterfly_overflow_trace_width c
    (Casper.ButterflyDirectFamily.trace c coefficients input).converted t word present

theorem stage_overflow_width (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input)
    (t : Nat) (word : PackedWord)
    (present : (FftStageNFamily.execute stage policy coefficients input t).overflow = some word) :
    word.width = overflowWidthAfter policy.overflowInputWidth stage := by
  let child := Casper.ButterflyDirectFamily.execute stage.butterfly coefficients
    (FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input))
  cases t with
  | zero =>
      have hp : some (⟨overflowWidthAfter policy.overflowInputWidth stage, 0⟩ : PackedWord) =
          some word := by
        simpa only [FftStageNFamily.execute, FftStageNFamily.observe,
          FftStageNFamily.overflowFill, FftStageNFamily.clockDelay,
          Casper.ButterflyDirectFamily.pipeline, overflowWidthAfter] using present
      exact (congrArg (fun result : PackedWord => result.width) (Option.some.inj hp)).symm
  | succ t =>
      have hm : FftStageNFamily.joinedOverflow policy input child t = some word := by
        simpa only [FftStageNFamily.execute, FftStageNFamily.observe,
          FftStageNFamily.clockDelay, Casper.ButterflyDirectFamily.pipeline, child] using present
      cases hc : (child t).overflow with
      | none =>
          simp only [FftStageNFamily.joinedOverflow, hc, Option.map_none] at hm
          cases hm
      | some previous =>
          have hw := butterfly_overflow_width stage.butterfly coefficients
            (FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input))
            t previous hc
          let joined : PackedWord :=
            ⟨max policy.overflowInputWidth previous.width,
              ((input t).ofIn % 2 ^ policy.overflowInputWidth) |||
                (previous.bits % 2 ^ previous.width)⟩
          have he : joined = word := by
            apply Option.some.inj
            simpa only [FftStageNFamily.joinedOverflow, hc, Option.map_some, joined] using hm
          have hwidth : word.width = max policy.overflowInputWidth previous.width :=
            (congrArg (fun result : PackedWord => result.width) he).symm
          rw [hwidth, hw]
          rfl

/-- Nominal width of the actual successive overflow OR outputs. -/
def finalOverflowWidth : Nat → List StageConfig → Nat
  | incoming, [] => incoming
  | incoming, stage :: rest => finalOverflowWidth (overflowWidthAfter incoming stage) rest

theorem normalized_cascade_overflow_width {stages : List StageConfig}
    (environment : Environment stages) (async : Bool) (shift : Nat → Nat) :
    ∀ (incoming : Nat) (previous : Trace),
      (∀ (t : Nat) (word : PackedWord),
        (previous.values t).overflow = some word → word.width = incoming) →
      ∀ (t : Nat) (word : PackedWord),
        ((cascade (normalizeEnvironment incoming environment) async shift previous).values t).overflow =
          some word →
        word.width = finalOverflowWidth incoming stages := by
  induction environment with
  | nil =>
      intro incoming previous previousWidth t word present
      exact previousWidth t word present
  | @cons stage rest policy coefficients tail ih =>
      intro incoming previous _ t word present
      exact ih (overflowWidthAfter incoming stage)
        (executeStage stage { policy with overflowInputWidth := incoming } coefficients
          async shift previous)
        (fun clock value hv => stage_overflow_width stage
          { policy with overflowInputWidth := incoming } coefficients
          (connect async shift previous.values) clock value hv)
        t word present

theorem cascade_overflow_lanes (n : Nat) (stages : List StageConfig)
    (h : ∀ stage ∈ stages, stage.lanes = n) : finalOverflowWidth n stages = n := by
  induction stages with
  | nil => rfl
  | cons stage tail ih =>
      have lanes : stage.source.nInputs.toNat = n := h stage (by simp)
      have hsource := Casper.ButterflyDirectFamily.resolve_source _ _ stage.bfReady
      have hw : overflowWidthAfter n stage = n := by
        simp [overflowWidthAfter, Casper.ButterflyDirectFamily.overflowPortWidth, hsource,
          FftStageNFamily.butterflyParameters, lanes]
      rw [finalOverflowWidth, hw]
      exact ih (fun st hs => h st (by simp [hs]))

theorem public_overflow_lane_count (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (t : Nat) (word : PackedWord)
    (present : ((execute c environment input).values t).overflow = some word) :
    word.width = c.source.nInputs.toNat := by
    refine Eq.trans ?_ (cascade_overflow_lanes _ c.stages c.stage_lanes)
    apply normalized_cascade_overflow_width environment c.source.async
      (fun s => (input s).shift) c.source.nInputs.toNat (seedTrace c.source input) ?_ t word present
    intro clock value hv
    have he : (⟨c.source.nInputs.toNat, 0⟩ : PackedWord) = value := Option.some.inj hv
    exact (congrArg (fun result : PackedWord => result.width) he).symm

theorem stage_butterfly_async (stage : StageConfig) :
    stage.butterfly.source.async = stage.source.async := by
  have hs := Casper.ButterflyDirectFamily.resolve_source
    (FftStageNFamily.butterflyParameters stage.source) stage.butterfly stage.bfReady
  simpa only [FftStageNFamily.butterflyParameters] using
    congrArg Casper.ButterflyDirectFamily.Parameters.async hs

theorem butterfly_valid_port_shape (c : Casper.ButterflyDirectFamily.Config)
    (coefficients : Casper.ButterflyDirectFamily.TwiddleEnvironment c.twiddle)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (t : Nat) :
    (Casper.ButterflyDirectFamily.execute c coefficients input t).valid.isSome = c.source.async := by
  cases ha : c.source.async <;>
    simp only [Casper.ButterflyDirectFamily.execute,
      Casper.ButterflyDirectFamily.executeAfterTwiddle,
      Casper.ButterflyDirectFamily.publicObservation, ha, Bool.false_eq_true,
      ite_false, ite_true, Option.isSome_none, Option.isSome_some]

theorem stage_valid_port_shape (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (input : Nat → FftStageNFamily.Input) (t : Nat) :
    (FftStageNFamily.execute stage policy coefficients input t).valid.isSome = stage.source.async := by
  change (Casper.ButterflyDirectFamily.execute stage.butterfly coefficients
    (FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input)) t).valid.isSome =
      stage.source.async
  exact (butterfly_valid_port_shape stage.butterfly coefficients
    (FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input)) t).trans
      (stage_butterfly_async stage)

theorem cascade_valid_port_shape {stages : List StageConfig} (environment : Environment stages)
    (async : Bool) (shift : Nat → Nat) :
    (∀ stage, stage ∈ stages → stage.source.async = async) →
    ∀ (previous : Trace), (∀ t, (previous.values t).valid.isSome = async) →
      ∀ t, ((cascade environment async shift previous).values t).valid.isSome = async := by
  induction environment with
  | nil =>
      intro _ previous previousMode t
      exact previousMode t
  | @cons stage rest policy coefficients tail ih =>
      intro modes previous _ t
      exact ih (fun child hchild => modes child (List.mem_cons_of_mem stage hchild))
        (executeStage stage policy coefficients async shift previous)
        (fun clock =>
          (stage_valid_port_shape stage policy coefficients
            (connect async shift previous.values) clock).trans (modes stage (by simp))) t

theorem seed_valid_port_shape (p : Parameters) (input : Nat → Input) (t : Nat) :
    ((seedTrace p input).values t).valid.isSome = p.async := by
  cases ha : p.async <;> simp [seedTrace, seedValues, ha]

/-- The outer Option is exactly the generated dvalid port's presence; this
does not identify the inner model-fill value with a hardware-valid signal. -/
theorem public_valid_port_shape (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (t : Nat) :
    ((execute c environment input).values t).valid.isSome = c.source.async := by
  exact cascade_valid_port_shape (normalizeEnvironment c.source.nInputs.toNat environment)
    c.source.async (fun s => (input s).shift)
    (fun stage hstage => c.stage_async stage hstage) (seedTrace c.source input)
    (seed_valid_port_shape c.source input) t


/-- Joint numeric and event progress through the actual composed cascade.
Input-side storage/selector service and static primitive legality suffice;
neither child correctness nor any desired output value is a hypothesis. -/
theorem cascade_final_complete_delivery {priorStages : List StageConfig}
    (before : Environment priorStages) (stage : StageConfig) (policy : StagePolicy)
    (coefficients : StageCoefficients stage) (async : Bool) (shift : Nat → Nat)
    (previous : Trace) (event : Nat) (a b : FftStageNFamily.Origin)
    (arithmetic : ArithmeticAdmissible stage.butterfly)
    (twiddle : TwiddleAdmissible stage.butterfly.twiddle)
    (serviceA : FrontAService stage policy
      (connect async shift (cascade before async shift previous).values) a event)
    (serviceB : FrontBService stage policy
      (connect async shift (cascade before async shift previous).values) b event) (second : Bool) :
    let output := cascade (appendEnvironment before (.cons policy coefficients .nil)) async shift previous
    let time := event + FftStageNFamily.arithmeticLatency stage coefficients
    ((output.values time).plus.isSome = true ∧ (output.values time).minus.isSome = true) ∧
      output.lineage time second =
        .arithmetic stage.source.fftStage second
          (event + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
          (resolveOrigin (cascade before async shift previous) (some a))
          (resolveOrigin (cascade before async shift previous) (some b))
          (resolveOrigin (cascade before async shift previous) (some b)) := by
  constructor
  · simpa only [cascade_append, cascade, executeStage] using
      admissible_stage_numeric_progress stage policy coefficients
        (connect async shift (cascade before async shift previous).values)
        arithmetic twiddle event
  · exact cascade_final_service_lineage before stage policy coefficients async shift previous
      event a b serviceA serviceB second

/-! Typed saved-state snapshots retain the canvas and selector versions.
The comparison inputs are resolved, typed values. A raw hash hit, including a
collision, cannot authorize reuse without actual parameter equality. -/
structure SavedState where
  snapshotVersion : Nat
  drawingVersion : Nat
  drawVersion : Nat
  request : Parameters
  selectors : List Int × List Int
  deriving DecidableEq

def currentState (p : Parameters) : SavedState := ⟨3, 1, 2, p, (p.multSpec, p.shiftSchedule)⟩

def sameState (p : Parameters) (previous : Option SavedState) (hashHit : Bool) : Bool :=
  hashHit && decide (previous = some (currentState p))

theorem selector_miss (p : Parameters) (s : SavedState) (hashHit : Bool)
    (changed : s.selectors ≠ (p.multSpec, p.shiftSchedule)) :
    sameState p (some s) hashHit = false := by
  have diff : s ≠ currentState p := fun h => changed (congrArg SavedState.selectors h)
  simp [sameState, diff]

inductive DrawingDecision
  | keep
  | clear
  | small
  | reject (stage : Nat) (reason : SourceFailure)
  | generate
  deriving DecidableEq

/-- Decisions up to the first edit. A short enabled shift schedule can still
fail later in the per-stage loop, after earlier connections have changed. -/
def beforeEdit (p : Parameters) (hit : Bool) : DrawingDecision :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then if hit then .keep else .clear
  else if p.fftSize < 2 then .small
  else match formatFailure p with
    | some reason => .reject 0 reason
    | none =>
      if hit then .keep
      else match multiplierStopIndex (normalizeMultiplierSpec p.fftSize.toNat p.multSpec) with
        | some i => .reject (i + 1) .invalidMultiplier
        | none => .generate

theorem invalid_format_even_on_hit (p : Parameters) (hit : Bool) (reason : SourceFailure)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize)
    (bad : formatFailure p = some reason) :
    beforeEdit p hit = .reject 0 reason := by
  simp [beforeEdit, hn, Int.not_lt.mpr hs, bad]

theorem validation_precedes_deletion (p : Parameters)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize) :
    beforeEdit p false = .generate ↔ validationFailure p = none := by
  cases hf : formatFailure p <;>
    cases hi : multiplierStopIndex (normalizeMultiplierSpec p.fftSize.toNat p.multSpec) <;>
    simp [beforeEdit, hn, Int.not_lt.mpr hs, validationFailure, hf, hi]

theorem successful_edit_paths (c : Config) :
    beforeEdit c.source true = .keep ∧ beforeEdit c.source false = .generate := by
  exact ⟨by simp [beforeEdit, c.nonempty, Int.not_lt.mpr c.sizeLowerBound, c.input_validation.1],
    (validation_precedes_deletion _ c.nonempty c.sizeLowerBound).mpr c.validated⟩

def stageEdit (s : Casper.ButterflyDirectFamily.EditorState)
    (old request : FftStageNFamily.Parameters) : FftStageNFamily.Parameters :=
  Casper.ButterflyDirectFamily.applyChildEdit s old request request

/-- A parent hit leaves the previous child intact. Reused children can also
independently hit, including forced reuse of stale links. -/
theorem stage_edit_paths (p : Parameters) (index : Nat) (stage : StageConfig)
    (ready : ReadyAt p index stage) (s : Casper.ButterflyDirectFamily.EditorState)
    (old : FftStageNFamily.Parameters) :
    ∃ downshift, shiftChoice p index = some downshift ∧
      stageEdit s old stage.source =
        if Casper.ButterflyDirectFamily.retained s then old
        else stageParameters p index (delayChoice p index) downshift := by
  obtain ⟨bram, downshift, hd, hs, hr⟩ := ready
  refine ⟨downshift, hs, ?_⟩
  rw [stageEdit, Casper.ButterflyDirectFamily.cache_paths, hd,
    FftStageNFamily.resolve_source _ _ hr]
  simp

theorem ready_stage_bram (p : Parameters) (index : Nat) (stage : StageConfig)
    (ready : ReadyAt p index stage) :
    FftStageNFamily.effectiveBram stage.source = true ↔
      1 ≤ p.bramLatency ∧ stageGap p index > p.delaysBitLimit ∧
        p.bramLatency < (2 ^ (stageGap p index).toNat : Nat) := by
  obtain ⟨bram, downshift, hd, _, hr⟩ := ready
  rw [FftStageNFamily.bram_selection_exact, FftStageNFamily.resolve_source _ _ hr]
  change (bram = true ∧ 2 ^ (stageGap p index).toNat ≠ (1 : Nat) ∧
    1 ≤ p.bramLatency ∧ p.bramLatency ≤ (2 ^ (stageGap p index).toNat : Nat)) ↔ _
  rw [← hd, numeric_bram_exact]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by omega, h.1, by omega⟩

theorem resolved_ram_layout (stage : StageConfig)
    (h : FftStageNFamily.effectiveBram stage.source = true) :
    0 < FftStageNFamily.stageGap stage.source ∧
    (∃ width, FftStageNFamily.selectedLayout stage.source = some width) ∧
    (FftStageNFamily.delayDepth stage.source ≤ 131072 →
      FftStageNFamily.dataPathWidth stage.source ≤ 7344) :=
  ⟨stage.memoryAddressWidth h, stage.memoryFinite h, stage.shallowWidth h⟩

theorem resolved_float_buffers (c : Config) (stage : StageConfig)
    (h : stage ∈ c.stages) (hf : c.source.floating = true) :
    stage.source.inputBitWidth = inputWidth c.source ∧
    stage.source.binPtIn = 0 ∧ stage.source.bitgrowth = false ∧
    FftStageNFamily.dataPathWidth stage.source = inputWidth c.source * c.source.nInputs * 2 ∧
    stage.butterfly.source.inputBitWidth = inputWidth c.source := by
  obtain ⟨i, _, bram, down, _, _, hr⟩ := c.stage_source stage h
  rw [Casper.ButterflyDirectFamily.resolve_source _ _ stage.bfReady,
    FftStageNFamily.resolve_source _ _ hr]
  by_cases hsel : c.source.floatSelection = 2 <;>
    simp [stageParameters, stageGrowth, stageWidth, inputWidth, effectiveBinPt, hf, hsel,
      exponentWidth, fractionWidth, FftStageNFamily.dataPathWidth,
      FftStageNFamily.effectiveWidth, FftStageNFamily.floatingComponentWidth,
      FftStageNFamily.exponentBits, FftStageNFamily.fractionBits,
      FftStageNFamily.butterflyParameters]

theorem Config.exact_stage_indices (c : Config) (stage : StageConfig) (_h : stage ∈ c.stages) :
    1 ≤ stage.source.fftStage ∧ stage.source.fftStage ≤ 54 ∧
    FftStageNFamily.stageGap stage.source ≤ 53 ∧
    stage.source.bramLatency.natAbs ≤ 2^53 ∧ FftStageNFamily.dataPathWidth stage.source ≤ 2^53 := by
  have e := stage.geometry.2.2.2.2.2.2
  exact ⟨stage.stageRange.1, e.2.1, e.1, e.2.2.2.1, e.2.2.2.2.1⟩

/-- The downstream wideband helper groups this bus. At the core interface
the raw bits still belong to groups, even if there are more groups than streams. -/
theorem wideband_group_bus (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (t : Nat) (word : PackedWord)
    (streams lanesPerStream : Nat)
    (packing : streams * lanesPerStream = c.source.nInputs.toNat * 4)
    (present : ((execute c environment input).values t).overflow = some word) :
    word.width = (streams * lanesPerStream) / 4 ∧
    (lanesPerStream = 4 → word.width = streams) := by
  rw [public_overflow_lane_count c environment input t word present, packing]
  exact ⟨by omega, by intro h; rw [h] at packing; omega⟩

/-! These properties apply to the actual resolved butterfly of every stage.
The parent obtains these guarantees from the repaired child proofs. -/

open Casper.ButterflyDirectFamily in
theorem stage_resolved_error_and_round_even (stage : StageConfig) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    (stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (stage.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  Casper.ButterflyDirectFamily.resolved_error_and_round_even stage.butterfly cv hc l hl

open Casper.ButterflyDirectFamily in
theorem stage_resolved_rounding_flag (stage : StageConfig) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (input : PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  Casper.ButterflyDirectFamily.resolved_rounding_flag stage.butterfly cv hc input pre l post layout

open Casper.ButterflyDirectFamily in
theorem stage_generated_dsp48_adders (stage : StageConfig) (h : stage.butterfly.source.dsp48Adders = true) :
    stage.butterfly.plus.implementation = "DSP48 core" ∧ stage.butterfly.minus.implementation = "DSP48 core" ∧
    stage.butterfly.plus.latency = 2 ∧ stage.butterfly.minus.latency = 2 :=
  Casper.ButterflyDirectFamily.generated_dsp48_adders stage.butterfly h

open Casper.ButterflyDirectFamily in
theorem stage_delegated_converter_popups (stage : StageConfig) (v : BusConvertFamily.Configuration)
    (hv : stage.butterfly.converter = some v) :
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
  Casper.ButterflyDirectFamily.delegated_converter_popups stage.butterfly v hv

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem stage_delegated_stage_widths (stage : StageConfig) (s : TwiddleStage2.Config)
    (hs : stage.butterfly.twiddle = .stageTwo s) (hf : stage.butterfly.source.floating = true) :
    let w := outputComponentWidth stage.butterfly.source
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
  Casper.ButterflyDirectFamily.delegated_stage_widths stage.butterfly s hs hf

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem stage_delegated_stage_delay (stage : StageConfig) (s : TwiddleStage2.Config)
    (hs : stage.butterfly.twiddle = .stageTwo s) (input : Nat → Casper.ButterflyDirectFamily.Input) (t : Nat) :
    (s.total : Int) = stage.butterfly.source.bramLatency +
      (stage.butterfly.source.multLatency + stage.butterfly.source.convLatency + effectiveAddLatency stage.butterfly.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + stage.butterfly.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t :=
  Casper.ButterflyDirectFamily.delegated_stage_delay stage.butterfly s hs input t

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_general_widths (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = true) (u : Casper.ButterflyDirectFamily.Input) :
    let x := generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (outputBusWidth stage.butterfly.source).toNat ∧
    (preSplit g.source).widths = .row [outputBusWidth stage.butterfly.source,
      outputBusWidth stage.butterfly.source + 1 + if stage.butterfly.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, outputBusWidth stage.butterfly.source] ++ if stage.butterfly.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (stage.butterfly.source.async = true → unpackEnable side = u.enable) :=
  Casper.ButterflyDirectFamily.delegated_general_widths stage.butterfly g hg hf u

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_general_error (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g)
    (he : stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") :
    g.overflowCode = 2 ∧
    (stage.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (stage.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  Casper.ButterflyDirectFamily.delegated_general_error stage.butterfly g hg he

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_even_selector (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = true)
    (hq : stage.butterfly.source.quantization = "Round  (unbiased: Even Values)") :
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < stage.butterfly.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization stage.butterfly.source.nInputs.toNat).linear i) =
          some .roundEven :=
  Casper.ButterflyDirectFamily.delegated_even_selector stage.butterfly g hg hf hq

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_post_pipeline (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    (postPipelineLatency g.source : Int) = max 0 stage.butterfly.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = stage.butterfly.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < stage.butterfly.source.addPipeLatency →
      Casper.TwiddleGeneralFamily.wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      Casper.TwiddleGeneralFamily.wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) :=
  Casper.ButterflyDirectFamily.delegated_post_pipeline stage.butterfly g hg

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_redraw (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = false)
    (old : BusMultFamily.Params) :
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source :=
  Casper.ButterflyDirectFamily.delegated_redraw stage.butterfly g hg hf old

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_shared_memory (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters stage.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  Casper.ButterflyDirectFamily.delegated_shared_memory stage.butterfly g hg l hl plan raw child hr hmode

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_wide_rom (stage : StageConfig) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    g.coefficient.source = coefficientParameters (generalParameters stage.butterfly.source) g.rounding ∧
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
  Casper.ButterflyDirectFamily.delegated_wide_rom stage.butterfly g hg

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem stage_delegated_quarter_turn (stage : StageConfig) (q : QuarterTurnConfig)
    (hq : stage.butterfly.twiddle = .quarterTurn q) :
    let w := outputComponentWidth stage.butterfly.source
    stage.butterfly.source.floating = true ∧ stage.butterfly.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate stage.butterfly.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q) :=
  Casper.ButterflyDirectFamily.delegated_quarter_turn stage.butterfly q hq

end Casper.Blocks.BiplexCoreFamily

namespace Casper.Blocks.BiplexCoreFamily
namespace Simulink
open Casper.Simulink

variable (c : Config) (env : Environment c.stages)

def inputs : Ports :=
  join (bus Bool (packed (2 * c.source.nInputs.toNat * (inputWidth c.source).toNat)))
    (join (single (unsignedTy c.source.fftSize.toNat))
      (bus (PLift (c.source.async = true)) flagTy))

def outputs : Ports :=
  ButterflyDirectFamily.Simulink.resultPorts (lastDataWidth c.stages)
    (finalOverflowWidth c.source.nInputs.toNat c.stages) c.source.async

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  { pol1 := ((x t).data (.inl false)).toNat
    pol2 := ((x t).data (.inl true)).toNat
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : c.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : StageOutput) : PortFrame (outputs c) :=
  ButterflyDirectFamily.Simulink.decode y

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ (execute c env (encode c x)).values⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ trace, FamilyContract c env (encode c x) trace ∧
      (block c env).run x = decode c ∘ trace.values :=
  ⟨_, family_contract c env (encode c x), rfl⟩

end Simulink
end Casper.Blocks.BiplexCoreFamily
