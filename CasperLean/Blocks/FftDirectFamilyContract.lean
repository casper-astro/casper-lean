import CasperLean.Core.Ports
import CasperLean.Blocks.FftDirectFamilyModel

/-!
Independent public relation for the generated network.  Its existential traces
obey the accepted numerical child contracts, source packing/wiring equations,
explicit undefined-wire completion, and direct clock-index overflow formulas.
Neither the parent executor nor child execution is called by FamilyContract.
-/
namespace Casper.FftDirectFamily

inductive UniformPackingContract (width : Nat) : List Nat → Nat → Prop
  | nil : UniformPackingContract width [] 0
  | cons (head : Nat) (tail : List Nat) (packedTail : Nat)
      (packed : UniformPackingContract width tail packedTail) :
      UniformPackingContract width (head :: tail)
        ((head % 2 ^ width) * 2 ^ (width * tail.length) + packedTail)

theorem uniform_packing_contract (width : Nat) (values : List Nat) :
    UniformPackingContract width values (packUniform width values) := by
  induction values with
  | nil => exact .nil
  | cons head tail ih => exact .cons head tail _ ih

theorem uniform_packing_unique (width : Nat) (values : List Nat) (bits : Nat)
    (h : UniformPackingContract width values bits) : bits = packUniform width values := by
  induction h with
  | nil => rfl
  | cons head tail packedTail _ ih => simp only [packUniform, ih]

structure InitialWiringContract (p : Parameters) (input : Input) (wires : Wires) : Prop where
  a : ∃ bits, UniformPackingContract (entryComponentWordWidth p)
      (entryValues p input false) bits ∧
    wires.a = some ⟨entryComponentWordWidth p * firstHalfLanes p, bits⟩
  b : ∃ bits, UniformPackingContract (entryComponentWordWidth p)
      (entryValues p input true) bits ∧
    wires.b = some ⟨entryComponentWordWidth p * firstHalfLanes p, bits⟩
  sync : wires.sync = some input.sync
  enable : wires.enable = some (if p.async then input.enable else true)
  shift : wires.shift = decide (input.shift / 2 ^ 0 % 2 = 1)

structure InterstageWiringContract (p : Parameters) (stage group : Nat)
    (previous : ButterflyDirectFamily.Output) (input : Input) (wires : Wires) : Prop where
  a : wires.a = (if group % 2 = 0 then previous.plus else previous.minus).map
    (fun word => ⟨intermediateHalfWidth p stage,
      (word.bits / 2 ^ (word.width - intermediateHalfWidth p stage)) %
        2 ^ intermediateHalfWidth p stage⟩)
  b : wires.b = (if group % 2 = 0 then previous.plus else previous.minus).map
    (fun word => ⟨intermediateHalfWidth p stage,
      (word.bits / 2 ^ (word.width - intermediateHalfWidth p stage -
        intermediateHalfWidth p stage)) % 2 ^ intermediateHalfWidth p stage⟩)
  sync : wires.sync = previous.sync
  enable : wires.enable = if p.async then previous.valid.getD none else some true
  shift : wires.shift = decide (input.shift / 2 ^ (stage + 1) % 2 = 1)

def WiringContract (p : Parameters) (input : Nat → Input)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) :
    Nat → Nat → Nat → Wires → Prop
  | 0, _, time, wires => InitialWiringContract p (input time) wires
  | stage + 1, group, time, wires =>
      InterstageWiringContract p stage group (traces stage (group / 2) time)
        (input time) wires

structure CompletionContract (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) (completed : ButterflyDirectFamily.Input) : Prop where
  a : completed.ai = match wires.a with
    | none => env.dataCompletion stage group false time
    | some word => word.bits
  b : completed.bi = match wires.b with
    | none => env.dataCompletion stage group true time
    | some word => word.bits
  sync : completed.sync = match wires.sync with
    | none => env.controlCompletion stage group false time
    | some value => value
  enable : completed.enable = match wires.enable with
    | none => env.controlCompletion stage group true time
    | some value => value
  shift : completed.shift = wires.shift

def OverflowSpecification (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    Option ButterflyDirectFamily.PackedWord :=
  if stageCount p = 1 then (traces 0 0 time).overflow
  else ButterflyDirectFamily.clockSpecification 2
    (fun prior => combineStreamMasks p
      (ButterflyDirectFamily.clockSpecification 2 (aggregateStageOverflow p traces)
        (some ⟨overflowWideWidth p, 0⟩) prior))
    (some ⟨streamCount p, 0⟩) time

structure OutputContract (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat)
    (output : Output) : Prop where
  data : ∀ stream bin, stream < streamCount p → bin < laneCount p →
    output.data stream bin =
      (if bitReverse (stageCount p) bin % 2 = 0 then
        (traces (stageCount p - 1) (bitReverse (stageCount p) bin / 2) time).plus
       else
        (traces (stageCount p - 1) (bitReverse (stageCount p) bin / 2) time).minus).map
          (fun word => ⟨finalWordWidth p,
            (word.bits / 2 ^ (word.width - stream * finalWordWidth p - finalWordWidth p)) %
              2 ^ finalWordWidth p⟩)
  sync : output.sync = (traces (stageCount p - 1) 0 time).sync
  overflow : output.overflow = OverflowSpecification p traces time
  valid : output.valid = if p.async then (traces (stageCount p - 1) 0 time).valid else none

/-- Exact source configuration, all internal child arithmetic/control relations,
every public output and optional sideband, for arbitrary unbounded histories.
Only physically generated stage/group and stream/bin indices are constrained. -/
def FamilyContract (network : Network) (env : Environment network) (input : Nat → Input)
    (output : Nat → Output) : Prop :=
  ∃ (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output)
    (wires : Nat → Nat → Nat → Wires)
    (completed : Nat → Nat → Nat → ButterflyDirectFamily.Input),
    (∀ stage group, stage < stageCount network.source → group < 2 ^ stage →
      (network.child stage group).source = stageParameters network.source stage group) ∧
    (∀ stage group, stage < stageCount network.source → group < 2 ^ stage → ∀ time,
      WiringContract network.source input traces stage group time (wires stage group time)) ∧
    (∀ stage group, stage < stageCount network.source → group < 2 ^ stage → ∀ time,
      CompletionContract network env stage group time (wires stage group time)
        (completed stage group time)) ∧
    (∀ stage group, stage < stageCount network.source → group < 2 ^ stage →
      ButterflyDirectFamily.FamilyContract (network.child stage group)
        (env.coefficients stage group) (completed stage group) (traces stage group)) ∧
    ∀ time, OutputContract network.source traces time (output time)

theorem initial_wiring_contract (p : Parameters) (input : Input) :
    InitialWiringContract p input (initialWires p input) := by
  constructor
  · exact ⟨_, uniform_packing_contract _ _, rfl⟩
  · exact ⟨_, uniform_packing_contract _ _, rfl⟩
  · rfl
  · rfl
  · rfl

theorem interstage_wiring_contract (p : Parameters) (stage group : Nat)
    (previous : ButterflyDirectFamily.Output) (input : Input) :
    InterstageWiringContract p stage group previous input
      (internalWires p stage group previous input) := by
  constructor
  · simp only [internalWires, sliceWire, selectedButterflyBus, Nat.zero_mul, Nat.sub_zero]
  · simp only [internalWires, sliceWire, selectedButterflyBus, Nat.one_mul]
  · rfl
  · rfl
  · rfl

theorem stage_wiring_contract (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat) :
    WiringContract network.source input (stageTrace network env input) stage group time
      (stageWires network env input stage group time) := by
  cases stage with
  | zero => exact initial_wiring_contract _ _
  | succ stage => exact interstage_wiring_contract _ _ _ _ _

theorem complete_wires_contract (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) :
    CompletionContract network env stage group time wires
      (completeWires network env stage group time wires) := by
  constructor
  · cases h : wires.a <;> simp [completeWires, h]
  · cases h : wires.b <;> simp [completeWires, h]
  · cases h : wires.sync <;> simp [completeWires, h]
  · cases h : wires.enable <;> simp [completeWires, h]
  · rfl

theorem each_child_source (network : Network) (stage group : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage) :
    (network.child stage group).source = stageParameters network.source stage group :=
  ButterflyDirectFamily.resolve_source _ _ (network.childReady stage group hs hg)

theorem each_child_contract (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group : Nat) :
    ButterflyDirectFamily.FamilyContract (network.child stage group)
      (env.coefficients stage group) (stageInputs network env input stage group)
      (stageTrace network env input stage group) := by
  rw [stageTrace_is_child_execution]
  exact ButterflyDirectFamily.family_contract _ _ _

theorem overflow_contract (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    combinedOverflow p traces time = OverflowSpecification p traces time := by
  unfold combinedOverflow OverflowSpecification
  split
  · rfl
  · simp only [firstOverflowRegisters, ButterflyDirectFamily.pipeline_contract]

theorem observation_contract (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    OutputContract p traces time (publicObservation p traces time) := by
  constructor
  · intro stream bin _ _
    rfl
  · rfl
  · exact overflow_contract p traces time
  · rfl

theorem family_contract (network : Network) (env : Environment network)
    (input : Nat → Input) : FamilyContract network env input (execute network env input) := by
  refine ⟨stageTrace network env input, stageWires network env input,
    stageInputs network env input, ?_, ?_, ?_, ?_, ?_⟩
  · exact each_child_source network
  · intro stage group _ _ time
    exact stage_wiring_contract network env input stage group time
  · intro stage group _ _ time
    exact complete_wires_contract network env stage group time _
  · intro stage group _ _
    exact each_child_contract network env input stage group
  · exact observation_contract network.source (stageTrace network env input)

structure ChildOutcome where
  stage : Nat
  group : Nat
  result : ButterflyDirectFamily.Resolution

/-- Finite, source-ordered child resolution table, including empty/rejected and
unresolved child branches. No child correctness predicate is an input. -/
def childOutcomes (p : Parameters) : List ChildOutcome :=
  (List.range (stageCount p)).flatMap fun stage =>
    (List.range (2 ^ stage)).map fun group =>
      ⟨stage, group, ButterflyDirectFamily.resolve (stageParameters p stage group)⟩

def childResultReady : ButterflyDirectFamily.Resolution → Bool
  | .ready _ => true
  | _ => false

def allChildrenReady (p : Parameters) : Bool :=
  (childOutcomes p).all fun outcome => childResultReady outcome.result

inductive StageResolution
  | ready
  | scheduleIndexFailure (stage : Nat)
  | childResult (stage group : Nat) (result : ButterflyDirectFamily.Resolution)

/-- Unlike the diagnostic table, this source-order interpreter stops at the
first schedule-index error or first child that does not resolve to ready. -/
def resolveStageCells : List StageCell → StageResolution
  | [] => .ready
  | cell :: rest =>
      match cell.request with
      | .scheduleIndexFailure stage => .scheduleIndexFailure stage
      | .child parameters =>
          match ButterflyDirectFamily.resolve parameters with
          | .ready _ => resolveStageCells rest
          | result => .childResult cell.stage cell.group result

def sourceStageCells (p : Parameters) : List StageCell :=
  (List.range (stageCount p)).flatMap (plannedStage p)

inductive SourceResolution
  | request (outcome : RequestOutcome)
  | stages (outcome : StageResolution)

def resolveSource (context : InitializationContext) (p : Parameters) : SourceResolution :=
  match buildRequest context p with
  | .planned _ => .stages (resolveStageCells (sourceStageCells p))
  | other => .request other

theorem first_schedule_failure_stops (cell : StageCell) (rest : List StageCell) (stage : Nat)
    (h : cell.request = .scheduleIndexFailure stage) :
    resolveStageCells (cell :: rest) = .scheduleIndexFailure stage := by
  simp [resolveStageCells, h]

theorem ready_child_continues (cell : StageCell) (rest : List StageCell)
    (parameters : ButterflyDirectFamily.Parameters) (config : ButterflyDirectFamily.Config)
    (hrequest : cell.request = .child parameters)
    (hready : ButterflyDirectFamily.resolve parameters = .ready config) :
    resolveStageCells (cell :: rest) = resolveStageCells rest := by
  simp [resolveStageCells, hrequest, hready]

theorem resolved_cells_complete (cells : List StageCell)
    (h : ∀ cell ∈ cells, ∃ parameters config,
      cell.request = .child parameters ∧ ButterflyDirectFamily.resolve parameters = .ready config) :
    resolveStageCells cells = .ready := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
      obtain ⟨parameters, config, hr, hc⟩ := h cell (by simp)
      rw [ready_child_continues cell rest parameters config hr hc]
      apply ih
      intro other ho
      exact h other (by simp [ho])

theorem network_stage_cells_resolve (network : Network) :
    resolveStageCells (sourceStageCells network.source) = .ready := by
  apply resolved_cells_complete
  intro cell hcell
  simp only [sourceStageCells, plannedStage, List.mem_flatMap, List.mem_map,
    List.mem_range, stageGroupCount] at hcell
  obtain ⟨stage, hs, group, hg, he⟩ := hcell
  subst cell
  refine ⟨stageParameters network.source stage group, network.child stage group, ?_,
    network.childReady stage group hs hg⟩
  exact available_stage_request network.source stage group
    (ready_schedule_available network.source network.sourceReady stage hs)

theorem network_source_resolution (network : Network) :
    resolveSource (activeContext network.source) network.source = .stages .ready := by
  simp only [resolveSource, active_request_ready network.source network.sourceReady]
  rw [network_stage_cells_resolve]

theorem child_outcomes_resolved (network : Network) (outcome : ChildOutcome)
    (h : outcome ∈ childOutcomes network.source) :
    outcome.result = .ready (network.child outcome.stage outcome.group) := by
  simp only [childOutcomes, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨stage, hs, group, hg, he⟩ := h
  subst outcome
  exact network.childReady stage group hs hg

theorem network_children_ready (network : Network) : allChildrenReady network.source = true := by
  apply List.all_eq_true.mpr
  intro outcome h
  rw [child_outcomes_resolved network outcome h]
  rfl

theorem normal_multiple_stage_resolution (network : Network)
    (hmap : network.source.mapTail = false) (hsize : 2 ≤ network.source.fftSize) :
    ButterflyDirectFamily.resolve (stageParameters network.source 1 1) =
      .ready (network.child 1 1) ∧
    ButterflyDirectFamily.twiddleKind (network.child 1 1).source =
      if network.source.floating then .general else .coeffOne := by
  have hs : 1 < stageCount network.source := by unfold stageCount; omega
  refine ⟨network.childReady 1 1 hs (by decide), ?_⟩
  rw [each_child_source network 1 1 hs (by decide)]
  cases hf : network.source.floating <;>
    simp [stageParameters, stageCoefficients, ButterflyDirectFamily.twiddleKind, hmap, hf]

theorem final_child_is_generated (network : Network) (bin : Nat) :
    stageCount network.source - 1 < stageCount network.source ∧
      bitReverse (stageCount network.source) bin / 2 <
        2 ^ (stageCount network.source - 1) := by
  have hp := network.sourceReady.1
  have hcount : 0 < stageCount network.source := by unfold stageCount; omega
  cases hf : stageCount network.source with
  | zero => omega
  | succ size =>
      have bound := bitReverse_bound (size + 1) bin
      simp only [Nat.pow_succ] at bound
      constructor <;> simp only [Nat.add_sub_cancel] <;> omega

theorem ancestor_group_is_generated (stage group : Nat) (h : group < 2 ^ (stage + 1)) :
    group / 2 < 2 ^ stage := by
  simp only [Nat.pow_succ] at h
  omega

theorem run_length (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : (run network env input length).length = length :=
  ButterflyDirectFamily.finiteRun_length _ _

theorem run_prefix (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : run network env input (length + 1) =
      run network env input length ++ [execute network env input length] :=
  ButterflyDirectFamily.finiteRun_successor _ _

theorem slice_wire_shape (width index : Nat) (wire : Option ButterflyDirectFamily.PackedWord)
    (result : ButterflyDirectFamily.PackedWord) (h : sliceWire width index wire = some result) :
    result.width = width ∧ result.bits < 2 ^ width := by
  cases wire with
  | none => cases h
  | some value =>
      simp only [sliceWire, Option.map_some, Option.some.injEq] at h
      subst result
      exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem public_data_shape (network : Network) (env : Environment network)
    (input : Nat → Input) (time stream bin : Nat)
    (_hs : stream < streamCount network.source) (_hb : bin < laneCount network.source)
    (word : ButterflyDirectFamily.PackedWord)
    (h : (execute network env input time).data stream bin = some word) :
    word.width = finalWordWidth network.source ∧
      word.bits < 2 ^ finalWordWidth network.source :=
  slice_wire_shape _ _ _ word h

theorem known_a_ignores_completion (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) (word : ButterflyDirectFamily.PackedWord)
    (h : wires.a = some word) :
    (completeWires network env stage group time wires).ai = word.bits := by
  simp [completeWires, h]

theorem known_b_ignores_completion (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) (word : ButterflyDirectFamily.PackedWord)
    (h : wires.b = some word) :
    (completeWires network env stage group time wires).bi = word.bits := by
  simp [completeWires, h]

theorem undefined_a_uses_completion (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) (h : wires.a = none) :
    (completeWires network env stage group time wires).ai =
      env.dataCompletion stage group false time := by
  simp [completeWires, h]

theorem shift_is_current_external_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat) :
    (stageInputs network env input stage group time).shift =
      decide ((input time).shift / 2 ^ stage % 2 = 1) := by
  cases stage <;> rfl

theorem interstage_control_path (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat) :
    (stageWires network env input (stage + 1) group time).sync =
      (stageTrace network env input stage (group / 2) time).sync ∧
    (stageWires network env input (stage + 1) group time).enable =
      if network.source.async then
        (stageTrace network env input stage (group / 2) time).valid.getD none else some true :=
  ⟨rfl, rfl⟩

theorem one_stage_overflow_bypass (network : Network) (env : Environment network)
    (input : Nat → Input) (h : stageCount network.source = 1) (time : Nat) :
    (execute network env input time).overflow =
      (stageTrace network env input 0 0 time).overflow := by
  simp [execute, publicObservation, combinedOverflow, h]

theorem multistage_overflow_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (h : stageCount network.source ≠ 1) (time : Nat) :
    (execute network env input (time + 4)).overflow =
      combineStreamMasks network.source
        (aggregateStageOverflow network.source (stageTrace network env input) time) := by
  change combinedOverflow network.source (stageTrace network env input) (time + 4) = _
  unfold combinedOverflow
  rw [if_neg h]
  have ht : time + 4 = (time + 2) + 2 := by omega
  rw [ht, ButterflyDirectFamily.pipeline_delivery]
  unfold firstOverflowRegisters
  rw [ButterflyDirectFamily.pipeline_delivery]

theorem overflow_register_initial (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (index : Fin 2) :
    firstOverflowState p traces 0 index = some ⟨overflowWideWidth p, 0⟩ ∧
      secondOverflowState p traces 0 index = some ⟨streamCount p, 0⟩ :=
  ⟨rfl, rfl⟩

theorem overflow_register_transition (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    firstOverflowState p traces (time + 1) ⟨0, by decide⟩ =
      aggregateStageOverflow p traces time ∧
    firstOverflowState p traces (time + 1) ⟨1, by decide⟩ =
      firstOverflowState p traces time ⟨0, by decide⟩ ∧
    secondOverflowState p traces (time + 1) ⟨0, by decide⟩ =
      combineStreamMasks p (firstOverflowRegisters p traces time) ∧
    secondOverflowState p traces (time + 1) ⟨1, by decide⟩ =
      secondOverflowState p traces time ⟨0, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem overflow_register_observation (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat)
    (h : stageCount p ≠ 1) :
    secondOverflowState p traces time ⟨1, by decide⟩ = combinedOverflow p traces time := by
  unfold combinedOverflow
  rw [if_neg h]
  rfl

/-- Independent coordinate domain. A node is legal exactly on this domain. -/
def RequiredNode (p : Parameters) : Node → Prop
  | .input s n | .output s n => s < streamCount p ∧ n < laneCount p
  | .join b => b < 2
  | .slice i => i < stageCount p
  | .butterfly i g => i < stageCount p ∧ g < 2 ^ i
  | .split i g b => i < stageCount p ∧ g < 2 ^ i ∧ b < 2
  | .syncTerm g => 0 < g ∧ g < 2 ^ (stageCount p - 1)
  | .enTerm g => 0 < g ∧ g < 2 ^ (stageCount p - 1) ∧ p.async = true
  | .stageFlag i => i < stageCount p ∧ stageCount p ≠ 1
  | .flagOr | .flagExpand | .combine => stageCount p ≠ 1
  | .enable | .dvalid => p.async = true
  | _ => True

theorem graph_node_inventory (p : Parameters) (n : Node) :
    n ∈ generatedNodes p ↔ RequiredNode p n := by
  cases n <;>
    simp [generatedNodes, RequiredNode, List.mem_flatMap, List.mem_ite_nil_right,
      List.mem_ite_nil_left, stageGroupCount, overflowReductionGroups] <;> try omega
  case split i g b =>
    constructor
    · rintro ⟨x, hx, y, hy, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;> exact ⟨hx, hy, by decide⟩
    · rintro ⟨hi, hg, hb⟩
      exact ⟨i, hi, g, hg, by omega⟩
  case enTerm g =>
    constructor
    · rintro ⟨k, hk, hne, ha, rfl⟩
      exact ⟨by omega, hk, ha⟩
    · rintro ⟨hg, hk, ha⟩
      exact ⟨g, hk, by omega, ha, rfl⟩

/-- Required sources indexed by destination pin order. Ingress coordinates are
taken from the two public value-bank domains. Stage zero uses the joins directly.
Each later stage splits a single signed branch of the preceding group. -/
def requiredSources (p : Parameters) : Node → List (Node × Nat)
  | .join b => List.ofFn fun k : Fin (firstHalfLanes p) =>
      (.input (k.val % streamCount p) (k.val / streamCount p + b * 2 ^ (stageCount p - 1)), 1)
  | .slice _ => [(.shift, 1)]
  | .butterfly 0 _ =>
      [(.join 0, 1), (.join 1, 1), (.sync, 1), (.slice 0, 1)] ++
        if p.async then [(.enable, 1)] else []
  | .butterfly (i+1) g =>
      [(.split i (parentGroup g) (parentBranch g), 1),
       (.split i (parentGroup g) (parentBranch g), 2),
       (.butterfly i (parentGroup g), 4), (.slice (i+1), 1)] ++
        if p.async then [(.butterfly i (parentGroup g), 5)] else []
  | .split i g b => [(.butterfly i g, 1+b)]
  | .output s n =>
      let j := bitReverse (stageCount p) n
      [(.split (stageCount p - 1) (j/2) (j%2), 1+s)]
  | .syncOut => [(.butterfly (stageCount p - 1) 0, 4)]
  | .syncTerm g => [(.butterfly (stageCount p - 1) g, 4)]
  | .dvalid => [(.butterfly (stageCount p - 1) 0, 5)]
  | .enTerm g => [(.butterfly (stageCount p - 1) g, 5)]
  | .flag => if stageCount p = 1 then [(.butterfly 0 0, 3)] else [(.combine, 1)]
  | .stageFlag i => List.ofFn fun g : Fin (2 ^ i) => (.butterfly i g.val, 3)
  | .flagOr => List.ofFn fun i : Fin (stageCount p) => (.stageFlag i.val, 1)
  | .flagExpand => [(.flagOr, 1)]
  | .combine => List.ofFn fun k : Fin (2 ^ (stageCount p - 1)) => (.flagExpand, 1+k.val)
  | _ => []

theorem graph_inputs_exact (p : Parameters) (n : Node) :
    generatedInputs p n = requiredSources p n := by
  cases n with
  | butterfly i g => cases i <;> rfl
  | output s n => simp only [generatedInputs, requiredSources, finalWireIndex, Nat.add_comm s 1]
  | split i g b => simp only [generatedInputs, requiredSources, Nat.add_comm b 1]
  | join b | stageFlag b =>
    apply List.ext_getElem <;> simp [generatedInputs, requiredSources, stageGroupCount]
  | flagOr | combine =>
    apply List.ext_getElem <;>
      simp [generatedInputs, requiredSources, overflowReductionGroups, Nat.add_comm]
  | _ => rfl

theorem graph_wires_exact (p : Parameters) (dst : Node) (row : List (Node × Nat)) :
    generatedWires p dst = some row ↔ RequiredNode p dst ∧ row = requiredSources p dst := by
  unfold generatedWires
  rw [← graph_node_inventory, graph_inputs_exact]
  split <;> simp_all [eq_comm]

theorem last_stage_count (p : Parameters) (hf : 0 < p.fftSize) :
    stageCount p - 1 < stageCount p ∧ laneCount p = 2 ^ (stageCount p - 1) * 2 := by
  have h : 0 < stageCount p := by unfold stageCount; omega
  refine ⟨by omega, ?_⟩
  rw [← Nat.pow_succ, show (stageCount p - 1).succ = stageCount p by omega]
  rfl

theorem ingress_source_bounds (p : Parameters) (hf : 0 < p.fftSize) (hs : 0 < p.nStreams)
    (half k : Nat) (hh : half < 2) (hk : k < firstHalfLanes p) :
    k % streamCount p < streamCount p ∧
    k / streamCount p + half * 2 ^ (stageCount p - 1) < laneCount p := by
  have sp : 0 < streamCount p := by unfold streamCount; omega
  refine ⟨Nat.mod_lt _ sp, ?_⟩
  have bound : k / streamCount p < 2 ^ (stageCount p - 1) := by
    rw [Nat.div_lt_iff_lt_mul sp, Nat.mul_comm]
    exact hk
  rw [(last_stage_count p hf).2]
  have hb := Nat.mul_le_mul_right (2 ^ (stageCount p - 1)) (by omega : half ≤ 1)
  rw [Nat.one_mul] at hb
  omega

theorem egress_source_bounds (p : Parameters) (hf : 0 < p.fftSize) (n : Nat) :
    bitReverse (stageCount p) n / 2 < 2 ^ (stageCount p - 1) := by
  have hr : bitReverse (stageCount p) n < laneCount p := bitReverse_bound _ _
  rw [(last_stage_count p hf).2] at hr
  omega

/-- The storage size below is the number of physical output pins on each source. -/
def outputArity (p : Parameters) : Node → Nat
  | .butterfly _ _ => if p.async then 5 else 4
  | .split i _ _ => if i+1 = stageCount p then streamCount p else 2
  | .flagExpand => overflowReductionGroups p
  | .syncTerm _ | .enTerm _ | .syncOut | .output _ _ | .flag | .dvalid => 0
  | _ => 1

def LiveSource (p : Parameters) (src : Node × Nat) : Prop :=
  RequiredNode p src.1 ∧ 1 ≤ src.2 ∧ src.2 ≤ outputArity p src.1

theorem all_sources_live (p : Parameters) (h : ReadyForChildren p)
    (dst : Node) (hd : RequiredNode p dst) (src : Node × Nat) (hs : src ∈ requiredSources p dst) :
    LiveSource p src := by
  have hlast := (last_stage_count p h.1).1
  have hp : 0 < 2 ^ (stageCount p - 1) := Nat.two_pow_pos _
  cases dst with
  | join b =>
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨ingress_source_bounds p h.1 h.2.1 b k.val hd k.isLt, by simp, by simp [outputArity]⟩
  | output s n =>
    have bound := egress_source_bounds p h.1 n
    simp only [requiredSources, List.mem_singleton] at hs
    subst src
    simp [LiveSource, RequiredNode, outputArity] at hd ⊢
    split <;> omega
  | butterfly i g =>
    cases i with
    | zero =>
      cases hmode : p.async <;>
        simp [requiredSources, hmode] at hs <;>
        rcases hs with (rfl | rfl | rfl | rfl | rfl) <;>
        simp [LiveSource, RequiredNode, outputArity, hmode] <;> omega
    | succ i =>
      simp only [RequiredNode, Nat.pow_succ] at hd
      cases hmode : p.async <;>
        simp [requiredSources, hmode] at hs <;>
        rcases hs with (rfl | rfl | rfl | rfl | rfl) <;>
        simp [LiveSource, RequiredNode, outputArity, hmode, parentGroup, parentBranch,
          show i+1 ≠ stageCount p by omega] <;> omega
  | stageFlag i =>
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨⟨hd.1, g.isLt⟩, by simp, by simp [outputArity]; split <;> decide⟩
  | flagOr =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨⟨i.isLt, hd⟩, by simp, by simp [outputArity]⟩
  | combine =>
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    have hk := k.isLt
    exact ⟨hd, by simp, by simp [outputArity, overflowReductionGroups]; omega⟩
  | flag =>
    by_cases hn : stageCount p = 1 <;>
      simp [requiredSources, hn] at hs <;> subst src <;>
      simp [LiveSource, RequiredNode, outputArity, hn] <;> split <;> decide
  | _ =>
    simp [requiredSources] at hs
    all_goals
      subst src
      simp [LiveSource, RequiredNode, outputArity] at hd ⊢
      all_goals first | omega | split <;> grind

/-- Exact rows prohibit omitted, additional or substituted drivers. Every source pin
is live, has a positive port number within the source arity and is generated. -/
theorem generated_graph_complete (p : Parameters) (h : ReadyForChildren p) (dst : Node) :
    (dst ∈ generatedNodes p ↔ RequiredNode p dst) ∧
    (∀ row, generatedWires p dst = some row ↔
      RequiredNode p dst ∧ row = requiredSources p dst) ∧
    (∀ row, generatedWires p dst = some row → ∀ src ∈ row,
      src.1 ∈ generatedNodes p ∧ 1 ≤ src.2 ∧ src.2 ≤ outputArity p src.1) := by
  refine ⟨graph_node_inventory p dst, graph_wires_exact p dst, ?_⟩
  intro row hw src hs
  obtain ⟨hd, rfl⟩ := (graph_wires_exact p dst row).mp hw
  rw [graph_node_inventory]
  exact all_sources_live p h dst hd src hs

theorem public_drivers (p : Parameters) (s n : Nat)
    (hs : s < streamCount p) (hn : n < laneCount p) :
    let t := stageCount p - 1
    let r := bitReverse (stageCount p) n
    generatedWires p (.output s n) = some [(.split t (r / 2) (r % 2), s+1)] ∧
    generatedWires p .syncOut = some [(.butterfly t 0, 4)] ∧
    generatedWires p .flag =
      some [if stageCount p = 1 then (.butterfly 0 0, 3) else (.combine, 1)] ∧
    (p.async = true → generatedWires p .dvalid = some [(.butterfly t 0, 5)]) := by
  simp [graph_wires_exact, RequiredNode, requiredSources, hs, hn, Nat.add_comm s 1]
  split <;> rfl

theorem port_labels_bound (p : Parameters) (s n : Nat)
    (hs : s < streamCount p) (hn : n < laneCount p) :
    ∃ i ∈ inputPorts p, ∃ o ∈ outputPorts p,
      i.number = inputDataPortNumber p s n ∧ o.number = outputDataPortNumber p s n ∧
      dataNodeLabel p (.input s n) = some i.name ∧
      dataNodeLabel p (.output s n) = some o.name := by
  refine ⟨⟨inputDataPortNumber p s n, portLabel p "in" s n⟩, ?_,
          ⟨outputDataPortNumber p s n, portLabel p "out" s n⟩, ?_, rfl, rfl, rfl, rfl⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩⟩
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩⟩

theorem split_width_exact (p : Parameters) (h : ReadyForChildren p) (i g : Nat) :
    (ButterflyDirectFamily.outputBusWidth (stageParameters p i g)).toNat =
      2 * intermediateHalfWidth p i := by
  have hd := h.2.2.2.1
  have hw : 0 ≤ intermediateComponentWidth p i :=
    Int.le_of_lt (stage_width_bounds p (i+1) hd).1
  have hs := Int.le_of_lt h.2.1
  unfold ButterflyDirectFamily.outputBusWidth
  rw [every_child_width_matches _ _ _ hd]
  change (2 * (p.nStreams * (stageMultiplicity p i : Int)) * intermediateComponentWidth p i).toNat = _
  have e : (2 : Int) * (p.nStreams * (stageMultiplicity p i : Int)) * intermediateComponentWidth p i =
    2 * (intermediateComponentWidth p i * (stageMultiplicity p i : Int) * p.nStreams) := by
    ac_rfl
  rw [e, Int.toNat_mul (by decide) (Int.mul_nonneg (Int.mul_nonneg hw (Int.natCast_nonneg _)) hs)]
  rfl

theorem last_bus_width_exact (p : Parameters) (h : ReadyForChildren p) (g : Nat) :
    (ButterflyDirectFamily.outputBusWidth (stageParameters p (stageCount p - 1) g)).toNat =
      streamCount p * finalWordWidth p := by
  have hd := h.2.2.2.1
  have hw : 0 ≤ finalComponentWidth p := Int.le_of_lt (stage_width_bounds p (stageCount p) hd).1
  have hm : stageMultiplicity p (stageCount p - 1) = 1 := by
    unfold stageMultiplicity
    rw [show stageCount p - (stageCount p - 1) - 1 = 0 by omega]
  unfold ButterflyDirectFamily.outputBusWidth
  rw [final_width_matches _ _ hd]
  simp only [stageParameters, hm, Int.natCast_one, Int.mul_one]
  rw [Int.mul_comm (2 : Int) p.nStreams, Int.mul_assoc,
    Int.toNat_mul (Int.le_of_lt h.2.1) (Int.mul_nonneg (by decide) hw)]
  rfl

/-- Every accepted width vector and cumulative equal-division offset fits
the int32 guard, strictly inside the exact binary64 integer range. -/
theorem slice_offsets_exact (p : Parameters) (h : ReadyForChildren p)
    (i : Nat) (hi : i < stageCount p) :
    0 < intermediateHalfWidth p i ∧
    2 * intermediateHalfWidth p i ≤ packedWidth p ∧
    streamCount p * finalWordWidth p ≤ packedWidth p ∧
    packedWidth p ≤ 2147483647 ∧ packedWidth p < 2 ^ 53 := by
  have hd := h.2.2.2.1
  have bound := h.2.2.2.2.1.2
  have hs := h.2.1
  have hw : 0 < intermediateComponentWidth p i := (stage_width_bounds p (i+1) hd).1
  have hf : 0 < finalComponentWidth p := (stage_width_bounds p (stageCount p) hd).1
  have hm : intermediateComponentWidth p i ≤ finalComponentWidth p := by
    unfold intermediateComponentWidth finalComponentWidth stageInputWidth
    omega
  have h2 : 2 * stageMultiplicity p i ≤ laneCount p := by
    unfold stageMultiplicity laneCount
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ≤ laneCount p := by
    have hp : 0 < stageMultiplicity p i := Nat.two_pow_pos _
    omega
  have hw' : 0 < (intermediateComponentWidth p i).toNat := by omega
  have hs' : 0 < streamCount p := by unfold streamCount; omega
  have hwf := Int.toNat_le_toNat hm
  have hspl : intermediateHalfWidth p i =
      (intermediateComponentWidth p i).toNat * stageMultiplicity p i * streamCount p := by
    unfold intermediateHalfWidth streamCount
    rw [Int.toNat_mul (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (by omega),
      Int.toNat_mul (by omega) (Int.natCast_nonneg _), Int.toNat_natCast]
  rw [hspl, finalWordWidth, Int.toNat_mul (by decide) (by omega : 0 ≤ finalComponentWidth p)]
  refine ⟨Nat.mul_pos (Nat.mul_pos hw' (Nat.two_pow_pos _)) hs', ?_, ?_, bound, by omega⟩
  · apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_right (streamCount p) h2) hwf)
    exact Nat.le_of_eq (by ac_rfl)
  · apply Nat.le_trans _ (Nat.mul_le_mul_right (finalComponentWidth p).toNat
      (Nat.mul_le_mul_right (streamCount p) h3))
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Integer part of the source's precision-17 width serialization. The field
fits in ten digits, so formatting never needs to drop a significant digit.
MATLAB's implementation of mat2str remains a source-language boundary. -/
def widthText (n : Nat) : List Char := (Nat.toDigits 10 n).take 17

theorem decimal_and_offset_exact (field count index : Nat) (hc : 0 < count)
    (hi : index ≤ count) (hb : count * field ≤ 2147483647) :
    Nat.ofDigitChars 10 (widthText field) 0 = field ∧
    index * field < 2 ^ 53 ∧
    (Int.ofNat (index * field)).toNat = index * field := by
  have hh := Nat.mul_le_mul_right field hc
  rw [Nat.one_mul] at hh
  have he : (Nat.toDigits 10 field).length ≤ 17 :=
    (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 17)).mpr (by omega)
  have hm := Nat.mul_le_mul_right field hi
  rw [widthText, List.take_of_length_le he, Nat.ofDigitChars_ten_toDigits]
  exact ⟨rfl, by omega, rfl⟩

theorem source_serialization_exact (p : Parameters) (h : ReadyForChildren p)
    (stage s : Nat) (hi : stage < stageCount p) (hs : s ≤ streamCount p) :
    Nat.ofDigitChars 10 (widthText (finalWordWidth p)) 0 = finalWordWidth p ∧
    s * finalWordWidth p < 2 ^ 53 ∧
    Nat.ofDigitChars 10 (widthText (intermediateHalfWidth p stage)) 0 =
      intermediateHalfWidth p stage ∧
    2 * intermediateHalfWidth p stage < 2 ^ 53 := by
  obtain ⟨_, hm, hf, hb, _⟩ := slice_offsets_exact p h stage hi
  have hp : 0 < streamCount p := by have hs := h.2.1; unfold streamCount; omega
  have final := decimal_and_offset_exact _ _ _ hp hs (Nat.le_trans hf hb)
  have half := decimal_and_offset_exact _ 2 2 (by decide) (by decide) (Nat.le_trans hm hb)
  exact ⟨final.1, final.2.1, half.1, half.2.1⟩


/-- Actual child buses have the exact bit counts used by the parent. -/
theorem network_split_width (n : Network) (i g : Nat)
    (hi : i < stageCount n.source) (hg : g < 2 ^ i) :
    ButterflyDirectFamily.publicBusWidth (n.child i g) = 2 * intermediateHalfWidth n.source i := by
  unfold ButterflyDirectFamily.publicBusWidth
  rw [each_child_source n i g hi hg, split_width_exact n.source n.sourceReady]

theorem network_final_width (n : Network) (g : Nat) (hg : g < 2 ^ (stageCount n.source - 1)) :
    ButterflyDirectFamily.publicBusWidth (n.child (stageCount n.source - 1) g) =
      streamCount n.source * finalWordWidth n.source := by
  unfold ButterflyDirectFamily.publicBusWidth
  rw [each_child_source n _ g (last_stage_count _ n.sourceReady.1).1 hg,
    last_bus_width_exact n.source n.sourceReady]

/- The following properties specialize the independently sealed butterfly
contracts to each generated cell, recording which stage request they govern. -/
open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily

theorem cell_coeff_one_parameters (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (d : Nat) (hc : c.twiddle = .coeffOne d),
    (twiddleParameterNames (ButterflyDirectFamily.requestedPlan c.source).twiddle).Perm coeffOneMaskParameters ∧
    c.source.floating = false ∧ (negateReal c.source).floating = false ∧
    (negateReal c.source).overflow = 1 ∧ (negateReal c.source).cspLatency = (d : Int) ∧
    d = (1 + c.source.multLatency + effectiveAddLatency c.source +
      singletonConversionLatency c.source).toNat :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.coeff_one_parameters (network.child stage group)⟩

theorem cell_generated_dsp48_adders (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (h : c.source.dsp48Adders = true),
    c.plus.implementation = "DSP48 core" ∧ c.minus.implementation = "DSP48 core" ∧
    c.plus.latency = 2 ∧ c.minus.latency = 2 :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.generated_dsp48_adders (network.child stage group)⟩

theorem cell_resolved_error_and_round_even (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes),
    (c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (c.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.resolved_error_and_round_even (network.child stage group)⟩

theorem cell_resolved_rounding_flag (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (input : ButterflyDirectFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post),
    (ButterflyDirectFamily.numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.resolved_rounding_flag (network.child stage group)⟩

theorem cell_fixed_banks_counted (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (hf : c.source.floating = false),
    (controlTailCycles c : Int) = effectiveAddLatency c.source +
      2 * max 0 c.source.addPipeLatency + muxLatency c.source + c.source.convLatency ∧
    controlTailCycles c = dataTailCycles c :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.fixed_banks_counted (network.child stage group)⟩

theorem cell_delegated_converter_popups (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (v : BusConvertFamily.Configuration)
    (hv : c.converter = some v),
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
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_converter_popups (network.child stage group)⟩

theorem cell_delegated_stage_widths (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (hf : c.source.floating = true),
    let w := outputComponentWidth c.source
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
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_stage_widths (network.child stage group)⟩

theorem cell_delegated_stage_delay (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    (s.total : Int) = c.source.bramLatency +
      (c.source.multLatency + c.source.convLatency + effectiveAddLatency c.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + c.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_stage_delay (network.child stage group)⟩

theorem cell_delegated_general_widths (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true) (u : ButterflyDirectFamily.Input),
    let x := ButterflyDirectFamily.generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (ButterflyDirectFamily.outputBusWidth c.source).toNat ∧
    (preSplit g.source).widths = .row [ButterflyDirectFamily.outputBusWidth c.source,
      ButterflyDirectFamily.outputBusWidth c.source + 1 + if c.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, ButterflyDirectFamily.outputBusWidth c.source] ++ if c.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (c.source.async = true → unpackEnable side = u.enable) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_general_widths (network.child stage group)⟩

theorem cell_delegated_general_error (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g)
    (he : c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error"),
    g.overflowCode = 2 ∧
    (c.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (c.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_general_error (network.child stage group)⟩

theorem cell_delegated_even_selector (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true)
    (hq : c.source.quantization = "Round  (unbiased: Even Values)"),
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < c.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization c.source.nInputs.toNat).linear i) =
          some .roundEven :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_even_selector (network.child stage group)⟩

theorem cell_delegated_post_pipeline (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g),
    (postPipelineLatency g.source : Int) = max 0 c.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = c.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < c.source.addPipeLatency →
      TwiddleGeneralFamily.wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      TwiddleGeneralFamily.wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_post_pipeline (network.child stage group)⟩

theorem cell_delegated_redraw (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (old : BusMultFamily.Params),
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_redraw (network.child stage group)⟩

theorem cell_delegated_singleton_latency (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData),
    (totalDataLatency g data : Int) = ButterflyDirectFamily.coefficientZeroDelay c.source ∧
    (totalDataLatency g data : Int) = (negateReal c.source).cspLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_singleton_latency (network.child stage group)⟩

theorem cell_delegated_phase (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (bits : Nat) (multiple : Int) (pipe : Nat),
    let p := g.coefficient.source
    let phase := ((CoeffGenFamily.coefficientAt (CoeffGenFamily.reversedCoeffs p) 0 : Int) : Rat) /
      CoeffGenFamily.powTwo c.source.fftSize
    let a := CoeffGenFamily.analyze p
    let plan := CoeffGenFamily.storagePlan p a bits multiple
    let raw := CoeffGenFamily.cosinRaw p bits multiple plan
    a.phaseFraction = phase ∧
      (CoeffGenFamily.oscillatorParameters p a bits multiple pipe).phaseInitial = phase ∧
      plan.residualPhase = phase - (CoeffGenFamily.floorRat (phase * 4) : Rat) / 4 ∧
      raw.phaseNumerator = plan.residualPhase.num ∧
      raw.phaseDenominator = plan.residualPhase.den ∧
      CoeffGenFamily.phaseFormatSpecifier = "%.17g" :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_phase (network.child stage group)⟩

theorem cell_delegated_shared_memory (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr),
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters c.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_shared_memory (network.child stage group)⟩

theorem cell_delegated_wide_rom (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g),
    g.coefficient.source = coefficientParameters (generalParameters c.source) g.rounding ∧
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
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_wide_rom (network.child stage group)⟩

theorem cell_delegated_oscillator_feasible (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o),
    let p := coefficientParameters (generalParameters c.source) g.rounding
    let bits := Nat.log2 c.source.coeffs.length
    let a := CoeffGenFamily.analyze p
    (∃ timing, CoeffGenFamily.checkOscillatorFeasibility p bits = .feasible timing ∧
      o.pipelineDelayBits = timing.wclBits ∧
      o.childParameters = CoeffGenFamily.oscillatorParameters p a bits
        (a.multipleBits.getD 0) timing.wclBits) ∧
    FeedbackOsc.resolveConfig o.childParameters = .ready o.child ∧
    0 < o.childParameters.phaseStepsBits -
      ((o.child.timing.wclBits : Int) + FeedbackOsc.clampedReferences o.childParameters) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_oscillator_feasible (network.child stage group)⟩

theorem cell_delegated_oscillator_format (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o) (hf : c.source.floating = true)
    (data : CoeffGenFamily.ResolvedData) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    let p := g.coefficient.source
    let u := ButterflyDirectFamily.generalInputs input
    let clk := CoeffGenFamily.oscillatorClock o data
    let raw := (CoeffGenFamily.oscillatorTrace o data g.source.miscWidth
      (coefficientInput g.source u) (t + clk.outputLatency)).coeff
    let encode := fun code => Blocks.CosinFamily.fixedToFloat clk.nBits
        ((clk.nBits : Int) - 1) o.outputExpWidth o.outputFracWidth
        (FeedbackOsc.unsigned clk.nBits code).toNat
    let out := coefficientTrace g data u (t + coefficientLatency g data)
    o.extraConvertLatency = c.source.convLatency.toNat ∧
    out.misc = some (packedInput g.source (u t)).bits ∧
    ∃ w, out.coefficient = some w ∧ w.format = CoeffGenFamily.selectedFormat p ∧
      w.binaryPoint = 0 ∧ w.componentWidth = (CoeffGenFamily.effectiveWidth p).toNat ∧
      w.realOrigin = some t ∧ w.imaginaryOrigin = some t ∧
      w.realBits = encode raw.re ∧ w.imaginaryBits = encode raw.im :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_oscillator_format (network.child stage group)⟩

theorem cell_delegated_singleton_format (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    ∃ s w, g.coefficient = .constant s ∧
      (coefficientTrace g data (ButterflyDirectFamily.generalInputs input) t).coefficient = some w ∧
      w.format = Blocks.CosinFamily.selectFormat true c.source.floatSelection ∧
      w.binaryPoint = 0 ∧ w.componentWidth = (outputComponentWidth c.source).toNat ∧
      w.realBits = (data.staticWords s).1.val ∧ w.imaginaryBits = (data.staticWords s).2.val :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_singleton_format (network.child stage group)⟩

theorem cell_delegated_singleton_bits (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    ∃ s w, g.coefficient = .constant s ∧
      (coefficientTrace g data (ButterflyDirectFamily.generalInputs input) t).coefficient = some w ∧
      w.componentWidth = c.source.coeffBitWidth.toNat ∧ w.componentWidth ≤ 64 ∧
      w.realBits = (data.staticWords s).1.val ∧ w.imaginaryBits = (data.staticWords s).2.val ∧
      s.wideSplit = decide (53 < w.componentWidth) ∧
      (s.wideSplit = true →
        ("real_part1/1", "real/1") ∈ CoeffGenFamily.generatedWires g.coefficient ∧
        ("real_part2/1", "real/2") ∈ CoeffGenFamily.generatedWires g.coefficient ∧
        ("imaginary_part1/1", "imaginary/1") ∈ CoeffGenFamily.generatedWires g.coefficient ∧
        ("imaginary_part2/1", "imaginary/2") ∈ CoeffGenFamily.generatedWires g.coefficient ∧
        ∀ code ∈ [w.realBits, w.imaginaryBits],
          let parts := CoeffGenFamily.splitWord32 code
          CoeffGenFamily.joinWord32 parts.1 parts.2 = code ∧
          parts.1 < CoeffGenFamily.modulus (w.componentWidth - 32) ∧
          parts.2 < CoeffGenFamily.modulus 32) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_singleton_bits (network.child stage group)⟩

theorem cell_delegated_quarter_turn (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (q : QuarterTurnConfig)
    (hq : c.twiddle = .quarterTurn q),
    let w := outputComponentWidth c.source
    c.source.floating = true ∧ c.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate c.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.delegated_quarter_turn (network.child stage group)⟩

theorem cell_public_flag_delivery (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (hf : c.source.floating = false)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → ButterflyDirectFamily.Input) (event : Nat),
    let t := event + twiddleLatency c data
    let w := executeTwiddle c data input t
    (ButterflyDirectFamily.execute c data input (t + dataTailCycles c + 1)).overflow =
      (sampleConversion c (input event).shift w.a w.b).flags.map
        (groupedOverflow c.source.nInputs.toNat) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.public_flag_delivery (network.child stage group)⟩

theorem cell_floating_zero_driver (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (hf : c.source.floating = true)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    ⟨.zero, 1, .overflowOut, 1⟩ ∈ (compileCircuit c).wires ∧
    (ButterflyDirectFamily.execute c data input t).overflow = some ⟨c.source.nInputs.toNat, 0⟩ :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.floating_zero_driver (network.child stage group)⟩

theorem cell_rotation_edit_contract (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (d : Nat) (hc : c.twiddle = .coeffOne d)
    (s : EditorState) (old : NegateCache) (previous : NegateRequest),
    let request := applyChildEdit s previous (negateReal c.source) (redrawNegate c.source old).2
    if retained s then request = previous
    else request.floating = false ∧ request.overflow = 1 ∧ request.cspLatency = (d : Int) :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.rotation_edit_contract (network.child stage group)⟩

theorem cell_multiplier_edit_contract (network : Network) (stage group : Nat)
    (hstage : stage < stageCount network.source) (hgroup : group < 2 ^ stage) :
    let c := network.child stage group
    c.source = stageParameters network.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (s : EditorState) (previous : BusMultFamily.Params),
    let request := applyChildEdit s previous
      (TwiddleGeneralFamily.multiplierParameters g.source g.rounding g.overflowCode)
      (TwiddleGeneralFamily.redrawMultiplierParameters previous g.source g.rounding g.overflowCode)
    if retained s then request = previous
    else request = g.multiplier.parameters ∧ request.floatingPoint = false :=
  ⟨each_child_source network stage group hstage hgroup,
    ButterflyDirectFamily.multiplier_edit_contract (network.child stage group)⟩

/-- A bypassed parent does not rewrite any cell. A parent miss can still
leave an existing (even stale) butterfly unchanged on an independent child
hit. Fresh and redrawn butterflies receive the entire stage request. -/
def editedButterfly (p : Parameters) (stage group : Nat)
    (s : EditorState) (prior : ButterflyDirectFamily.Parameters) :
    ButterflyDirectFamily.Parameters :=
  applyChildEdit s prior (stageParameters p stage group) (stageParameters p stage group)

theorem butterfly_cache_paths (p : Parameters) (ready : ReadyForChildren p)
    (stage group : Nat) (s : EditorState) (prior : ButterflyDirectFamily.Parameters) :
    buildRequest { activeContext p with sameState := s.parentHit } p =
      (if s.parentHit then .preserved .unchanged else .planned (requestedPlan p)) ∧
    editedButterfly p stage group s prior =
      if s.parentHit || (s.childPresent && (s.libraryMatch || s.forceReuse) && s.childHit)
      then prior else stageParameters p stage group := by
  constructor
  · rw [request_source_order p ready.2.2.2.1]
    simp [ready.2.2.2.2.1, ready.2.2.2.2.2]
  · unfold editedButterfly
    rw [cache_paths]
    simp [retained]

theorem edited_cell_source (network : Network) (stage group : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage)
    (s : EditorState) (prior : ButterflyDirectFamily.Parameters) :
    editedButterfly network.source stage group s prior =
      if retained s then prior else (network.child stage group).source := by
  rw [each_child_source network stage group hs hg]
  exact (butterfly_cache_paths network.source network.sourceReady stage group s prior).2

/-- Evaluated projection of the versioned argument snapshot. The two raw
selector lists precede normalization. The printer and hash are host operations. -/
structure SelectorKey where
  snapshotVersion : Nat
  drawVersion : Nat
  multipliers : List Rat
  shifts : List Rat
  deriving DecidableEq

def selectorKey (p : Parameters) : SelectorKey :=
  ⟨3, 2, p.multSpec, p.shiftSchedule⟩

def cacheMatch (p : Parameters) (old : SelectorKey) (hashMatch otherFieldsMatch : Bool) : Bool :=
  hashMatch && otherFieldsMatch && decide (old = selectorKey p)

theorem cache_match_exact (p : Parameters) (old : SelectorKey) (hashMatch otherFieldsMatch : Bool) :
    cacheMatch p old hashMatch otherFieldsMatch = true ↔
      (hashMatch = true ∧ otherFieldsMatch = true) ∧
      old.snapshotVersion = 3 ∧ old.drawVersion = 2 ∧
      old.multipliers = p.multSpec ∧ old.shifts = p.shiftSchedule := by
  cases old
  simp [cacheMatch, selectorKey]

theorem selectors_force_redraw (p : Parameters) (ready : ReadyForChildren p)
    (old : SelectorKey) (hashMatch otherFieldsMatch : Bool)
    (changed : old.snapshotVersion ≠ 3 ∨ old.drawVersion ≠ 2 ∨
      old.multipliers ≠ p.multSpec ∨ old.shifts ≠ p.shiftSchedule) :
    buildRequest { activeContext p with
      sameState := cacheMatch p old hashMatch otherFieldsMatch } p = .planned (requestedPlan p) := by
  have miss : cacheMatch p old hashMatch otherFieldsMatch ≠ true := by
    intro hit
    obtain ⟨_, hs, hd, hm, hh⟩ := (cache_match_exact p old hashMatch otherFieldsMatch).mp hit
    simp [hs, hd, hm, hh] at changed
  rw [request_source_order p ready.2.2.2.1]
  simp [ready.2.2.2.2.1, ready.2.2.2.2.2, miss]

end Casper.FftDirectFamily

namespace Casper.FftDirectFamily
namespace Simulink
open Casper.Simulink

variable (n : Network) (env : Environment n)

def inputs : Ports :=
  join (bus (Grid (streamCount n.source) (laneCount n.source)) (packed (entryComponentWordWidth n.source)))
    (join (single (unsignedTy n.source.fftSize.toNat))
      (bus (PLift (n.source.async = true)) flagTy))

def outputs : Ports :=
  let w := finalWordWidth n.source
  join (bus (Grid (streamCount n.source) (laneCount n.source)) (packed w))
    (join (single (packed (streamCount n.source)))
      (bus (PLift (n.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs n)) (t : Nat) : Input :=
  { data := gridAt (m := streamCount n.source) (n := laneCount n.source)
      (w := entryComponentWordWidth n.source) ⟨fun j => (x t).data (.inl j), (x t).sync⟩
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : n.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : Output) : PortFrame (outputs n) :=
  let bits := fun z : Option ButterflyDirectFamily.PackedWord => (z.map (·.bits)).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim
    (fun j : Grid (streamCount n.source) (laneCount n.source) => bits (y.data j.1 j.2))
    (Sum.elim (fun _ => bits y.overflow) (fun _ => (y.valid.join.getD false).toNat)) i),
    y.sync.getD false⟩

def block : SimulinkBlock (inputs n) (outputs n) :=
  ⟨fun x => decode n ∘ execute n env (encode n x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs n)) :
    ∃ y, FamilyContract n env (encode n x) y ∧ (block n env).run x = decode n ∘ y :=
  ⟨_, family_contract n env (encode n x), rfl⟩

/-- Public sync follows group zero at each stage. -/
def stageDelay (s : Nat) : Nat :=
  ButterflyDirectFamily.twiddleLatency (n.child s 0) (env.coefficients s 0) +
    ButterflyDirectFamily.controlTailCycles (n.child s 0)

def latency : Nat → Nat
  | 0 => stageDelay n env 0
  | s + 1 => latency s + stageDelay n env (s + 1)

theorem sync (fill : ∀ s t, env.controlCompletion s 0 false t = false) :
    SyncContract (block n env) (latency n env (stageCount n.source - 1)) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  have path (s : Nat) : (fun t => (stageTrace n env (encode n x) s 0 t).sync.getD false) =
      shift (latency n env s) false (pulses x) := by
    induction s with
    | zero =>
      rw [stageTrace_is_child_execution]
      exact funext (ButterflyDirectFamily.Simulink.sync_at _ _ (stageInputs n env (encode n x) 0 0))
    | succ s ih =>
      rw [stageTrace_is_child_execution, latency, ← shift_add, ← ih]
      funext t
      rw [ButterflyDirectFamily.Simulink.sync_at]
      simp only [stageInputs, completeWires, stageWires, internalWires, fill, stageDelay]
  exact path _

end Simulink
end Casper.FftDirectFamily
