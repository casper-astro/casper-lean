import CasperLean.Blocks.FftDirectFamilyContract

/-!
Unbounded frame identity through the actual source butterfly tree.
Each next child consumes the two halves of one preceding child output.  Its
ancestor group is floor(g/2); hence a bin has an exact path-specific latency.
Origins follow the accepted child's actual contributor tags, not payload
equality. An origin guarantee does not imply that an optional numeric word is
present, or that the independently clocked sync/dvalid path is aligned.
-/
namespace Casper.FftDirectFamily

def childDataLatency (network : Network) (env : Environment network)
    (stage group : Nat) : Nat :=
  ButterflyDirectFamily.twiddleLatency (network.child stage group)
    (env.coefficients stage group) +
  ButterflyDirectFamily.dataTailCycles (network.child stage group)

def pathDataLatency (network : Network) (env : Environment network) : Nat → Nat → Nat
  | 0, group => childDataLatency network env 0 group
  | stage + 1, group => pathDataLatency network env stage (group / 2) +
      childDataLatency network env (stage + 1) group

def childControlLatency (network : Network) (env : Environment network)
    (stage group : Nat) : Nat :=
  ButterflyDirectFamily.twiddleLatency (network.child stage group)
    (env.coefficients stage group) +
  ButterflyDirectFamily.controlTailCycles (network.child stage group)

def pathControlLatency (network : Network) (env : Environment network) : Nat → Nat → Nat
  | 0, group => childControlLatency network env 0 group
  | stage + 1, group => pathControlLatency network env stage (group / 2) +
      childControlLatency network env (stage + 1) group

theorem path_sidebands_aligned (network : Network) (env : Environment network)
    (stage group : Nat) :
    pathControlLatency network env stage group = pathDataLatency network env stage group := by
  induction stage generalizing group with
  | zero => simp [pathControlLatency, pathDataLatency, childDataLatency, childControlLatency,
      ButterflyDirectFamily.data_control_alignment]
  | succ s ih => simp [pathControlLatency, pathDataLatency, childDataLatency, childControlLatency,
      ButterflyDirectFamily.data_control_alignment, ih]

def finalControlLatency (network : Network) (env : Environment network) : Nat :=
  pathControlLatency network env (stageCount network.source - 1) 0

def localOrigin (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group time : Nat) : Option Nat :=
  (stageContributors network env input stage group time).bind (·.bReal)

def frameOrigin (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → Nat → Nat → Option Nat
  | 0, group, time => localOrigin network env input 0 group time
  | stage + 1, group, time =>
      (localOrigin network env input (stage + 1) group time).bind fun previousTime =>
        frameOrigin network env input stage (group / 2) previousTime

def finalPathLatency (network : Network) (env : Environment network) (bin : Nat) : Nat :=
  pathDataLatency network env (stageCount network.source - 1)
    (bitReverse (stageCount network.source) bin / 2)

def finalFrameOrigin (network : Network) (env : Environment network) (input : Nat → Input)
    (bin time : Nat) : Option Nat :=
  frameOrigin network env input (stageCount network.source - 1)
    (bitReverse (stageCount network.source) bin / 2) time

theorem child_contributors_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    stageContributors network env input stage group
      (event + childDataLatency network env stage group) =
      some ⟨event + ButterflyDirectFamily.twiddleLatency (network.child stage group)
        (env.coefficients stage group), some event, some event, some event⟩ := by
  have h := ButterflyDirectFamily.no_event_loss (network.child stage group)
    (env.coefficients stage group) (stageInputs network env input stage group) event
  simpa only [stageContributors, stageTwiddle, childDataLatency, Nat.add_assoc] using h

theorem local_origin_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    localOrigin network env input stage group
      (event + childDataLatency network env stage group) = some event := by
  unfold localOrigin
  rw [child_contributors_delivery]
  rfl

theorem local_origin_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time event : Nat)
    (h : localOrigin network env input stage group time = some event) :
    event + childDataLatency network env stage group = time := by
  cases hc : stageContributors network env input stage group time with
  | none => simp [localOrigin, hc] at h
  | some contributors =>
      have hb : contributors.bReal = some event := by
        simpa only [localOrigin, hc, Option.bind_some] using h
      have identity := ButterflyDirectFamily.event_identity (network.child stage group)
        (env.coefficients stage group) (stageInputs network env input stage group)
        time contributors event hc hb
      simpa only [childDataLatency, Nat.add_assoc] using identity

theorem frame_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    frameOrigin network env input stage group
      (event + pathDataLatency network env stage group) = some event := by
  induction stage generalizing group with
  | zero => exact local_origin_delivery network env input 0 group event
  | succ stage ih =>
      unfold frameOrigin pathDataLatency
      rw [← Nat.add_assoc, local_origin_delivery]
      exact ih (group / 2)

theorem frame_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time event : Nat)
    (h : frameOrigin network env input stage group time = some event) :
    event + pathDataLatency network env stage group = time := by
  induction stage generalizing group time with
  | zero => exact local_origin_identity network env input 0 group time event h
  | succ stage ih =>
      cases hp : localOrigin network env input (stage + 1) group time with
      | none => simp [frameOrigin, hp] at h
      | some previousTime =>
          have previousOrigin : frameOrigin network env input stage (group / 2)
              previousTime = some event := by
            simpa only [frameOrigin, hp, Option.bind_some] using h
          have previousClock := ih (group / 2) previousTime previousOrigin
          have localClock := local_origin_identity network env input (stage + 1)
            group time previousTime hp
          change event + (pathDataLatency network env stage (group / 2) +
            childDataLatency network env (stage + 1) group) = time
          omega

theorem frame_startup (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat)
    (h : time < pathDataLatency network env stage group) :
    frameOrigin network env input stage group time = none := by
  cases ho : frameOrigin network env input stage group time with
  | none => rfl
  | some event =>
      have identity := frame_identity network env input stage group time event ho
      omega

theorem frame_clock_formula (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat) :
    frameOrigin network env input stage group time =
      if pathDataLatency network env stage group ≤ time then
        some (time - pathDataLatency network env stage group) else none := by
  by_cases h : pathDataLatency network env stage group ≤ time
  · rw [if_pos h]
    have ht : time = (time - pathDataLatency network env stage group) +
        pathDataLatency network env stage group := by omega
    have delivered := frame_delivery network env input stage group
      (time - pathDataLatency network env stage group)
    rw [← ht] at delivered
    exact delivered
  · rw [if_neg h]
    exact frame_startup network env input stage group time (by omega)

theorem final_frame_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (bin event : Nat) (_hb : bin < laneCount network.source) :
    finalFrameOrigin network env input bin
      (event + finalPathLatency network env bin) = some event :=
  frame_delivery network env input _ _ event

theorem final_frame_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (bin time event : Nat) (_hb : bin < laneCount network.source)
    (h : finalFrameOrigin network env input bin time = some event) :
    event + finalPathLatency network env bin = time :=
  frame_identity network env input _ _ time event h

theorem final_frame_no_duplication (network : Network) (env : Environment network)
    (input : Nat → Input) (bin firstTime secondTime event : Nat)
    (hb : bin < laneCount network.source)
    (hf : finalFrameOrigin network env input bin firstTime = some event)
    (hs : finalFrameOrigin network env input bin secondTime = some event) :
    firstTime = secondTime := by
  have first := final_frame_identity network env input bin firstTime event hb hf
  have second := final_frame_identity network env input bin secondTime event hb hs
  omega

theorem final_frame_order (network : Network) (env : Environment network)
    (input : Nat → Input) (bin firstTime secondTime firstEvent secondEvent : Nat)
    (hb : bin < laneCount network.source)
    (hf : finalFrameOrigin network env input bin firstTime = some firstEvent)
    (hs : finalFrameOrigin network env input bin secondTime = some secondEvent) :
    firstTime < secondTime ↔ firstEvent < secondEvent := by
  have first := final_frame_identity network env input bin firstTime firstEvent hb hf
  have second := final_frame_identity network env input bin secondTime secondEvent hb hs
  omega

theorem final_frame_startup (network : Network) (env : Environment network)
    (input : Nat → Input) (bin time : Nat) (_hb : bin < laneCount network.source)
    (h : time < finalPathLatency network env bin) :
    finalFrameOrigin network env input bin time = none :=
  frame_startup network env input _ _ time h

theorem final_frame_clock_formula (network : Network) (env : Environment network)
    (input : Nat → Input) (bin time : Nat) (_hb : bin < laneCount network.source) :
    finalFrameOrigin network env input bin time =
      if finalPathLatency network env bin ≤ time then
        some (time - finalPathLatency network env bin) else none :=
  frame_clock_formula network env input _ _ time

theorem child_sideband_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    (stageTrace network env input stage group
      (event + childControlLatency network env stage group)).sync =
      some (stageInputs network env input stage group event).sync ∧
    (stageTrace network env input stage group
      (event + childControlLatency network env stage group)).valid =
      if (network.child stage group).source.async then
        some (some (stageInputs network env input stage group event).enable) else none := by
  let child := network.child stage group
  let childInput := stageInputs network env input stage group
  let twiddle := ButterflyDirectFamily.executeTwiddle child
    (env.coefficients stage group) childInput
  have downstream := ButterflyDirectFamily.sideband_delivery child childInput twiddle
    (event + ButterflyDirectFamily.twiddleLatency child (env.coefficients stage group))
  have upstream := ButterflyDirectFamily.twiddle_delivery_sidebands child
    (env.coefficients stage group) childInput event
  simp only [stageTrace_is_child_execution]
  constructor
  · simpa only [childControlLatency, Nat.add_assoc, ButterflyDirectFamily.execute,
      child, childInput, twiddle] using downstream.1.trans upstream.1
  · have hv := downstream.2
    rw [upstream.2] at hv
    cases ha : child.source.async <;>
      simpa [ha, childControlLatency, Nat.add_assoc, ButterflyDirectFamily.execute,
        child, childInput, twiddle] using hv

theorem stage_sync_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    (stageTrace network env input stage group
      (event + pathControlLatency network env stage group)).sync = some (input event).sync := by
  induction stage generalizing group with
  | zero =>
      rw [show pathControlLatency network env 0 group =
        childControlLatency network env 0 group from rfl,
        (child_sideband_delivery network env input 0 group event).1]
      rfl
  | succ stage ih =>
      change (stageTrace network env input (stage + 1) group
        (event + (pathControlLatency network env stage (group / 2) +
          childControlLatency network env (stage + 1) group))).sync = _
      rw [← Nat.add_assoc,
        (child_sideband_delivery network env input (stage + 1) group _).1]
      simp only [stageInputs, stageWires, internalWires, completeWires, ih, Option.getD_some]

theorem stage_valid_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage)
    (ha : network.source.async = true) :
    (stageTrace network env input stage group
      (event + pathControlLatency network env stage group)).valid =
      some (some (input event).enable) := by
  induction stage generalizing group with
  | zero =>
      have hc : (network.child 0 group).source.async = true := by
        rw [each_child_source network 0 group hs hg]
        exact ha
      rw [show pathControlLatency network env 0 group =
        childControlLatency network env 0 group from rfl,
        (child_sideband_delivery network env input 0 group event).2]
      simp only [hc, ↓reduceIte, stageInputs, stageWires, initialWires, completeWires,
        ha, Option.getD_some]
  | succ stage ih =>
      have hc : (network.child (stage + 1) group).source.async = true := by
        rw [each_child_source network (stage + 1) group hs hg]
        exact ha
      have hp := ih (group / 2) (by omega) (ancestor_group_is_generated stage group hg)
      change (stageTrace network env input (stage + 1) group
        (event + (pathControlLatency network env stage (group / 2) +
          childControlLatency network env (stage + 1) group))).valid = _
      rw [← Nat.add_assoc,
        (child_sideband_delivery network env input (stage + 1) group _).2]
      simp only [hc, ↓reduceIte, stageInputs, stageWires, internalWires, completeWires,
        ha, hp, Option.getD_some]

theorem final_sync_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (event : Nat) :
    (execute network env input (event + finalControlLatency network env)).sync =
      some (input event).sync :=
  stage_sync_delivery network env input _ _ event

theorem final_valid_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (event : Nat) :
    (execute network env input (event + finalControlLatency network env)).valid =
      if network.source.async then some (some (input event).enable) else none := by
  cases ha : network.source.async with
  | false => simp [execute, publicObservation, ha]
  | true =>
      change (if network.source.async then
        (stageTrace network env input (stageCount network.source - 1) 0
          (event + finalControlLatency network env)).valid else none) = _
      rw [ha]
      exact stage_valid_delivery network env input _ 0 event
        (final_child_is_generated network 0).1 (Nat.pow_pos (by decide)) ha

/-- Exact per-bin production clock. No enable/fairness premise is needed for
free-running data-path event identities. Numerical fault/presence and coefficient
scheduling remain separately described by the child contracts. -/
theorem every_frame_eventually_has_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (bin event : Nat) (hb : bin < laneCount network.source) :
    ∃ time, event ≤ time ∧ finalFrameOrigin network env input bin time = some event := by
  exact ⟨event + finalPathLatency network env bin, by omega,
    final_frame_delivery network env input bin event hb⟩

/-- Clock offset already accumulated before the current child consumes its
two operand buses. This is zero at the public input boundary. -/
def ancestorPathLatency (network : Network) (env : Environment network) : Nat → Nat → Nat
  | 0, _ => 0
  | stage + 1, group => pathDataLatency network env stage (group / 2)

theorem path_data_latency_decomposition (network : Network) (env : Environment network)
    (stage group : Nat) :
    pathDataLatency network env stage group =
      ancestorPathLatency network env stage group + childDataLatency network env stage group := by
  cases stage <;> simp only [pathDataLatency, ancestorPathLatency, Nat.zero_add]

/-- Independent accepted numerical relation at the local input clock belonging
to a particular original frame. The current external shift reaches the child's
mux through its actual fanout delay; no alignment with the frame is assumed. -/
def StageSampleContract (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group event : Nat) (result : ButterflyDirectFamily.ConvertedSample) : Prop :=
  let child := network.child stage group
  let localEvent := event + ancestorPathLatency network env stage group
  ButterflyDirectFamily.SampleContract child
    (ButterflyDirectFamily.clockSpecification (ButterflyDirectFamily.selectCycles child)
      (fun time => (stageInputs network env input stage group time).shift) false
      (localEvent + ButterflyDirectFamily.twiddleLatency child
        (env.coefficients stage group) + ButterflyDirectFamily.adderCycles child))
    (stageTwiddle network env input stage group
      (localEvent + ButterflyDirectFamily.twiddleLatency child
        (env.coefficients stage group))).a
    (stageTwiddle network env input stage group
      (localEvent + ButterflyDirectFamily.twiddleLatency child
        (env.coefficients stage group))).b result

theorem stage_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) :
    ∃ result, StageSampleContract network env input stage group event result ∧
      (stageTrace network env input stage group
        (event + pathDataLatency network env stage group)).plus =
        ButterflyDirectFamily.splitPlus
          (ButterflyDirectFamily.publicBusWidth (network.child stage group)) result.data ∧
      (stageTrace network env input stage group
        (event + pathDataLatency network env stage group)).minus =
        ButterflyDirectFamily.splitMinus
          (ButterflyDirectFamily.publicBusWidth (network.child stage group)) result.data := by
  have clock : event + pathDataLatency network env stage group =
      event + ancestorPathLatency network env stage group +
        ButterflyDirectFamily.twiddleLatency (network.child stage group)
          (env.coefficients stage group) +
        ButterflyDirectFamily.dataTailCycles (network.child stage group) := by
    rw [path_data_latency_decomposition]
    simp only [childDataLatency, Nat.add_assoc]
  rw [clock]
  simpa only [StageSampleContract, stageTwiddle, stageTrace_is_child_execution] using
    ButterflyDirectFamily.data_delivery (network.child stage group)
      (env.coefficients stage group) (stageInputs network env input stage group)
      (event + ancestorPathLatency network env stage group)

/-- Every public bin has the exact accepted numerical sample relation and
source-requested final slice at its original frame's path clock. Errors remain
optional values; actual word production is established separately below. -/
theorem final_data_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stream bin event : Nat)
    (_hs : stream < streamCount network.source) (_hb : bin < laneCount network.source) :
    ∃ result,
      StageSampleContract network env input (stageCount network.source - 1)
        (bitReverse (stageCount network.source) bin / 2) event result ∧
      (execute network env input (event + finalPathLatency network env bin)).data stream bin =
        sliceWire (finalWordWidth network.source) stream
          (if bitReverse (stageCount network.source) bin % 2 = 0 then
            ButterflyDirectFamily.splitPlus (ButterflyDirectFamily.publicBusWidth
              (network.child (stageCount network.source - 1)
                (bitReverse (stageCount network.source) bin / 2))) result.data
          else ButterflyDirectFamily.splitMinus (ButterflyDirectFamily.publicBusWidth
            (network.child (stageCount network.source - 1)
              (bitReverse (stageCount network.source) bin / 2))) result.data) := by
  obtain ⟨result, numeric, plus, minus⟩ := stage_numeric_delivery network env input
    (stageCount network.source - 1) (bitReverse (stageCount network.source) bin / 2) event
  refine ⟨result, numeric, ?_⟩
  simp only [execute, publicObservation, finalData, finalPathLatency,
    selectedButterflyBus, plus, minus]

/-- Configuration-only test: each fixed adder lane uses wrap or saturation;
floating arithmetic is total on its complete encoded input domain. -/
def totalAdderPolicy (c : BusAddsubFamily.Circuit) : Bool :=
  c.lanes.all fun lane =>
    match lane.arithmetic with
    | .fixed arithmetic => decide (arithmetic.overflow ≠ .flag)
    | .floating _ _ => true

/-- Configuration-only test for the source conversion primitives. Error mode
can omit a numerical word and therefore belongs to the partial-result case. -/
def totalConverterPolicy (converter : Option BusConvertFamily.Configuration) : Bool :=
  match converter with
  | none => true
  | some c => c.lanes.all fun lane => decide (lane.overflow ≠ .error)

def TotalDownstream (c : ButterflyDirectFamily.Config) : Prop :=
  totalAdderPolicy (ButterflyDirectFamily.plusCircuit c) = true ∧
  totalAdderPolicy (ButterflyDirectFamily.minusCircuit c) = true ∧
  totalConverterPolicy c.norm0 = true ∧ totalConverterPolicy c.norm1 = true ∧
  totalConverterPolicy c.converter = true

instance totalDownstreamDecidable (c : ButterflyDirectFamily.Config) :
    Decidable (TotalDownstream c) := by
  unfold TotalDownstream
  infer_instance

theorem total_adder_no_flag (c : BusAddsubFamily.Circuit)
    (h : totalAdderPolicy c = true) : BusAddsubFamily.NoFlagArithmetic c := by
  intro lane member
  have policy := (List.all_eq_true.mp h) lane member
  cases arithmetic : lane.arithmetic <;>
    simpa only [arithmetic, decide_eq_true_eq] using policy

theorem scalar_conversion_present (quantization : BusConvertFamily.Quant)
    (overflow : BusConvertFamily.OverflowMode) (width : Nat)
    (inputPoint outputPoint value : Int) (h : overflow ≠ .error) :
    ∃ word, BusConvertFamily.conversion quantization overflow width
      inputPoint outputPoint value = some word := by
  cases overflow with
  | wrap => exact ⟨_, rfl⟩
  | saturate => exact ⟨_, rfl⟩
  | error => exact False.elim (h rfl)

theorem lane_conversion_present (signed : Bool) (quantization : BusConvertFamily.Quant)
    (overflow : BusConvertFamily.OverflowMode) (width : Nat)
    (inputPoint outputPoint value : Int) (h : overflow ≠ .error) :
    ∃ word, BusConvertFamily.laneConversion signed quantization overflow width
      inputPoint outputPoint value = some word := by
  cases signed <;> cases overflow <;> first | exact ⟨_, rfl⟩ | contradiction

theorem component_values_present (input : ButterflyDirectFamily.PackedWord)
    (offset : Nat) (lanes : List BusConvertFamily.LaneConfig)
    (h : ∀ lane ∈ lanes, lane.overflow ≠ .error) :
    ∃ fields, BusConvertFamily.gatherFields
      (ButterflyDirectFamily.componentValues input offset lanes) = some fields := by
  induction lanes generalizing offset with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      obtain ⟨word, scalar⟩ := lane_conversion_present lane.requestedTypeOut lane.quantization lane.overflow
        lane.nOut lane.bpIn lane.bpOut
        (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
          (ButterflyDirectFamily.sliceComponent input offset lane.nIn))
        (h lane (by simp))
      obtain ⟨fields, tail⟩ := ih (offset + lane.nIn)
        (fun item member => h item (List.mem_cons_of_mem lane member))
      refine ⟨(lane.nOut, word) :: fields, ?_⟩
      simp only [ButterflyDirectFamily.componentValues, scalar,
        BusConvertFamily.gatherFields, tail, Option.map_some]

theorem numeric_conversion_present (c : BusConvertFamily.Configuration)
    (h : totalConverterPolicy (some c) = true) (input : ButterflyDirectFamily.PackedWord) :
    ∃ word, (ButterflyDirectFamily.numericConvert c input).data = some word := by
  have lanes : ∀ lane ∈ c.lanes, lane.overflow ≠ .error := by
    intro lane member
    exact of_decide_eq_true ((List.all_eq_true.mp h) lane member)
  obtain ⟨fields, present⟩ := component_values_present input 0 c.lanes lanes
  refine ⟨⟨BusConvertFamily.packedWidth fields, BusConvertFamily.packWords fields⟩, ?_⟩
  simp only [ButterflyDirectFamily.numericConvert,
    ButterflyDirectFamily.assembleConverted, present, Option.map_some]

theorem normalization_present (converter : Option BusConvertFamily.Configuration)
    (h : totalConverterPolicy converter = true) (input : ButterflyDirectFamily.PackedWord) :
    ∃ word, ButterflyDirectFamily.normalization converter (some input) = some word := by
  cases converter with
  | none => exact ⟨input, rfl⟩
  | some c =>
      simpa only [ButterflyDirectFamily.normalization, Option.bind_some] using
        numeric_conversion_present c h input

theorem final_conversion_present (converter : Option BusConvertFamily.Configuration)
    (h : totalConverterPolicy converter = true) (input : ButterflyDirectFamily.PackedWord) :
    ∃ word, (ButterflyDirectFamily.finalConversion converter (some input)).data = some word := by
  cases converter with
  | none => exact ⟨input, rfl⟩
  | some c => exact numeric_conversion_present c h input

/-- All arithmetic obligations are discharged from primitive configuration
selectors. No input value, result-presence assertion or output law is assumed. -/
theorem sample_conversion_present (c : ButterflyDirectFamily.Config)
    (h : TotalDownstream c) (shift : Bool) (a b : Nat) :
    ∃ word, (ButterflyDirectFamily.sampleConversion c shift (some a) (some b)).data =
      some word := by
  obtain ⟨plus, plusPresent⟩ := BusAddsubFamily.evalBus_present
    (ButterflyDirectFamily.plusCircuit c) (total_adder_no_flag _ h.1) a b
  obtain ⟨minus, minusPresent⟩ := BusAddsubFamily.evalBus_present
    (ButterflyDirectFamily.minusCircuit c) (total_adder_no_flag _ h.2.1) a b
  let combined : ButterflyDirectFamily.PackedWord :=
    ⟨(ButterflyDirectFamily.plusCircuit c).outputWidth +
      (ButterflyDirectFamily.minusCircuit c).outputWidth,
      (plus % 2 ^ (ButterflyDirectFamily.plusCircuit c).outputWidth) *
        2 ^ (ButterflyDirectFamily.minusCircuit c).outputWidth +
      minus % 2 ^ (ButterflyDirectFamily.minusCircuit c).outputWidth⟩
  have concatenated : ButterflyDirectFamily.concatenate
      (ButterflyDirectFamily.plusCircuit c).outputWidth
      (ButterflyDirectFamily.minusCircuit c).outputWidth
      (some plus) (some minus) = some combined := rfl
  have selectedPolicy : totalConverterPolicy (if shift then c.norm1 else c.norm0) = true := by
    cases shift with
    | false => exact h.2.2.1
    | true => exact h.2.2.2.1
  obtain ⟨scaled, scaledPresent⟩ := normalization_present
    (if shift then c.norm1 else c.norm0) selectedPolicy combined
  have selectedPresent :
      (if shift then ButterflyDirectFamily.normalization c.norm1 (some combined)
        else ButterflyDirectFamily.normalization c.norm0 (some combined)) = some scaled := by
    cases shift <;> exact scaledPresent
  obtain ⟨word, converted⟩ := final_conversion_present c.converter h.2.2.2.2 scaled
  refine ⟨word, ?_⟩
  simp only [ButterflyDirectFamily.sampleConversion, plusPresent, minusPresent,
    concatenated, selectedPresent]
  exact converted

/-- The two wire/register twiddle branches have total numerical delivery. -/
def WireTwiddle : ButterflyDirectFamily.TwiddleConfig → Prop
  | .passThrough => True
  | .coeffZero _ => True
  | _ => False

theorem wire_twiddle_operands (p : ButterflyDirectFamily.Parameters)
    (twiddle : ButterflyDirectFamily.TwiddleConfig) (h : WireTwiddle twiddle)
    (data : ButterflyDirectFamily.TwiddleEnvironment twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (event : Nat) :
    (ButterflyDirectFamily.executeTwiddleFor p twiddle data input
      (event + ButterflyDirectFamily.twiddleLatencyFor twiddle data)).a =
      some (input event).ai ∧
    (ButterflyDirectFamily.executeTwiddleFor p twiddle data input
      (event + ButterflyDirectFamily.twiddleLatencyFor twiddle data)).b =
      some (input event).bi := by
  cases twiddle with
  | passThrough =>
      simp only [ButterflyDirectFamily.executeTwiddleFor,
        ButterflyDirectFamily.twiddleLatencyFor, ButterflyDirectFamily.wire_twiddle_delivery,
        ButterflyDirectFamily.wireTwiddleObservation, Option.map_some, and_self]
  | coeffZero delay =>
      simp only [ButterflyDirectFamily.executeTwiddleFor,
        ButterflyDirectFamily.twiddleLatencyFor, ButterflyDirectFamily.wire_twiddle_delivery,
        ButterflyDirectFamily.wireTwiddleObservation, Option.map_some, and_self]
  | coeffOne _ => exact False.elim h
  | quarterTurn _ => exact False.elim h
  | stageTwo _ => exact False.elim h
  | general _ => exact False.elim h

theorem wire_child_outputs_present (c : ButterflyDirectFamily.Config)
    (wire : WireTwiddle c.twiddle) (total : TotalDownstream c)
    (data : ButterflyDirectFamily.TwiddleEnvironment c.twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (event : Nat) :
    ∃ plus minus,
      (ButterflyDirectFamily.execute c data input
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)).plus = some plus ∧
      (ButterflyDirectFamily.execute c data input
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)).minus = some minus := by
  have operands := wire_twiddle_operands c.source c.twiddle wire data input event
  obtain ⟨word, numeric⟩ := sample_conversion_present c total
    (ButterflyDirectFamily.shiftSelect c input
      (event + ButterflyDirectFamily.twiddleLatency c data +
        ButterflyDirectFamily.adderCycles c)) (input event).ai (input event).bi
  have delivered := ButterflyDirectFamily.downstream_data_delivery c input
    (ButterflyDirectFamily.executeTwiddle c data input)
    (event + ButterflyDirectFamily.twiddleLatency c data)
  have operandsA : (ButterflyDirectFamily.executeTwiddle c data input
      (event + ButterflyDirectFamily.twiddleLatency c data)).a = some (input event).ai :=
    operands.1
  have operandsB : (ButterflyDirectFamily.executeTwiddle c data input
      (event + ButterflyDirectFamily.twiddleLatency c data)).b = some (input event).bi :=
    operands.2
  rw [operandsA, operandsB, numeric] at delivered
  refine ⟨⟨ButterflyDirectFamily.publicBusWidth c,
      (word.bits / 2 ^ (word.width - ButterflyDirectFamily.publicBusWidth c)) %
        2 ^ ButterflyDirectFamily.publicBusWidth c⟩,
    ⟨ButterflyDirectFamily.publicBusWidth c,
      (word.bits / 2 ^ (word.width - 2 * ButterflyDirectFamily.publicBusWidth c)) %
        2 ^ ButterflyDirectFamily.publicBusWidth c⟩, ?_, ?_⟩
  · change ButterflyDirectFamily.splitPlus (ButterflyDirectFamily.publicBusWidth c)
      ((ButterflyDirectFamily.traceAfterTwiddle c input
        (ButterflyDirectFamily.executeTwiddle c data input)).data
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)) = _
    rw [delivered]
    rfl
  · change ButterflyDirectFamily.splitMinus (ButterflyDirectFamily.publicBusWidth c)
      ((ButterflyDirectFamily.traceAfterTwiddle c input
        (ButterflyDirectFamily.executeTwiddle c data input)).data
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)) = _
    rw [delivered]
    rfl

theorem ready_coefficient_zero_is_wire (p : ButterflyDirectFamily.Parameters)
    (twiddle : ButterflyDirectFamily.TwiddleConfig)
    (ready : ButterflyDirectFamily.TwiddleReady p twiddle)
    (kind : ButterflyDirectFamily.twiddleKind p = .coeffZero) : WireTwiddle twiddle := by
  cases twiddle with
  | passThrough | coeffZero _ => trivial
  | coeffOne _ | quarterTurn _ | stageTwo _ | general _ =>
    have mismatch := kind.symm.trans ready.1
    contradiction

theorem non_tail_first_child_is_wire (network : Network) (h : network.source.mapTail = false) :
    WireTwiddle (network.child 0 0).twiddle := by
  apply ready_coefficient_zero_is_wire (network.child 0 0).source
    (network.child 0 0).twiddle (network.child 0 0).twiddleReady
  have positive : 0 < stageCount network.source := by
    have sourcePositive := network.sourceReady.1
    unfold stageCount
    omega
  rw [each_child_source network 0 0 positive (by decide)]
  simp only [ButterflyDirectFamily.twiddleKind, stageParameters, stageCoefficients,
    h, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero]

/-- Actual numerical progress for arbitrary histories and every frame of a
resolved ordinary one-stage network. All fixed wrap/saturate or floating lanes
that pass the finite configuration test are covered, with arbitrary widths,
stream counts, shifts, sidebands, latencies and completion environments. The
first-stage operands are present public input words, so no completion is used. -/
theorem one_stage_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (oneStage : stageCount network.source = 1)
    (ordinary : network.source.mapTail = false)
    (total : TotalDownstream (network.child 0 0))
    (stream bin event : Nat) (_hs : stream < streamCount network.source)
    (hb : bin < laneCount network.source) :
    ∃ word,
      (execute network env input (event + finalPathLatency network env bin)).data stream bin =
        some word ∧
      finalFrameOrigin network env input bin
        (event + finalPathLatency network env bin) = some event := by
  have lastStage : stageCount network.source - 1 = 0 := by omega
  have lastGroup : bitReverse (stageCount network.source) bin / 2 = 0 := by
    rw [oneStage]
    have bound := bitReverse_bound 1 bin
    omega
  have latency : finalPathLatency network env bin = childDataLatency network env 0 0 := by
    simp only [finalPathLatency, lastStage, lastGroup, pathDataLatency]
  obtain ⟨plus, minus, plusPresent, minusPresent⟩ := wire_child_outputs_present
    (network.child 0 0) (non_tail_first_child_is_wire network ordinary) total
    (env.coefficients 0 0) (stageInputs network env input 0 0) event
  have plusTrace : (stageTrace network env input 0 0
      (event + childDataLatency network env 0 0)).plus = some plus := by
    simpa only [stageTrace_is_child_execution, childDataLatency, Nat.add_assoc] using plusPresent
  have minusTrace : (stageTrace network env input 0 0
      (event + childDataLatency network env 0 0)).minus = some minus := by
    simpa only [stageTrace_is_child_execution, childDataLatency, Nat.add_assoc] using minusPresent
  have selected : ∃ bus, selectedButterflyBus (bitReverse (stageCount network.source) bin)
      (stageTrace network env input 0 0 (event + childDataLatency network env 0 0)) =
      some bus := by
    by_cases choosePlus : bitReverse (stageCount network.source) bin % 2 = 0
    · exact ⟨plus, by simp only [selectedButterflyBus, if_pos choosePlus, plusTrace]⟩
    · exact ⟨minus, by simp only [selectedButterflyBus, if_neg choosePlus, minusTrace]⟩
  obtain ⟨bus, selectedPresent⟩ := selected
  refine ⟨⟨finalWordWidth network.source,
    (bus.bits / 2 ^ (bus.width - stream * finalWordWidth network.source -
      finalWordWidth network.source)) % 2 ^ finalWordWidth network.source⟩, ?_,
    final_frame_delivery network env input bin event hb⟩
  simp only [execute, publicObservation, finalData, lastStage, lastGroup, latency,
    selectedPresent, sliceWire, Option.map_some]

theorem one_stage_numeric_progress (network : Network) (env : Environment network)
    (input : Nat → Input) (oneStage : stageCount network.source = 1)
    (ordinary : network.source.mapTail = false)
    (total : TotalDownstream (network.child 0 0))
    (stream bin event : Nat) (hs : stream < streamCount network.source)
    (hb : bin < laneCount network.source) :
    ∃ time word, event ≤ time ∧
      (execute network env input time).data stream bin = some word ∧
      finalFrameOrigin network env input bin time = some event := by
  obtain ⟨word, present, origin⟩ :=
    one_stage_numeric_delivery network env input oneStage ordinary total stream bin event hs hb
  exact ⟨event + finalPathLatency network env bin, word, by omega, present, origin⟩

/-- Actual coefficient output width, including the selected cosin floating
format and the oscillator's resolved width. It is independent of resolved
numeric constants, the coefficient schedule and every input history. -/
def coefficientComponentWidth : CoeffGenFamily.Config → Nat
  | .constant c => c.width
  | .lookup c => c.outputWidth
  | .oscillator c => if c.outputFormat = .fixed then c.child.parameters.nBits.toNat else c.outputWidth

def coefficientBusWidth (c : CoeffGenFamily.Config) : Nat :=
  2 * coefficientComponentWidth c

theorem coefficient_word_width (c : CoeffGenFamily.Config) (data : CoeffGenFamily.ResolvedData)
    (miscWidth : Nat) (input : Nat → CoeffGenFamily.Input) (time : Nat)
    (word : CoeffGenFamily.ComplexWord)
    (present : (CoeffGenFamily.execute c data miscWidth input time).coefficient = some word) :
    word.componentWidth = coefficientComponentWidth c := by
  cases c with
  | constant c =>
      simp only [CoeffGenFamily.execute, CoeffGenFamily.staticOutput, Option.some.injEq] at present
      cases present
      rfl
  | oscillator c =>
      by_cases hf : c.outputFormat = .fixed <;>
        simp only [CoeffGenFamily.execute, CoeffGenFamily.oscillatorPublic,
          hf, ↓reduceIte, Option.some.injEq] at present <;>
        cases present <;> simp only [coefficientComponentWidth, hf, ↓reduceIte] <;> rfl
  | lookup c =>
      cases hm : c.mode with
      | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
          simp only [CoeffGenFamily.execute, CoeffGenFamily.lookupOutput, hm,
            CoeffGenFamily.explicitLookupAt] at present
          split at present <;> cases present <;>
            simp [coefficientComponentWidth, CoeffGenFamily.LookupConfig.outputWidth, hm]
      | cosin plan raw child hr =>
          simp only [CoeffGenFamily.execute, CoeffGenFamily.lookupOutput, hm] at present
          cases re : Blocks.CosinFamily.dataOutput
              (Blocks.CosinFamily.generate child
                (Blocks.CosinFamily.constructedImages child data.tableValues))
              (CoeffGenFamily.lookupInputsFor child c miscWidth input) false time with
          | none => simp [re, CoeffGenFamily.joinLookup] at present
          | some real =>
              cases im : Blocks.CosinFamily.dataOutput
                  (Blocks.CosinFamily.generate child
                    (Blocks.CosinFamily.constructedImages child data.tableValues))
                  (CoeffGenFamily.lookupInputsFor child c miscWidth input) true time with
              | none => simp [re, im, CoeffGenFamily.joinLookup] at present
              | some imaginary =>
                  have typed := (Blocks.CosinFamily.resolved_word_contract raw child
                    data.tableValues (CoeffGenFamily.lookupInputsFor child c miscWidth input)
                    false time real hr re).1
                  simp only [re, im, CoeffGenFamily.joinLookup, Option.pure_def] at present
                  cases present
                  simp only [coefficientComponentWidth, CoeffGenFamily.LookupConfig.outputWidth, hm]
                  exact typed.2.1

theorem coefficient_packed_width (c : CoeffGenFamily.Config) (data : CoeffGenFamily.ResolvedData)
    (miscWidth : Nat) (input : Nat → CoeffGenFamily.Input) (time : Nat)
    (word : CoeffGenFamily.ComplexWord)
    (present : (CoeffGenFamily.execute c data miscWidth input time).coefficient = some word) :
    CoeffGenFamily.packedWidth word = coefficientBusWidth c := by
  unfold CoeffGenFamily.packedWidth coefficientBusWidth
  rw [coefficient_word_width c data miscWidth input time word present]

/-- TwiddleGeneral uses signed conversion, while the butterfly honors each lane's sign. -/
theorem general_components_present (word : BusMultFamily.Word) (offset : Nat)
    (lanes : List BusConvertFamily.LaneConfig)
    (h : ∀ lane ∈ lanes, lane.overflow ≠ .error) :
    ∃ fields, BusConvertFamily.gatherFields
      (TwiddleGeneralFamily.convertComponents word offset lanes) = some fields := by
  induction lanes generalizing offset with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      obtain ⟨bits, scalar⟩ := scalar_conversion_present lane.quantization lane.overflow
        lane.nOut lane.bpIn lane.bpOut
        (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
          (TwiddleGeneralFamily.converterSlice word offset lane))
        (h lane (by simp))
      obtain ⟨fields, tail⟩ := ih (offset + lane.nIn)
        (fun item member => h item (List.mem_cons_of_mem lane member))
      refine ⟨(lane.nOut, bits) :: fields, ?_⟩
      simp only [TwiddleGeneralFamily.convertComponents, scalar,
        BusConvertFamily.gatherFields, tail, Option.map_some]

theorem general_conversion_present (converter : BusConvertFamily.Configuration)
    (total : totalConverterPolicy (some converter) = true) (input : BusMultFamily.Word) :
    ∃ word, TwiddleGeneralFamily.convertedBus converter input = some word := by
  have lanes : ∀ lane ∈ converter.lanes, lane.overflow ≠ .error := by
    intro lane member
    exact of_decide_eq_true ((List.all_eq_true.mp total) lane member)
  obtain ⟨fields, present⟩ :=
    general_components_present input 0 converter.lanes lanes
  refine ⟨BusMultFamily.packWords (fields.map fun field => ⟨field.1, field.2⟩), ?_⟩
  simp only [TwiddleGeneralFamily.convertedBus, present, Option.map_some]

theorem general_finish_present (c : TwiddleGeneralFamily.Config)
    (total : totalConverterPolicy c.converter = true) (input : BusMultFamily.Word) :
    ∃ word, TwiddleGeneralFamily.finishValue c (.ok input) = .word word := by
  cases converter : c.converter with
  | none => exact ⟨input, by simp only [TwiddleGeneralFamily.finishValue, converter]⟩
  | some cv =>
      obtain ⟨word, present⟩ := general_conversion_present cv (by simpa [converter] using total) input
      exact ⟨word, by simp only [TwiddleGeneralFamily.finishValue, converter,
        present, TwiddleGeneralFamily.packageConverted]⟩


def MultiplierLaneTotal (f : BusMultFamily.LaneFormat) : Prop :=
  match f.mode with
  | .fixedScalar | .fixedComplex =>
      0 < f.widthOut ∧ f.overflow ≠ CmultFamily.Overflow.flagError
  | .floatingScalar | .floatingComplex => True

instance multiplierLaneTotalDecidable (f : BusMultFamily.LaneFormat) :
    Decidable (MultiplierLaneTotal f) := by
  unfold MultiplierLaneTotal
  cases f.mode <;> infer_instance

def TotalMultiplierPolicy (r : BusMultFamily.Resolved) (wa wb : Nat) : Prop :=
  (r.lanes.all fun lane => decide
    (lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
     lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
     MultiplierLaneTotal lane.format)) = true

instance totalMultiplierPolicyDecidable (r : BusMultFamily.Resolved) (wa wb : Nat) :
    Decidable (TotalMultiplierPolicy r wa wb) := by
  unfold TotalMultiplierPolicy
  infer_instance

theorem nonflag_signed_spec_present (q : CmultFamily.Quant) (o : CmultFamily.Overflow)
    (width : Nat) (hw : 0 < width) (ho : o ≠ .flagError)
    (inPoint outPoint value : Int) :
    ∃ result, CmultFamily.convertFixedSpec q o width inPoint outPoint value = .ok result := by
  have hw0 : width ≠ 0 := by omega
  cases o <;> simp_all [CmultFamily.convertFixedSpec]

theorem nonflag_unsigned_spec_present (q : CmultFamily.Quant) (o : CmultFamily.Overflow)
    (width : Nat) (hw : 0 < width) (ho : o ≠ .flagError)
    (inPoint outPoint value : Int) :
    ∃ result, BusMultFamily.convertUnsignedSpec q o width inPoint outPoint value = .ok result := by
  have hw0 : width ≠ 0 := by omega
  cases o <;> simp_all [BusMultFamily.convertUnsignedSpec]

theorem nonflag_scalar_spec_present (signed : Bool)
    (q : CmultFamily.Quant) (o : CmultFamily.Overflow)
    (width : Nat) (hw : 0 < width) (ho : o ≠ .flagError)
    (inPoint outPoint value : Int) :
    ∃ result, BusMultFamily.convertScalarSpec signed q o width inPoint outPoint value = .ok result := by
  cases signed with
  | false =>
      simpa only [BusMultFamily.convertScalarSpec, Bool.false_eq_true, ↓reduceIte] using
        nonflag_unsigned_spec_present q o width hw ho inPoint outPoint value
  | true =>
      simpa only [BusMultFamily.convertScalarSpec, ↓reduceIte] using
        nonflag_signed_spec_present q o width hw ho inPoint outPoint value

theorem multiplier_lane_present (f : BusMultFamily.LaneFormat)
    (h : MultiplierLaneTotal f) (a b : Nat) :
    ∃ result, BusMultFamily.arithmeticSpec f a b = .ok result := by
  cases hm : f.mode with
  | fixedScalar =>
      have hc : 0 < f.widthOut ∧ f.overflow ≠ .flagError := by
        simpa only [MultiplierLaneTotal, hm] using h
      simpa only [BusMultFamily.arithmeticSpec, hm] using
        nonflag_scalar_spec_present f.signedOut f.quantization f.overflow f.widthOut
          hc.1 hc.2 (f.pointA + f.pointB) f.pointOut
          (BusMultFamily.decodeFixed f.signedA f.widthA a *
           BusMultFamily.decodeFixed f.signedB f.widthB b)
  | fixedComplex =>
      have hc : 0 < f.widthOut ∧ f.overflow ≠ .flagError := by
        simpa only [MultiplierLaneTotal, hm] using h
      let aa := CmultFamily.unpackComplex f.widthA a
      let bb := CmultFamily.unpackComplex f.widthB b
      let ar := BusMultFamily.decodeFixed f.signedA f.widthA aa.1
      let ai := BusMultFamily.decodeFixed f.signedA f.widthA aa.2
      let br := BusMultFamily.decodeFixed f.signedB f.widthB bb.1
      let bi := BusMultFamily.decodeFixed f.signedB f.widthB bb.2
      obtain ⟨re, hre⟩ := nonflag_scalar_spec_present f.signedOut f.quantization f.overflow f.widthOut
        hc.1 hc.2 (f.pointA + f.pointB) f.pointOut (ar * br - ai * bi)
      obtain ⟨im, him⟩ := nonflag_scalar_spec_present f.signedOut f.quantization f.overflow f.widthOut
        hc.1 hc.2 (f.pointA + f.pointB) f.pointOut (ai * br + ar * bi)
      refine ⟨CmultFamily.packComplex f.widthOut re im, ?_⟩
      simp only [BusMultFamily.arithmeticSpec, hm]
      change (do
        let real ← BusMultFamily.convertScalarSpec f.signedOut f.quantization f.overflow f.widthOut
          (f.pointA + f.pointB) f.pointOut (ar * br - ai * bi)
        let imag ← BusMultFamily.convertScalarSpec f.signedOut f.quantization f.overflow f.widthOut
          (f.pointA + f.pointB) f.pointOut (ai * br + ar * bi)
        pure (CmultFamily.packComplex f.widthOut real imag)) = _
      simp only [hre, him, BusMultFamily.result_ok_bind, BusMultFamily.result_pure]
  | floatingScalar =>
      simp only [BusMultFamily.arithmeticSpec, hm]
      exact ⟨_, rfl⟩
  | floatingComplex =>
      simp only [BusMultFamily.arithmeticSpec, hm]
      exact ⟨_, rfl⟩

theorem multiplier_lane_word_present (r : BusMultFamily.Resolved) (wa wb : Nat)
    (lane : BusMultFamily.Lane)
    (ha : lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa)
    (hb : lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb)
    (ht : MultiplierLaneTotal lane.format) (a b : Nat) :
    ∃ result, BusMultFamily.laneSpec r lane (⟨wa, a⟩, ⟨wb, b⟩) = .ok result := by
  let av := (BusMultFamily.replicaBitsSpec wa a r.replicationA /
    2 ^ (r.replicationA * wa - lane.fieldA.offset - lane.fieldA.width)) %
      2 ^ lane.fieldA.width
  let bv := (BusMultFamily.replicaBitsSpec wb b r.replicationB /
    2 ^ (r.replicationB * wb - lane.fieldB.offset - lane.fieldB.width)) %
      2 ^ lane.fieldB.width
  have hfa : BusMultFamily.fieldSpec r.replicationA lane.fieldA ⟨wa, a⟩ = some av := by
    simp only [BusMultFamily.fieldSpec, if_pos ha, av]
  have hfb : BusMultFamily.fieldSpec r.replicationB lane.fieldB ⟨wb, b⟩ = some bv := by
    simp only [BusMultFamily.fieldSpec, if_pos hb, bv]
  obtain ⟨result, hresult⟩ := multiplier_lane_present lane.format ht av bv
  refine ⟨result, ?_⟩
  simp only [BusMultFamily.laneSpec, BusMultFamily.laneWordsSpec, hfa, hfb,
    BusMultFamily.optionResult, BusMultFamily.result_ok_bind, BusMultFamily.result_pure,
    hresult, BusMultFamily.liftArithmetic]

theorem collect_multiplier_values_present (lanes : List BusMultFamily.Lane)
    (values : BusMultFamily.Lane → Except BusMultFamily.EvalError Nat)
    (hall : ∀ lane ∈ lanes, ∃ result, values lane = .ok result) :
    ∃ words, BusMultFamily.collectWords
      (lanes.map fun lane => (lane, values lane)) = .ok words := by
  induction lanes with
  | nil => exact ⟨[], rfl⟩
  | cons lane rest ih =>
      obtain ⟨result, hresult⟩ := hall lane (by simp)
      obtain ⟨words, hwords⟩ := ih (fun other ho => hall other (List.mem_cons_of_mem lane ho))
      refine ⟨BusMultFamily.Word.mk lane.format.outputWidth result :: words, ?_⟩
      simp only [List.map_cons, BusMultFamily.collectWords, hresult, hwords,
        BusMultFamily.result_ok_bind, BusMultFamily.result_pure]

theorem multiplier_bus_present (r : BusMultFamily.Resolved) (wa wb : Nat)
    (h : TotalMultiplierPolicy r wa wb) (a b : Nat) :
    ∃ word, BusMultFamily.busSpec r (⟨wa, a⟩, ⟨wb, b⟩) = .ok word := by
  have hlanes : ∀ lane ∈ r.lanes,
      ∃ result, BusMultFamily.laneSpec r lane (⟨wa, a⟩, ⟨wb, b⟩) = .ok result := by
    intro lane hlane
    have hc : lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
        lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
        MultiplierLaneTotal lane.format := by
      have checked := List.all_eq_true.mp h lane hlane
      exact of_decide_eq_true checked
    exact multiplier_lane_word_present r wa wb lane hc.1 hc.2.1 hc.2.2 a b
  obtain ⟨words, hwords⟩ := collect_multiplier_values_present r.lanes
    (fun lane => BusMultFamily.laneSpec r lane (⟨wa, a⟩, ⟨wb, b⟩)) hlanes
  refine ⟨BusMultFamily.packWordsSpec words, ?_⟩
  simp only [BusMultFamily.busSpec, hwords, BusMultFamily.mapResult]

/-- Finite geometry and primitive policies only. Coefficient constants and
the scheduled coefficient values remain universally quantified data. -/
def TotalGeneralTwiddle (c : TwiddleGeneralFamily.Config) : Prop :=
  TotalMultiplierPolicy c.multiplier (coefficientBusWidth c.coefficient) c.source.dataWidth ∧
    totalConverterPolicy c.converter = true

instance totalGeneralTwiddleDecidable (c : TwiddleGeneralFamily.Config) :
    Decidable (TotalGeneralTwiddle c) := by
  unfold TotalGeneralTwiddle
  infer_instance

theorem general_numeric_delivery (c : TwiddleGeneralFamily.Config)
    (total : TotalGeneralTwiddle c) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → TwiddleGeneralFamily.Input) (event : Nat) :
    ∃ packet word,
      (TwiddleGeneralFamily.execute c data input
        (event + TwiddleGeneralFamily.totalDataLatency c data)).bwo = some packet ∧
      packet.value = .word word := by
  obtain ⟨coefficient, coefficientPresent, carrierPresent⟩ :=
    TwiddleGeneralFamily.coefficient_delivery c data input event
  have coefficientWidth := coefficient_packed_width c.coefficient data c.source.miscWidth
    (TwiddleGeneralFamily.coefficientInput c.source input)
    (event + TwiddleGeneralFamily.coefficientLatency c data) coefficient coefficientPresent
  obtain ⟨product, multiplied⟩ := multiplier_bus_present c.multiplier
    (coefficientBusWidth c.coefficient) c.source.dataWidth total.1 coefficient.packed
    ((input event).bi % 2 ^ c.source.dataWidth)
  obtain ⟨word, converted⟩ := general_finish_present c total.2 product
  have numeric : TwiddleGeneralFamily.finishValue c
      (BusMultFamily.busSpec c.multiplier
        (⟨CoeffGenFamily.packedWidth coefficient, coefficient.packed⟩,
         ⟨c.source.dataWidth, (input event).bi % 2 ^ c.source.dataWidth⟩)) = .word word := by
    rw [coefficientWidth, multiplied, converted]
  let packet : BusMultFamily.Packet TwiddleGeneralFamily.DataResult :=
    ⟨event + TwiddleGeneralFamily.coefficientLatency c data, .word word⟩
  refine ⟨packet, word, ?_, rfl⟩
  change TwiddleGeneralFamily.executeData c data input
    (event + TwiddleGeneralFamily.totalDataLatency c data) = some packet
  have delivered := TwiddleGeneralFamily.downstream_delivery c data input
    (event + TwiddleGeneralFamily.coefficientLatency c data)
  simpa [TwiddleGeneralFamily.totalDataLatency, Nat.add_assoc,
    TwiddleGeneralFamily.multiplierInputs, TwiddleGeneralFamily.routedInputs,
    coefficientPresent, carrierPresent, TwiddleGeneralFamily.packedInput_bi,
    numeric, packet] using delivered

def TotalTwiddle : ButterflyDirectFamily.TwiddleConfig → Prop
  | .general c => TotalGeneralTwiddle c
  | _ => True

instance totalTwiddleDecidable (twiddle : ButterflyDirectFamily.TwiddleConfig) :
    Decidable (TotalTwiddle twiddle) := by
  cases twiddle <;> unfold TotalTwiddle <;> infer_instance

/-- All selected twiddle branches produce actual operand words at their exact
delivery clocks under the finite configuration policy. General arithmetic
success is proved from scalar arithmetic and lane capacities, including every
coefficient-generator branch, rather than assumed of a delivered packet. -/
theorem twiddle_operands_present (p : ButterflyDirectFamily.Parameters)
    (twiddle : ButterflyDirectFamily.TwiddleConfig) (total : TotalTwiddle twiddle)
    (data : ButterflyDirectFamily.TwiddleEnvironment twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (event : Nat) :
    ∃ a b,
      (ButterflyDirectFamily.executeTwiddleFor p twiddle data input
        (event + ButterflyDirectFamily.twiddleLatencyFor twiddle data)).a = some a ∧
      (ButterflyDirectFamily.executeTwiddleFor p twiddle data input
        (event + ButterflyDirectFamily.twiddleLatencyFor twiddle data)).b = some b := by
  cases twiddle with
  | passThrough =>
      exact ⟨(input event).ai, (input event).bi,
        wire_twiddle_operands p .passThrough True.intro data input event⟩
  | coeffZero delay =>
      exact ⟨(input event).ai, (input event).bi,
        wire_twiddle_operands p (.coeffZero delay) True.intro data input event⟩
  | coeffOne delay =>
      refine ⟨(input event).ai, ButterflyDirectFamily.fixedWordSpec p (input event).bi, ?_, ?_⟩
      · exact congrArg ButterflyDirectFamily.TwiddleOutput.a
          (ButterflyDirectFamily.fixed_coeff_one_delivery p delay input event)
      · exact congrArg ButterflyDirectFamily.TwiddleOutput.b
          (ButterflyDirectFamily.fixed_coeff_one_delivery p delay input event)
  | quarterTurn c =>
      refine ⟨(input event).ai % 2 ^ c.source.dataWidth,
        (TwiddleGeneralFamily.quarterTurnWord c.source (input event).bi).bits, ?_, ?_⟩ <;>
        simp only [ButterflyDirectFamily.executeTwiddleFor, ButterflyDirectFamily.twiddleLatencyFor,
          TwiddleGeneralFamily.quarter_turn_complete_delivery] <;> rfl
  | stageTwo c =>
      refine ⟨(input event).ai % 2 ^ (2 * c.lanes * (c.widthTail + 1)),
        ButterflyDirectFamily.stageEncode c (TwiddleStage2.rotateSpecification c
          (TwiddleStage2.specificationPhase c (ButterflyDirectFamily.stageHistory c input) event)
          (ButterflyDirectFamily.stageDecode c (input event).bi)), ?_, ?_⟩ <;>
        simp only [ButterflyDirectFamily.executeTwiddleFor,
          ButterflyDirectFamily.twiddleLatencyFor, ButterflyDirectFamily.stage_twiddle_delivery]
  | general c =>
      obtain ⟨packet, word, packetPresent, wordPresent⟩ :=
        general_numeric_delivery c total data (ButterflyDirectFamily.generalInputs input) event
      refine ⟨(input event).ai % 2 ^ c.source.dataWidth, word.bits, ?_, ?_⟩
      · exact (ButterflyDirectFamily.general_twiddle_delivery c data input event).1
      · simp only [ButterflyDirectFamily.executeTwiddleFor,
          ButterflyDirectFamily.twiddleLatencyFor, ButterflyDirectFamily.generalObservation,
          packetPresent, Option.bind_some, wordPresent, ButterflyDirectFamily.generalWord]

def TotalChild (c : ButterflyDirectFamily.Config) : Prop :=
  TotalDownstream c ∧ TotalTwiddle c.twiddle

instance totalChildDecidable (c : ButterflyDirectFamily.Config) : Decidable (TotalChild c) := by
  unfold TotalChild
  infer_instance

theorem child_outputs_present (c : ButterflyDirectFamily.Config) (total : TotalChild c)
    (data : ButterflyDirectFamily.TwiddleEnvironment c.twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (event : Nat) :
    ∃ plus minus,
      (ButterflyDirectFamily.execute c data input
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)).plus = some plus ∧
      (ButterflyDirectFamily.execute c data input
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)).minus = some minus := by
  obtain ⟨a, b, operandsA, operandsB⟩ :=
    twiddle_operands_present c.source c.twiddle total.2 data input event
  obtain ⟨word, numeric⟩ := sample_conversion_present c total.1
    (ButterflyDirectFamily.shiftSelect c input
      (event + ButterflyDirectFamily.twiddleLatency c data +
        ButterflyDirectFamily.adderCycles c)) a b
  have delivered := ButterflyDirectFamily.downstream_data_delivery c input
    (ButterflyDirectFamily.executeTwiddle c data input)
    (event + ButterflyDirectFamily.twiddleLatency c data)
  change (ButterflyDirectFamily.executeTwiddle c data input
    (event + ButterflyDirectFamily.twiddleLatency c data)).a = some a at operandsA
  change (ButterflyDirectFamily.executeTwiddle c data input
    (event + ButterflyDirectFamily.twiddleLatency c data)).b = some b at operandsB
  rw [operandsA, operandsB, numeric] at delivered
  refine ⟨⟨ButterflyDirectFamily.publicBusWidth c,
      (word.bits / 2 ^ (word.width - ButterflyDirectFamily.publicBusWidth c)) %
        2 ^ ButterflyDirectFamily.publicBusWidth c⟩,
    ⟨ButterflyDirectFamily.publicBusWidth c,
      (word.bits / 2 ^ (word.width - 2 * ButterflyDirectFamily.publicBusWidth c)) %
        2 ^ ButterflyDirectFamily.publicBusWidth c⟩, ?_, ?_⟩
  · change ButterflyDirectFamily.splitPlus (ButterflyDirectFamily.publicBusWidth c)
      ((ButterflyDirectFamily.traceAfterTwiddle c input
        (ButterflyDirectFamily.executeTwiddle c data input)).data
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)) = _
    rw [delivered]
    rfl
  · change ButterflyDirectFamily.splitMinus (ButterflyDirectFamily.publicBusWidth c)
      ((ButterflyDirectFamily.traceAfterTwiddle c input
        (ButterflyDirectFamily.executeTwiddle c data input)).data
        (event + ButterflyDirectFamily.twiddleLatency c data +
          ButterflyDirectFamily.dataTailCycles c)) = _
    rw [delivered]
    rfl

/-- Computable, finite configuration test over exactly the generated children.
No bound on stage count, group count, clocks or input payloads is imposed. -/
def TotalNetwork (network : Network) : Prop :=
  ((List.range (stageCount network.source)).all fun stage =>
    (List.range (2 ^ stage)).all fun group => decide (TotalChild (network.child stage group))) = true

instance totalNetworkDecidable (network : Network) : Decidable (TotalNetwork network) := by
  unfold TotalNetwork
  infer_instance

theorem total_network_child (network : Network) (total : TotalNetwork network)
    (stage group : Nat) (hs : stage < stageCount network.source) (hg : group < 2 ^ stage) :
    TotalChild (network.child stage group) := by
  have stageTotal := (List.all_eq_true.mp total) stage (List.mem_range.mpr hs)
  exact of_decide_eq_true ((List.all_eq_true.mp stageTotal) group (List.mem_range.mpr hg))

theorem stage_outputs_present (network : Network) (total : TotalNetwork network)
    (env : Environment network) (input : Nat → Input) (stage group event : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage) :
    ∃ plus minus,
      (stageTrace network env input stage group
        (event + pathDataLatency network env stage group)).plus = some plus ∧
      (stageTrace network env input stage group
        (event + pathDataLatency network env stage group)).minus = some minus := by
  have delivery := child_outputs_present (network.child stage group)
    (total_network_child network total stage group hs hg)
    (env.coefficients stage group) (stageInputs network env input stage group)
    (event + ancestorPathLatency network env stage group)
  simpa only [stageTrace_is_child_execution, path_data_latency_decomposition,
    childDataLatency, Nat.add_assoc] using delivery

theorem slice_present (width index : Nat) (input : ButterflyDirectFamily.PackedWord) :
    ∃ word, sliceWire width index (some input) = some word := ⟨_, rfl⟩

/-- Both numerical operands are known at every actual source-frame entry clock
under TotalNetwork. Consequently the arbitrary numerical completion does not
replace an absent ancestor result when producing these delivered frames. -/
theorem stage_data_wires_known (network : Network) (total : TotalNetwork network)
    (env : Environment network) (input : Nat → Input) (stage group event : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage) :
    ∃ a b,
      (stageWires network env input stage group
        (event + ancestorPathLatency network env stage group)).a = some a ∧
      (stageWires network env input stage group
        (event + ancestorPathLatency network env stage group)).b = some b := by
  cases stage with
  | zero => exact ⟨_, _, rfl, rfl⟩
  | succ stage =>
      obtain ⟨plus, minus, plusPresent, minusPresent⟩ := stage_outputs_present network total env input
        stage (group / 2) event (by omega) (ancestor_group_is_generated stage group hg)
      have selected : ∃ bus, selectedButterflyBus group
          (stageTrace network env input stage (group / 2)
            (event + pathDataLatency network env stage (group / 2))) = some bus := by
        by_cases choosePlus : group % 2 = 0
        · exact ⟨plus, by simp only [selectedButterflyBus, if_pos choosePlus, plusPresent]⟩
        · exact ⟨minus, by simp only [selectedButterflyBus, if_neg choosePlus, minusPresent]⟩
      obtain ⟨bus, busPresent⟩ := selected
      obtain ⟨a, aPresent⟩ := slice_present (intermediateHalfWidth network.source stage) 0 bus
      obtain ⟨b, bPresent⟩ := slice_present (intermediateHalfWidth network.source stage) 1 bus
      refine ⟨a, b, ?_, ?_⟩
      · simpa only [stageWires, internalWires, ancestorPathLatency, busPresent] using aPresent
      · simpa only [stageWires, internalWires, ancestorPathLatency, busPresent] using bPresent

theorem stage_numeric_completion_unused (network : Network) (total : TotalNetwork network)
    (env : Environment network) (input : Nat → Input) (stage group event : Nat)
    (hs : stage < stageCount network.source) (hg : group < 2 ^ stage) :
    ∃ a b,
      (stageWires network env input stage group
        (event + ancestorPathLatency network env stage group)).a = some a ∧
      (stageWires network env input stage group
        (event + ancestorPathLatency network env stage group)).b = some b ∧
      (stageInputs network env input stage group
        (event + ancestorPathLatency network env stage group)).ai = a.bits ∧
      (stageInputs network env input stage group
        (event + ancestorPathLatency network env stage group)).bi = b.bits := by
  obtain ⟨a, b, aPresent, bPresent⟩ :=
    stage_data_wires_known network total env input stage group event hs hg
  exact ⟨a, b, aPresent, bPresent,
    known_a_ignores_completion network env stage group _ _ a aPresent,
    known_b_ignores_completion network env stage group _ _ b bPresent⟩

/-- Actual public-word production for every source frame and every legal bin,
including mapped tails and all coefficient-generator branches satisfying the
finite primitive policy. Input/sync/enable/shift histories and all resolved
coefficient values remain arbitrary; event identities are delivered alongside
the actual numerical word at the exact path-specific clock. -/
theorem network_numeric_delivery (network : Network) (total : TotalNetwork network)
    (env : Environment network) (input : Nat → Input) (stream bin event : Nat)
    (_hs : stream < streamCount network.source) (hb : bin < laneCount network.source) :
    ∃ word,
      (execute network env input (event + finalPathLatency network env bin)).data stream bin =
        some word ∧
      finalFrameOrigin network env input bin
        (event + finalPathLatency network env bin) = some event := by
  have generated := final_child_is_generated network bin
  obtain ⟨plus, minus, plusPresent, minusPresent⟩ := stage_outputs_present network total env input
    (stageCount network.source - 1) (bitReverse (stageCount network.source) bin / 2) event
    generated.1 generated.2
  have selected : ∃ bus, selectedButterflyBus (bitReverse (stageCount network.source) bin)
      (stageTrace network env input (stageCount network.source - 1)
        (bitReverse (stageCount network.source) bin / 2)
        (event + finalPathLatency network env bin)) = some bus := by
    by_cases choosePlus : bitReverse (stageCount network.source) bin % 2 = 0
    · exact ⟨plus, by simp only [selectedButterflyBus, if_pos choosePlus,
        finalPathLatency, plusPresent]⟩
    · exact ⟨minus, by simp only [selectedButterflyBus, if_neg choosePlus,
        finalPathLatency, minusPresent]⟩
  obtain ⟨bus, busPresent⟩ := selected
  obtain ⟨word, wordPresent⟩ := slice_present (finalWordWidth network.source) stream bus
  refine ⟨word, ?_, final_frame_delivery network env input bin event hb⟩
  simpa only [execute, publicObservation, finalData, busPresent] using wordPresent

theorem network_numeric_progress (network : Network) (total : TotalNetwork network)
    (env : Environment network) (input : Nat → Input) (stream bin event : Nat)
    (hs : stream < streamCount network.source) (hb : bin < laneCount network.source) :
    ∃ time word, event ≤ time ∧
      (execute network env input time).data stream bin = some word ∧
      finalFrameOrigin network env input bin time = some event := by
  obtain ⟨word, present, origin⟩ :=
    network_numeric_delivery network total env input stream bin event hs hb
  exact ⟨event + finalPathLatency network env bin, word, by omega, present, origin⟩

end Casper.FftDirectFamily
