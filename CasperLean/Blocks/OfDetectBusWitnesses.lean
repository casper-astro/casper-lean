import CasperLean.Blocks.OfDetectBusSource

/-! Productive witnesses for arbitrary supported sizes and layouts, together
with distinguishing boundary/control examples. Concrete cases reduce the
independent weighted sum after applying refinement, never an unchecked evaluator. -/
namespace CasperLean.OfDetectBus

def uniformWitness (value : Number) : Input :=
  defaultInput (fun _ => .scalar value)

def pairWitness (first second : Number) : Input :=
  defaultInput (fun port => .scalar (if port = 0 then first else second))

def markedPortsWitness (ports : List Nat) : Input :=
  defaultInput (fun port => .scalar (if port ∈ ports then .finite 256 else .finite 0))

theorem uniform_zero_safe (pairs : Nat) (origin : Origin) :
    ¬ pairOverflows pairs (uniformWitness (.finite 0)) origin := by
  change ¬ violates defaultThresholds (.finite 0) (.finite 0)
  decide +kernel

theorem uniform_nan_safe (pairs : Nat) (origin : Origin) :
    ¬ pairOverflows pairs (uniformWitness .nan) origin := by
  change ¬ violates defaultThresholds .nan .nan
  decide +kernel

theorem uniform_infinity_overflows (pairs : Nat) (origin : Origin) :
    pairOverflows pairs (uniformWitness .posInf) origin := by
  change violates defaultThresholds .posInf .posInf
  decide +kernel

theorem zero_count_list (pairs : Nat) (items : List Origin) :
    (items.map (fun origin => if pairOverflows pairs (uniformWitness (.finite 0)) origin
      then 2 ^ origin.pair else 0)).sum = 0 := by
  induction items with
  | nil => rfl
  | cons origin rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ite_eq_right (uniform_zero_safe pairs origin), Nat.zero_add, ih]

theorem nan_count_list (pairs : Nat) (items : List Origin) :
    (items.map (fun origin => if pairOverflows pairs (uniformWitness .nan) origin
      then 2 ^ origin.pair else 0)).sum = 0 := by
  induction items with
  | nil => rfl
  | cons origin rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ite_eq_right (uniform_nan_safe pairs origin), Nat.zero_add, ih]

theorem maximum_count_list (pairs : Nat) (items : List Origin) :
    (items.map (fun origin => if pairOverflows pairs (uniformWitness .posInf) origin
      then 2 ^ origin.pair else 0)).sum = (items.map (fun origin => 2 ^ origin.pair)).sum := by
  induction items with
  | nil => rfl
  | cons origin rest ih =>
      simp [uniform_infinity_overflows]

theorem uniform_zero_count (pairs : Nat) (layout : Layout) (output : Nat) :
    publicCount pairs layout (uniformWitness (.finite 0)) output = 0 :=
  zero_count_list pairs _

theorem uniform_nan_count (pairs : Nat) (layout : Layout) (output : Nat) :
    publicCount pairs layout (uniformWitness .nan) output = 0 :=
  nan_count_list pairs _

theorem uniform_maximum_count (pairs : Nat) (layout : Layout) (output : Nat) :
    publicCount pairs layout (uniformWitness .posInf) output =
      capacity pairs layout output :=
  maximum_count_list pairs _

/-- Covers every supported shape, including empty reduction groups. -/
theorem uniform_zero_output (pairs : Nat) (layout : Layout) (output : Nat) :
    runEvent pairs layout (uniformWitness (.finite 0)) output = some 0 := by
  rw [runEvent_contract, uniform_zero_count]
  rfl

theorem uniform_nan_output (pairs : Nat) (layout : Layout) (output : Nat) :
    runEvent pairs layout (uniformWitness .nan) output = some 0 := by
  rw [runEvent_contract, uniform_nan_count]
  rfl

theorem uniform_maximum_output (pairs : Nat) (layout : Layout) (output : Nat) :
    runEvent pairs layout (uniformWitness .posInf) output =
      some (capacity pairs layout output : Rat) := by
  rw [runEvent_contract, uniform_maximum_count]

theorem elementwise_maximum_witness (pairs lanes output : Nat) :
    runEvent pairs (.elementwise lanes) (uniformWitness .posInf) output =
      some (capacity pairs (.elementwise lanes) output : Rat) := by
  exact uniform_maximum_output pairs (.elementwise lanes) output

theorem sum_units (items : List Nat) :
    (items.map (fun _ => 1)).sum = items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      omega

theorem all_elements_maximum_witness (lanes : Nat) :
    runEvent 1 (.allElements lanes) (uniformWitness .posInf) 0 = some (lanes : Rat) := by
  simpa [capacity, origins, List.map_map, Function.comp_def, sum_units] using uniform_maximum_output 1 (.allElements lanes) 0

theorem axis_maximum_witness (outer reduced inner output : Nat) :
    runEvent 1 (.axis outer reduced inner) (uniformWitness .posInf) output =
      some (reduced : Rat) := by
  simpa [capacity, origins, List.map_map, Function.comp_def, sum_units] using uniform_maximum_output 1 (.axis outer reduced inner) output

/-- Explicit inhabitants and outputs for every legal positive configuration.
The layout premise is structural, not an assumed output contract. -/
theorem supported_configuration_nonvacuous (pairs : Nat) (positive : 0 < pairs)
    (width : Int) (widthPositive : 0 < width) (layout : Layout)
    (supported : layoutSupported pairs layout) :
    ∃ zeroInput maximumInput : Input,
      configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
      layoutSupported pairs layout ∧
      (∀ output, output < outputLanes layout →
        runEvent pairs layout zeroInput output = some 0 ∧
        runEvent pairs layout maximumInput output =
          some (capacity pairs layout output : Rat)) := by
  refine ⟨uniformWitness (.finite 0), uniformWitness .posInf,
    ready_configuration pairs positive width widthPositive, supported, ?_⟩
  intro output _
  exact ⟨uniform_zero_output pairs layout output,
    uniform_maximum_output pairs layout output⟩

/-- Both extremal observations also inhabit every propagated-width family.
NaN is unordered, while positive infinity exceeds each finite exact threshold. -/
theorem withWidth_uniform_extremes (width : Int) (pairs : Nat) (items : List Origin) :
    (items.map (fun origin =>
      if pairOverflows pairs (withWidth width (uniformWitness .nan)) origin
      then 2 ^ origin.pair else 0)).sum = 0 ∧
    (items.map (fun origin =>
      if pairOverflows pairs (withWidth width (uniformWitness .posInf)) origin
      then 2 ^ origin.pair else 0)).sum =
        (items.map (fun origin => 2 ^ origin.pair)).sum := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons origin rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have nanSafe : ¬ pairOverflows pairs (withWidth width (uniformWitness .nan)) origin := by
        simp [pairOverflows, violates, withWidth, uniformWitness, defaultInput,
          sample, atLane, exactThresholds, XpsAdcOf1.OrderedLT]
      have infinityOverflow :
          pairOverflows pairs (withWidth width (uniformWitness .posInf)) origin := by
        simp [pairOverflows, violates, withWidth, uniformWitness, defaultInput,
          sample, atLane, exactThresholds, XpsAdcOf1.OrderedLT]
      simp only [nanSafe, infinityOverflow, ite_false, ite_true, Nat.zero_add, ih.1, ih.2,
        and_self]

theorem supported_source_nonvacuous (pairs : Nat) (positive : 0 < pairs)
    (width : Int) (widthPositive : 0 < width) (layout : Layout)
    (supported : layoutSupported pairs layout) :
    ∃ zeroInput maximumInput : Input,
      configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
      layoutSupported pairs layout ∧
      (∀ output, output < outputLanes layout →
        runFamily ⟨2 * (pairs : Int), width⟩ layout zeroInput output = some 0 ∧
        runFamily ⟨2 * (pairs : Int), width⟩ layout maximumInput output =
          some (capacity pairs layout output : Rat)) := by
  refine ⟨uniformWitness .nan, uniformWitness .posInf,
    ready_configuration pairs positive width widthPositive, supported, ?_⟩
  intro output _
  rw [runFamily_contract pairs positive width widthPositive,
    runFamily_contract pairs positive width widthPositive]
  have bounds := withWidth_uniform_extremes width pairs (origins pairs layout output)
  unfold publicCount capacity
  rw [bounds.1, bounds.2]
  exact ⟨rfl, rfl⟩

theorem signed_boundary_witnesses :
    configurationClass ⟨-7, -3⟩ = .invalidStreams ∧
    configurationClass ⟨0, 0⟩ = .invalidStreams ∧
    configurationClass ⟨1, 10⟩ = .invalidStreams ∧
    configurationClass ⟨2, -9⟩ = .invalidWidth ∧
    configurationClass ⟨3, 8⟩ = .invalidStreams ∧
    configurationClass ⟨8, 8⟩ = .ready 4 := by
  decide +kernel

theorem validated_construction_witnesses :
    initializePlan ⟨0, 8⟩ false true true = .streamValidationError ∧
    initializePlan ⟨1, 8⟩ false true true = .streamValidationError ∧
    initializePlan ⟨3, 8⟩ false true true = .streamValidationError ∧
    initializePlan ⟨2, 0⟩ false true true = .widthValidationError ∧
    (plannedPorts ⟨4, 8⟩ 0).secondPortTwice = 6 := by
  decide +kernel

/-- Exact endpoints, fractions within range, and both strict boundary errors. -/
theorem scalar_boundary_witnesses :
    runEvent 1 (.allElements 1) (pairWitness (.finite 0) (.finite 255)) 0 = some 0 ∧
    runEvent 1 (.allElements 1) (pairWitness (.finite (1 / 2)) (.finite (509 / 2))) 0 = some 0 ∧
    runEvent 1 (.allElements 1) (pairWitness (.finite (-1)) (.finite 0)) 0 = some 1 ∧
    runEvent 1 (.allElements 1) (pairWitness (.finite 0) (.finite 256)) 0 = some 1 ∧
    runEvent 1 (.allElements 1) (pairWitness (.finite (511 / 2)) (.finite 0)) 0 = some 1 := by
  simp only [runEvent_contract]
  decide +kernel

theorem nonfinite_witnesses :
    runEvent 1 (.allElements 1) (pairWitness .nan (.finite 0)) 0 = some 0 ∧
    runEvent 1 (.allElements 1) (pairWitness .nan .nan) 0 = some 0 ∧
    runEvent 1 (.allElements 1) (pairWitness .negInf (.finite 0)) 0 = some 1 ∧
    runEvent 1 (.allElements 1) (pairWitness .posInf (.finite 255)) 0 = some 1 ∧
    runEvent 1 (.allElements 1) (pairWitness .nan .posInf) 0 = some 1 := by
  simp only [runEvent_contract]
  decide +kernel

/-- The repair widens the thresholds and rejects invalid widths. -/
theorem width_propagation_witness :
    runFamily ⟨2, 10⟩ (.allElements 1)
      (pairWitness (.finite 256) (.finite 0)) 0 = some 0 ∧
    runFamily ⟨2, 8⟩ (.allElements 1)
      (pairWitness (.finite 256) (.finite 0)) 0 = some 1 ∧
    runFamily ⟨2, -7⟩ (.allElements 1)
      (pairWitness (.finite 256) (.finite 0)) 0 = none := by
  simp only [runFamily, configurationClass, pairCount]
  simp only [Int.reduceLT, Int.reduceLE, Int.reduceMod, Int.reduceDiv, Int.reduceToNat,
    ne_eq, not_true_eq_false, or_self, ↓reduceIte, runEvent_contract]
  decide +kernel

/-- The inputs paired together are 0 and m, rather than adjacent ports. -/
theorem pair_or_and_pairing_witnesses :
    runEvent 2 (.elementwise 1) (markedPortsWitness [0, 2]) 0 = some 1 ∧
    runEvent 2 (.elementwise 1) (markedPortsWitness [0, 1]) 0 = some 3 := by
  simp only [runEvent_contract]
  decide +kernel

/-- Distinct pair bits sum to the binary word 11. -/
theorem bitmask_11_witness :
    runEvent 2 (.elementwise 1) (markedPortsWitness [0, 1]) 0 = some 3 ∧
    runEvent 2 (.elementwise 1) (markedPortsWitness [0, 1]) 0 ≠ some 2 := by
  simp only [runEvent_contract]
  decide +kernel

theorem pair_identity_witness :
    runEvent 2 (.elementwise 1) (markedPortsWitness [0]) 0 = some 1 ∧
    runEvent 2 (.elementwise 1) (markedPortsWitness [1]) 0 = some 2 := by
  simp only [runEvent_contract]
  decide +kernel

def alternatingWitness (event : Nat) : Input :=
  if event % 2 = 0 then uniformWitness .posInf else uniformWitness (.finite 0)

/-- A parameterized alternating history has no fill or retained overflow. -/
theorem arbitrary_alternation_witness (pairs : Nat) (layout : Layout)
    (event output : Nat) :
    runEvent pairs layout (alternatingWitness event) output =
      some (if event % 2 = 0 then (capacity pairs layout output : Rat) else 0) := by
  by_cases even : event % 2 = 0
  · simp [alternatingWitness, even, uniform_maximum_output]
  · simp [alternatingWitness, even, uniform_zero_output]

theorem immediate_observation_witness :
    runStream 1 (.allElements 1) alternatingWitness 0 0 =
      some ⟨0, 0, [⟨0, 0⟩], 1⟩ ∧
    runStream 1 (.allElements 1) alternatingWitness 1 0 =
      some ⟨1, 0, [⟨0, 0⟩], 0⟩ ∧
    runStream 1 (.allElements 1) alternatingWitness 2 0 =
      some ⟨2, 0, [⟨0, 0⟩], 1⟩ := by
  simp only [runStream_contract]
  decide +kernel

def mixedShapeWitness : Input :=
  defaultInput (fun port =>
    if port = 0 then .lanes (fun lane => if lane = 0 then .finite 256 else .finite 0)
    else .scalar (.finite 0))

theorem mixed_scalar_array_witness :
    runEvent 2 (.elementwise 2) mixedShapeWitness 0 = some 1 ∧
    runEvent 2 (.elementwise 2) mixedShapeWitness 1 = some 0 ∧
    sample mixedShapeWitness 1 0 = sample mixedShapeWitness 1 1 := by
  simp only [runEvent_contract]
  decide +kernel

def reductionWitness : Input :=
  defaultInput (fun port =>
    if port = 0 then .lanes (fun lane => if lane < 2 then .finite 256 else .finite 0)
    else .scalar (.finite 0))

/-- The single-input Sum reduces rather than preserving the child's array. -/
theorem all_elements_reduction_witness :
    runEvent 1 (.allElements 4) reductionWitness 0 = some 2 ∧
    evaluateFinite reductionWitness ⟨child 1 0, 0⟩ = some 1 := by
  simp only [runEvent_contract, evaluateFinite_contract]
  decide +kernel

/-- Different resolved reduction axes have different groups and outputs. -/
theorem axis_reduction_witness :
    runEvent 1 (.axis 1 2 2) reductionWitness 0 = some 1 ∧
    runEvent 1 (.axis 1 2 2) reductionWitness 1 = some 1 ∧
    runEvent 1 (.axis 2 2 1) reductionWitness 0 = some 2 ∧
    runEvent 1 (.axis 2 2 1) reductionWitness 1 = some 0 ∧
    origins 1 (.axis 1 2 2) 0 = [⟨0, 0⟩, ⟨0, 2⟩] ∧
    origins 1 (.axis 2 2 1) 0 = [⟨0, 0⟩, ⟨0, 1⟩] := by
  simp only [runEvent_contract]
  decide +kernel

theorem empty_layout_witnesses :
    outputLanes (.elementwise 0) = 0 ∧
    runEvent 1 (.allElements 0) reductionWitness 0 = some 0 ∧
    runEvent 1 (.axis 2 0 3) reductionWitness 4 = some 0 ∧
    outputLanes (.axis 0 2 3) = 0 ∧
    outputLanes (.axis 2 3 0) = 0 := by
  simp only [runEvent_contract]
  decide +kernel

theorem empty_value_precedes_cache_witness (parameters : Parameters) (pairs : Nat)
    (ready : configurationClass parameters = .ready pairs) :
    initializePlan parameters true true true = .emptyValueError ∧
    initializePlan parameters true true false = .emptyValueError := by
  simp [initializePlan, ready]

theorem cache_precedes_mask_witness (parameters : Parameters) (pairs : Nat)
    (ready : configurationClass parameters = .ready pairs) :
    initializePlan parameters false true false = .cached ∧
    initializePlan parameters false false false = .maskTypeError := by
  simp [initializePlan, ready]

theorem invalid_plan_rejected_before_cache :
    initializePlan ⟨0, -3⟩ false true true = .streamValidationError ∧
    initializePlan ⟨3, 10⟩ false true true = .streamValidationError ∧
    initializePlan ⟨2, 0⟩ false true true = .widthValidationError := by
  decide +kernel

theorem fractional_raw_rejection :
    decodeRaw (.scalar (.finite (3 / 2))) (.scalar (.finite 8)) = none ∧
    decodeRaw (.scalar (.finite 4)) (.scalar (.finite (3 / 2))) = none := by
  decide +kernel

end CasperLean.OfDetectBus
