import CasperLean.Blocks.OfDetectBus

/-! Independent weighted-sum specification and refinement of the child/Sum
interpreter. No child-correctness or output-side assumption is a hypothesis. -/
namespace CasperLean.OfDetectBus

/-- NaN remains unordered. A complement-of-safe-interval specification would
incorrectly count it as an overflow, so the four strict tests are explicit. -/
def violates (t : Thresholds) (first second : Number) : Prop :=
  XpsAdcOf1.OrderedLT first t.low0 ∨ XpsAdcOf1.OrderedLT t.high0 first ∨
  XpsAdcOf1.OrderedLT second t.low1 ∨ XpsAdcOf1.OrderedLT t.high1 second

instance violatesDecidable (t : Thresholds) (first second : Number) :
    Decidable (violates t first second) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Specification of the contributing sample identities. This does not inspect
the compiled jobs or execute a child. The two members of pair k are k and k+m. -/
def origins (pairs : Nat) (layout : Layout) (output : Nat) : List Origin :=
  match layout with
  | .elementwise _ => (List.range pairs).map (fun pair => ⟨pair, output⟩)
  | .allElements lanes => (List.range lanes).map (fun lane => ⟨0, lane⟩)
  | .axis _ reduced inner => (List.range reduced).map
      (fun reduction => ⟨0, (output / inner * reduced + reduction) * inner + output % inner⟩)

def pairOverflows (pairs : Nat) (input : Input) (origin : Origin) : Prop :=
  violates (input.thresholds origin.pair origin.lane)
    (sample input origin.pair origin.lane)
    (sample input (origin.pair + pairs) origin.lane)

instance pairOverflowsDecidable (pairs : Nat) (input : Input) (origin : Origin) :
    Decidable (pairOverflows pairs input origin) :=
  inferInstanceAs (Decidable (violates _ _ _))

/-- Each independent contributor carries the binary position of its pair.
Single-input reductions may sum repeated pair positions across distinct lanes. -/
def publicCount (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) : Nat :=
  ((origins pairs layout output).map (fun origin =>
    if pairOverflows pairs input origin then 2 ^ origin.pair else 0)).sum

/-- Exact upper bound for every resolved shape, including repeated pair bits. -/
def capacity (pairs : Nat) (layout : Layout) (output : Nat) : Nat :=
  ((origins pairs layout output).map (fun origin => 2 ^ origin.pair)).sum

def jobOverflows (input : Input) (job : Job) : Prop :=
  violates (input.thresholds job.detector.index job.lane)
    (sample input job.detector.first job.lane)
    (sample input job.detector.second job.lane)

instance jobOverflowsDecidable (input : Input) (job : Job) :
    Decidable (jobOverflows input job) :=
  inferInstanceAs (Decidable (violates _ _ _))

theorem generated_nodes_complete (pairs index : Nat) (bound : index < pairs) :
    NodeId.inlet index ∈ generatedNodes pairs ∧
    NodeId.inlet (index + pairs) ∈ generatedNodes pairs ∧
    NodeId.detector index ∈ generatedNodes pairs := by
  have hin : index ∈ List.range pairs := List.mem_range.mpr bound
  have h (node : NodeId) (member : node ∈
      [NodeId.inlet index, NodeId.inlet (index + pairs), NodeId.detector index]) :
      node ∈ generatedNodes pairs := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨index, hin, member⟩
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem generated_wires_complete (pairs index : Nat) (bound : index < pairs) :
    Edge.mk (.inlet index) (.detector index) 1 ∈ generatedWires pairs ∧
    Edge.mk (.inlet (index + pairs)) (.detector index) 2 ∈ generatedWires pairs ∧
    Edge.mk (.detector index) .adder (index + 1) ∈ generatedWires pairs := by
  have hin : child pairs index ∈ children pairs :=
    List.mem_map.mpr ⟨index, List.mem_range.mpr bound, rfl⟩
  have h (edge : Edge) (member : edge ∈ childEdges (child pairs index)) :
      edge ∈ generatedWires pairs := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨child pairs index, hin, member⟩
  exact ⟨h _ (by simp [childEdges, child]), h _ (by simp [childEdges, child]),
    h _ (by simp [childEdges, child])⟩

theorem generated_public_output : ∀ pairs,
    NodeId.adder ∈ generatedNodes pairs ∧
    NodeId.outlet ∈ generatedNodes pairs ∧
    Edge.mk .adder .outlet 1 ∈ generatedWires pairs := by
  intro pairs
  simp [generatedNodes, generatedWires, wiring]

theorem generated_graph_complete (pairs : Nat) : graphReady pairs = true := by
  simp only [graphReady, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨(generated_public_output pairs).1,
    (generated_public_output pairs).2.1⟩, (generated_public_output pairs).2.2⟩, ?_⟩
  intro index member
  have hn := generated_nodes_complete pairs index (List.mem_range.mp member)
  have hw := generated_wires_complete pairs index (List.mem_range.mp member)
  exact ⟨hn.1, hn.2.1, hn.2.2, hw.1, hw.2.1, hw.2.2⟩

theorem evaluateChild_contract (input : Input) (job : Job) :
    evaluateChild input job = some (.finite
      (if jobOverflows input job then ((2 ^ job.detector.index : Nat) : Rat) else 0)) := by
  rw [evaluateChild, XpsAdcOf1.runEvent_contract]
  simp only [XpsAdcOf1.publicSpec, XpsAdcOf1.Overflow, childConfiguration,
    jobOverflows, violates]
  by_cases h : jobOverflows input job <;>
    simp only [jobOverflows, violates] at h <;> simp [h]

theorem evaluateFinite_contract (input : Input) (job : Job) :
    evaluateFinite input job = some
      (if jobOverflows input job then ((2 ^ job.detector.index : Nat) : Rat) else 0) := by
  simp [evaluateFinite, evaluateChild_contract]

def jobWeight (input : Input) (job : Job) : Nat :=
  if jobOverflows input job then 2 ^ job.detector.index else 0

theorem executeSum_contract (input : Input) (work : List Job) (accumulator : Rat) :
    executeSum input work accumulator = some (accumulator +
      (((work.map (jobWeight input)).sum) : Rat)) := by
  induction work generalizing accumulator with
  | nil => simp [executeSum, Rat.add_zero]
  | cons job rest ih =>
      by_cases h : jobOverflows input job
      · simp [executeSum, evaluateFinite_contract, h, ih, jobWeight,
          Rat.natCast_add, Rat.add_assoc]
      · simp [executeSum, evaluateFinite_contract, h, ih, jobWeight, Rat.add_zero]

theorem jobs_origins (pairs : Nat) (layout : Layout) (output : Nat) :
    (jobs pairs layout output).map jobOrigin = origins pairs layout output := by
  cases layout <;>
    simp [jobs, children, child, jobOrigin, origins, axisLane, List.map_map]

theorem jobs_count (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    ((jobs pairs layout output).map (jobWeight input)).sum =
      publicCount pairs layout input output := by
  cases layout <;>
    simp [jobs, children, child, publicCount, origins, jobWeight, jobOverflows,
      pairOverflows, axisLane, List.map_map, Function.comp_def] <;> rfl

/-- Principal executable refinement for all input values, resolved comparator
constants, sizes and modes. Meaningful public queries additionally satisfy
layoutSupported and output < outputLanes; no correctness assumption is needed. -/
theorem runEvent_contract (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    runEvent pairs layout input output = some ((publicCount pairs layout input output : Nat) : Rat) := by
  rw [runEvent, generated_graph_complete, ite_eq_left rfl, executeSum_contract, jobs_count, Rat.zero_add]

theorem total_productive (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    ∃ value, runEvent pairs layout input output = some value :=
  ⟨_, runEvent_contract pairs layout input output⟩

theorem contributions_length (pairs : Nat) (layout : Layout) (output : Nat) :
    (origins pairs layout output).length =
      match layout with
      | .elementwise _ => pairs
      | .allElements lanes => lanes
      | .axis _ reduced _ => reduced := by
  cases layout <;> simp [origins]

theorem weighted_sum_bound (pairs : Nat) (input : Input) (items : List Origin) :
    (items.map (fun origin => if pairOverflows pairs input origin then 2 ^ origin.pair else 0)).sum ≤
      (items.map (fun origin => 2 ^ origin.pair)).sum := by
  induction items with
  | nil => simp
  | cons origin rest ih =>
      by_cases h : pairOverflows pairs input origin
      · simpa only [List.map_cons, List.sum_cons, h, ite_true] using
          Nat.add_le_add_left ih (2 ^ origin.pair)
      · simp only [List.map_cons, List.sum_cons, h, ite_false, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem count_bound (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    publicCount pairs layout input output ≤ capacity pairs layout output := by
  exact weighted_sum_bound pairs input _

theorem numerical_range (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    ∃ count : Nat, count ≤ capacity pairs layout output ∧
      runEvent pairs layout input output = some (count : Rat) :=
  ⟨publicCount pairs layout input output, count_bound pairs layout input output,
    runEvent_contract pairs layout input output⟩

/-- Binary encoding of one Boolean contribution per pair. -/
def flagSum (pairs : Nat) (flags : Nat → Bool) : Nat :=
  ((List.range pairs).map (fun index => if flags index then 2 ^ index else 0)).sum

theorem flagSum_succ (pairs : Nat) (flags : Nat → Bool) :
    flagSum (pairs + 1) flags = flagSum pairs flags +
      (if flags pairs then 2 ^ pairs else 0) := by
  simp [flagSum, List.range_succ, List.map_append, List.sum_append]

theorem flagSum_lt (pairs : Nat) (flags : Nat → Bool) :
    flagSum pairs flags < 2 ^ pairs := by
  induction pairs with
  | zero => simp [flagSum]
  | succ pairs ih =>
      rw [flagSum_succ, Nat.pow_succ]
      cases flags pairs <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;>
        omega

theorem flagSum_injective (pairs : Nat) (left right : Nat → Bool)
    (same : flagSum pairs left = flagSum pairs right) :
    ∀ index, index < pairs → left index = right index := by
  induction pairs generalizing left right with
  | zero => intro index bound; omega
  | succ pairs ih =>
      have leftBound := flagSum_lt pairs left
      have rightBound := flagSum_lt pairs right
      have high : left pairs = right pairs := by
        rw [flagSum_succ, flagSum_succ] at same
        cases hl : left pairs <;> cases hr : right pairs <;> simp_all <;> omega
      have low : flagSum pairs left = flagSum pairs right := by
        rw [flagSum_succ, flagSum_succ, high] at same
        exact Nat.add_right_cancel same
      intro index bound
      by_cases atHigh : index = pairs
      · simpa [atHigh] using high
      · exact ih left right low index (by omega)

theorem elementwise_bitmask (pairs lanes output : Nat) (input : Input) :
    publicCount pairs (.elementwise lanes) input output =
      flagSum pairs (fun pair => decide (pairOverflows pairs input ⟨pair, output⟩)) := by
  simp [publicCount, origins, flagSum, List.map_map, Function.comp_def]

/-- For per-lane elementwise outputs, equal encoded words imply identical pair
flags. This intentionally does not claim lane identity after a Sum reduction. -/
theorem elementwise_pair_identity (pairs lanes output : Nat) (left right : Input)
    (same : publicCount pairs (.elementwise lanes) left output =
      publicCount pairs (.elementwise lanes) right output)
    (pair : Nat) (bound : pair < pairs) :
    pairOverflows pairs left ⟨pair, output⟩ ↔ pairOverflows pairs right ⟨pair, output⟩ := by
  rw [elementwise_bitmask, elementwise_bitmask] at same
  have h := flagSum_injective pairs _ _ same pair bound
  by_cases hl : pairOverflows pairs left ⟨pair, output⟩ <;>
    by_cases hr : pairOverflows pairs right ⟨pair, output⟩ <;> simp_all

theorem elementwise_word_bound (pairs lanes output : Nat) (input : Input) :
    publicCount pairs (.elementwise lanes) input output < 2 ^ pairs := by
  rw [elementwise_bitmask]
  exact flagSum_lt pairs _


theorem finite_threshold_formula (a b : Rat) :
    violates defaultThresholds (.finite a) (.finite b) ↔
      a < 0 ∨ 255 < a ∨ b < 0 ∨ 255 < b := by
  rfl

theorem finite_safe_interval (a b : Rat) :
    ¬ violates defaultThresholds (.finite a) (.finite b) ↔
      0 ≤ a ∧ a ≤ 255 ∧ 0 ≤ b ∧ b ≤ 255 := by
  simp [violates, defaultThresholds, XpsAdcOf1.OrderedLT, not_or, Rat.not_lt]

/-- Every observation names the exact input event and all contributing
pair/lane identities, even if all numerical payloads are equal. -/
theorem runStream_contract (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (event output : Nat) :
    runStream pairs layout input event output = some
      ⟨event, output, origins pairs layout output,
        (publicCount pairs layout (input event) output : Rat)⟩ := by
  simp [runStream, runEvent_contract, jobs_origins]

theorem stream_origin (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (event output : Nat) (observation : Observation)
    (h : runStream pairs layout input event output = some observation) :
    observation.event = event ∧ observation.outputLane = output ∧
      observation.contributors = origins pairs layout output := by
  rw [runStream_contract] at h
  cases Option.some.inj h
  exact ⟨rfl, rfl, rfl⟩

theorem no_event_or_output_duplication (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (eventA outputA eventB outputB : Nat) (observation : Observation)
    (ha : runStream pairs layout input eventA outputA = some observation)
    (hb : runStream pairs layout input eventB outputB = some observation) :
    eventA = eventB ∧ outputA = outputB := by
  obtain ⟨hae, hao, _⟩ := stream_origin pairs layout input eventA outputA observation ha
  obtain ⟨hbe, hbo, _⟩ := stream_origin pairs layout input eventB outputB observation hb
  exact ⟨hae.symm.trans hbe, hao.symm.trans hbo⟩

theorem event_order (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (eventA outputA eventB outputB : Nat) (a b : Observation)
    (ha : runStream pairs layout input eventA outputA = some a)
    (hb : runStream pairs layout input eventB outputB = some b) :
    a.event < b.event ↔ eventA < eventB := by
  rw [(stream_origin pairs layout input eventA outputA a ha).1,
    (stream_origin pairs layout input eventB outputB b hb).1]

theorem stream_productive (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (event output : Nat) : ∃ observation,
    runStream pairs layout input event output = some observation ∧
      observation.event = event ∧ observation.outputLane = output := by
  exact ⟨_, runStream_contract pairs layout input event output, rfl, rfl⟩

theorem runPrefix_contract (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (count output : Nat) :
    runPrefix pairs layout input count output = (List.range count).map (fun event =>
      some (Observation.mk event output (origins pairs layout output)
        (publicCount pairs layout (input event) output : Rat))) := by
  simp [runPrefix, runStream_contract]

theorem prefix_length (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (count output : Nat) : (runPrefix pairs layout input count output).length = count := by
  simp [runPrefix]

theorem prefix_consistency (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (n m output : Nat) (h : n ≤ m) :
    (runPrefix pairs layout input m output).take n = runPrefix pairs layout input n output := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem current_event_locality (pairs : Nat) (layout : Layout) (left right : Nat → Input)
    (event output : Nat) (h : left event = right event) :
    runStream pairs layout left event output = runStream pairs layout right event output := by
  simp [runStream, h]

theorem stateless_step (state : State) (pairs : Nat) (layout : Layout) (input : Input)
    (output : Nat) : step state pairs layout input output =
      (initialState, some (publicCount pairs layout input output : Rat)) := by
  cases state
  simp [step, initialState, runEvent_contract]

theorem scalar_expansion (value : Number) (lane : Nat) :
    atLane (.scalar value) lane = value := rfl

theorem empty_elementwise_shape (pairs : Nat) :
    outputLanes (.elementwise 0) = 0 ∧
      ¬ ∃ output, output < outputLanes (.elementwise 0) := by
  simp [outputLanes]

theorem empty_all_reduction (input : Input) :
    runEvent 1 (.allElements 0) input 0 = some 0 := by
  simp [runEvent, generated_graph_complete, jobs, executeSum]

theorem empty_axis_reduction (outer inner output : Nat) (input : Input) :
    runEvent 1 (.axis outer 0 inner) input output = some 0 := by
  simp [runEvent, generated_graph_complete, jobs, executeSum]

theorem empty_axis_shape (reduced n : Nat) :
    outputLanes (.axis 0 reduced n) = 0 ∧ outputLanes (.axis n reduced 0) = 0 := by
  simp [outputLanes]

theorem child_wiring (pairs index : Nat) :
    (child pairs index).first = index ∧ (child pairs index).second = index + pairs ∧
      (child pairs index).n_adc_bits = 8 ∧ (child pairs index).bit_num = index := by
  simp [child]

theorem input_ports_bounded (pairs index : Nat) (h : index < pairs) :
    (child pairs index).first < 2 * pairs ∧
      (child pairs index).second < 2 * pairs ∧
      (child pairs index).first ≠ (child pairs index).second := by
  simp only [child]
  omega

def pairPort (pairs index : Nat) (second : Bool) : Nat :=
  if second then index + pairs else index

theorem input_partition (pairs port : Nat) (h : port < 2 * pairs) :
    ∃ index second, index < pairs ∧ pairPort pairs index second = port := by
  by_cases hfirst : port < pairs
  · exact ⟨port, false, hfirst, rfl⟩
  · refine ⟨port - pairs, true, ?_, ?_⟩
    · omega
    · simp [pairPort]
      omega

theorem no_input_port_duplication (pairs a b : Nat) (sa sb : Bool)
    (ha : a < pairs) (hb : b < pairs) :
    pairPort pairs a sa = pairPort pairs b sb ↔ a = b ∧ sa = sb := by
  cases sa <;> cases sb <;> simp [pairPort] <;> omega

/-- The independent origin list is exactly the public per-mode lane relation.
No payload comparison is used to identify contributions. -/
theorem elementwise_origins_mem (pairs lanes output : Nat) (origin : Origin) :
    origin ∈ origins pairs (.elementwise lanes) output ↔
      origin.pair < pairs ∧ origin.lane = output := by
  constructor
  · intro h
    obtain ⟨index, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hi, rfl⟩
  · intro h
    apply List.mem_map.mpr
    refine ⟨origin.pair, List.mem_range.mpr h.1, ?_⟩
    cases origin with
    | mk pair lane => simp_all

theorem allElements_origins_mem (pairs lanes output : Nat) (origin : Origin) :
    origin ∈ origins pairs (.allElements lanes) output ↔
      origin.pair = 0 ∧ origin.lane < lanes := by
  constructor
  · intro h
    obtain ⟨lane, hl, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, List.mem_range.mp hl⟩
  · intro h
    apply List.mem_map.mpr
    refine ⟨origin.lane, List.mem_range.mpr h.2, ?_⟩
    cases origin with
    | mk pair lane => simp_all

theorem axis_origins_mem (pairs outer reduced inner output : Nat) (origin : Origin) :
    origin ∈ origins pairs (.axis outer reduced inner) output ↔
      origin.pair = 0 ∧ ∃ reduction, reduction < reduced ∧
        origin.lane = axisLane reduced inner output reduction := by
  constructor
  · intro h
    obtain ⟨reduction, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, reduction, List.mem_range.mp hr, rfl⟩
  · rintro ⟨hp, reduction, hr, hl⟩
    apply List.mem_map.mpr
    refine ⟨reduction, List.mem_range.mpr hr, ?_⟩
    cases origin with
    | mk pair lane => simp_all [axisLane]

theorem layout_semantics (pairs : Nat) (layout : Layout) (output : Nat) (origin : Origin) :
    origin ∈ origins pairs layout output ↔
      match layout with
      | .elementwise _ => origin.pair < pairs ∧ origin.lane = output
      | .allElements lanes => origin.pair = 0 ∧ origin.lane < lanes
      | .axis _ reduced inner => origin.pair = 0 ∧
          ∃ reduction, reduction < reduced ∧
            origin.lane = (output / inner * reduced + reduction) * inner + output % inner := by
  cases layout with
  | elementwise lanes => exact elementwise_origins_mem pairs lanes output origin
  | allElements lanes => exact allElements_origins_mem pairs lanes output origin
  | axis outer reduced inner => exact axis_origins_mem pairs outer reduced inner output origin

/-- Positional arithmetic used by the resolved dimension collapse. -/
theorem radix_div (base radix residue : Nat) (positive : 0 < radix)
    (bound : residue < radix) : (base * radix + residue) / radix = base := by
  rw [Nat.add_comm, Nat.add_mul_div_right residue base positive,
    Nat.div_eq_of_lt bound, Nat.zero_add]

theorem radix_mod (base radix residue : Nat) (bound : residue < radix) :
    (base * radix + residue) % radix = residue := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bound]

theorem radix_bound (base radix residue limit : Nat) (baseBound : base < limit)
    (residueBound : residue < radix) : base * radix + residue < limit * radix := by
  have blockBound := Nat.mul_le_mul_right radix (Nat.succ_le_of_lt baseBound)
  rw [Nat.succ_mul] at blockBound
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left residueBound _) blockBound

theorem axis_inner_positive (outer reduced inner output : Nat)
    (bound : output < outputLanes (.axis outer reduced inner)) : 0 < inner := by
  cases inner with
  | zero => simp [outputLanes] at bound
  | succ inner => omega

theorem axisLane_quotient (reduced inner output reduction : Nat) (positive : 0 < inner) :
    axisLane reduced inner output reduction / inner = output / inner * reduced + reduction := by
  exact radix_div _ _ _ positive (Nat.mod_lt output positive)

theorem axisLane_remainder (reduced inner output reduction : Nat) :
    axisLane reduced inner output reduction % inner = output % inner := by
  rw [axisLane, Nat.mul_add_mod_self_right, Nat.mod_mod]

theorem axisLane_bounded (outer reduced inner output reduction : Nat)
    (outputBound : output < outputLanes (.axis outer reduced inner))
    (reductionBound : reduction < reduced) :
    axisLane reduced inner output reduction < inputLanes (.axis outer reduced inner) := by
  have positive := axis_inner_positive outer reduced inner output outputBound
  have quotientBound : output / inner < outer :=
    (Nat.div_lt_iff_lt_mul positive).2 outputBound
  exact radix_bound _ _ _ _
    (radix_bound _ _ _ _ quotientBound reductionBound) (Nat.mod_lt output positive)

theorem axisLane_injective (reduced inner output a b : Nat) (positive : 0 < inner)
    (h : axisLane reduced inner output a = axisLane reduced inner output b) : a = b := by
  have divided := congrArg (fun n => n / inner) h
  rw [axisLane_quotient _ _ _ _ positive, axisLane_quotient _ _ _ _ positive] at divided
  exact Nat.add_left_cancel divided

/-- Equality of flat source identities recovers both the output group and its
reduction position; equal sample values cannot hide a duplicate or permutation. -/
theorem axisLane_unique (reduced inner outputA outputB reductionA reductionB : Nat)
    (positive : 0 < inner) (ha : reductionA < reduced) (hb : reductionB < reduced)
    (same : axisLane reduced inner outputA reductionA =
      axisLane reduced inner outputB reductionB) :
    outputA = outputB ∧ reductionA = reductionB := by
  have reducedPositive : 0 < reduced := by omega
  have divided := congrArg (fun n => n / inner) same
  rw [axisLane_quotient _ _ _ _ positive, axisLane_quotient _ _ _ _ positive] at divided
  have outerEqual := congrArg (fun n => n / reduced) divided
  rw [radix_div _ _ _ reducedPositive ha, radix_div _ _ _ reducedPositive hb] at outerEqual
  have reductionEqual := congrArg (fun n => n % reduced) divided
  rw [radix_mod _ _ _ ha, radix_mod _ _ _ hb] at reductionEqual
  have innerEqual := congrArg (fun n => n % inner) same
  rw [axisLane_remainder, axisLane_remainder] at innerEqual
  refine ⟨?_, reductionEqual⟩
  calc
    outputA = inner * (outputA / inner) + outputA % inner := (Nat.div_add_mod _ _).symm
    _ = inner * (outputB / inner) + outputB % inner := by rw [outerEqual, innerEqual]
    _ = outputB := Nat.div_add_mod _ _

def axisOutputFor (reduced inner lane : Nat) : Nat :=
  (lane / inner / reduced) * inner + lane % inner

def axisReductionFor (reduced inner lane : Nat) : Nat := (lane / inner) % reduced

theorem axis_inverse (reduced inner lane : Nat) (positive : 0 < inner) :
    axisLane reduced inner (axisOutputFor reduced inner lane)
      (axisReductionFor reduced inner lane) = lane := by
  unfold axisLane axisOutputFor axisReductionFor
  rw [radix_div _ _ _ positive (Nat.mod_lt lane positive),
      radix_mod _ _ _ (Nat.mod_lt lane positive)]
  have decomposition : lane / inner / reduced * reduced + lane / inner % reduced = lane / inner := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (lane / inner) reduced
  rw [decomposition]
  simpa [Nat.mul_comm] using Nat.div_add_mod lane inner

theorem axis_inverse_bounds (outer reduced inner lane : Nat)
    (bound : lane < inputLanes (.axis outer reduced inner)) :
    axisOutputFor reduced inner lane < outputLanes (.axis outer reduced inner) ∧
      axisReductionFor reduced inner lane < reduced := by
  have innerPositive : 0 < inner := by
    cases inner with
    | zero => simp [inputLanes] at bound
    | succ inner => omega
  have reducedPositive : 0 < reduced := by
    cases reduced with
    | zero => simp [inputLanes] at bound
    | succ reduced => omega
  have quotientBound : lane / inner < outer * reduced :=
    (Nat.div_lt_iff_lt_mul innerPositive).2 bound
  have outerBound : lane / inner / reduced < outer :=
    (Nat.div_lt_iff_lt_mul reducedPositive).2 quotientBound
  exact ⟨radix_bound _ _ _ _ outerBound (Nat.mod_lt lane innerPositive),
    Nat.mod_lt _ reducedPositive⟩

/-- Every existing flat source lane has a legal output group and reduction
index. Zero input extents have no source lane and require no positivity axiom. -/
theorem axis_input_partition (outer reduced inner lane : Nat)
    (bound : lane < inputLanes (.axis outer reduced inner)) :
    ∃ output reduction, output < outputLanes (.axis outer reduced inner) ∧
      reduction < reduced ∧ axisLane reduced inner output reduction = lane := by
  have inverseBounds := axis_inverse_bounds outer reduced inner lane bound
  have positive := axis_inner_positive outer reduced inner
    (axisOutputFor reduced inner lane) inverseBounds.1
  exact ⟨axisOutputFor reduced inner lane, axisReductionFor reduced inner lane,
    inverseBounds.1, inverseBounds.2, axis_inverse reduced inner lane positive⟩

theorem origin_bounded (pairs : Nat) (layout : Layout) (output : Nat) (origin : Origin)
    (supported : layoutSupported pairs layout) (outputBound : output < outputLanes layout)
    (member : origin ∈ origins pairs layout output) :
    origin.pair < pairs ∧ origin.lane < inputLanes layout := by
  cases layout with
  | elementwise lanes =>
      obtain ⟨hp, hl⟩ := (elementwise_origins_mem pairs lanes output origin).1 member
      exact ⟨hp, by simpa [inputLanes, outputLanes, hl] using outputBound⟩
  | allElements lanes =>
      obtain ⟨hp, hl⟩ := (allElements_origins_mem pairs lanes output origin).1 member
      have pairsOne : pairs = 1 := supported
      exact ⟨by omega, hl⟩
  | axis outer reduced inner =>
      obtain ⟨hp, reduction, hr, hl⟩ :=
        (axis_origins_mem pairs outer reduced inner output origin).1 member
      have pairsOne : pairs = 1 := supported
      refine ⟨by omega, ?_⟩
      rw [hl]
      exact axisLane_bounded outer reduced inner output reduction outputBound hr

theorem origins_nodup (pairs : Nat) (layout : Layout) (output : Nat)
    (outputBound : output < outputLanes layout) : (origins pairs layout output).Nodup := by
  cases layout with
  | elementwise lanes =>
      apply List.Pairwise.map _ ?_ List.nodup_range
      intro a b different same
      exact different (congrArg Origin.pair same)
  | allElements lanes =>
      apply List.Pairwise.map _ ?_ List.nodup_range
      intro a b different same
      exact different (congrArg Origin.lane same)
  | axis outer reduced inner =>
      have positive := axis_inner_positive outer reduced inner output outputBound
      apply List.Pairwise.map _ ?_ List.nodup_range
      intro a b different same
      apply different
      exact axisLane_injective reduced inner output a b positive (congrArg Origin.lane same)

/-- Across all public outputs, every in-range pair/lane identity is assigned.
The single-input shape reductions and multi-input elementwise shape are both
covered, including vacuous zero extents. -/
theorem origins_cover_inputs (pairs : Nat) (layout : Layout) (pair lane : Nat)
    (supported : layoutSupported pairs layout) (pairBound : pair < pairs)
    (laneBound : lane < inputLanes layout) :
    ∃ output, output < outputLanes layout ∧ Origin.mk pair lane ∈ origins pairs layout output := by
  cases layout with
  | elementwise lanes =>
      exact ⟨lane, laneBound, (elementwise_origins_mem pairs lanes lane _).2 ⟨pairBound, rfl⟩⟩
  | allElements lanes =>
      have pairsOne : pairs = 1 := supported
      have pairZero : pair = 0 := by omega
      exact ⟨0, by simp [outputLanes],
        (allElements_origins_mem pairs lanes 0 _).2 ⟨pairZero, laneBound⟩⟩
  | axis outer reduced inner =>
      have pairsOne : pairs = 1 := supported
      have pairZero : pair = 0 := by omega
      obtain ⟨output, reduction, ho, hr, hl⟩ := axis_input_partition outer reduced inner lane laneBound
      exact ⟨output, ho,
        (axis_origins_mem pairs outer reduced inner output _).2 ⟨pairZero, reduction, hr, hl.symm⟩⟩

/-- Distinct public output groups cannot consume the same source identity. -/
theorem output_groups_disjoint (pairs : Nat) (layout : Layout) (outputA outputB : Nat)
    (origin : Origin) (boundA : outputA < outputLanes layout)
    (boundB : outputB < outputLanes layout)
    (memberA : origin ∈ origins pairs layout outputA)
    (memberB : origin ∈ origins pairs layout outputB) : outputA = outputB := by
  cases layout with
  | elementwise lanes =>
      have ha := (elementwise_origins_mem pairs lanes outputA origin).1 memberA
      have hb := (elementwise_origins_mem pairs lanes outputB origin).1 memberB
      exact ha.2.symm.trans hb.2
  | allElements lanes =>
      simp only [outputLanes] at boundA boundB
      omega
  | axis outer reduced inner =>
      obtain ⟨_, reductionA, ha, hla⟩ :=
        (axis_origins_mem pairs outer reduced inner outputA origin).1 memberA
      obtain ⟨_, reductionB, hb, hlb⟩ :=
        (axis_origins_mem pairs outer reduced inner outputB origin).1 memberB
      exact (axisLane_unique reduced inner outputA outputB reductionA reductionB
        (axis_inner_positive outer reduced inner outputA boundA) ha hb (hla.symm.trans hlb)).1

theorem contributor_partition (pairs : Nat) (layout : Layout) (origin : Origin)
    (supported : layoutSupported pairs layout)
    (pairBound : origin.pair < pairs) (laneBound : origin.lane < inputLanes layout) :
    ∃ output, output < outputLanes layout ∧ origin ∈ origins pairs layout output ∧
      ∀ other, other < outputLanes layout → origin ∈ origins pairs layout other → other = output := by
  obtain ⟨output, bound, member⟩ := origins_cover_inputs pairs layout origin.pair origin.lane
    supported pairBound laneBound
  have originEta : Origin.mk origin.pair origin.lane = origin := by cases origin; rfl
  rw [originEta] at member
  refine ⟨output, bound, member, ?_⟩
  intro other otherBound otherMember
  exact output_groups_disjoint pairs layout other output origin otherBound bound otherMember member

end CasperLean.OfDetectBus
