import CasperLean.Core.Ports
import CasperLean.Blocks.TwiddleGeneralFamilyCoefficients

namespace Casper.TwiddleGeneralFamily

theorem converter_valid (c : Config) (cv : BusConvertFamily.Configuration)
    (h : c.converter = some cv) : BusConvertFamily.Valid cv := by
  have ready := c.converterReady
  rw [h] at ready
  exact BusConvertFamily.RawConfiguration.resolve_valid _ _ ready.2

theorem convertComponents_contract (w : BusMultFamily.Word)
    (lanes : List BusConvertFamily.LaneConfig)
    (valid : ∀ lane ∈ lanes, 0 < lane.nOut) (offset : Nat) :
    ComponentsSpecification w offset lanes (convertComponents w offset lanes) := by
  induction lanes generalizing offset with
  | nil => exact .nil offset
  | cons lane lanes ih =>
      exact .cons offset lane lanes _ _
        (BusConvertFamily.conversion_contract lane.quantization lane.overflow lane.nOut
          (valid lane (by simp)) lane.bpIn lane.bpOut _)
        (ih (fun l hl => valid l (by simp [hl])) _)

theorem convertedBus_contract (c : BusConvertFamily.Configuration)
    (valid : BusConvertFamily.Valid c) (w : BusMultFamily.Word) :
    ConversionSpecification c w (convertedBus c w) := by
  refine ⟨convertComponents w 0 c.lanes,
    convertComponents_contract w c.lanes (fun lane hl => (valid.2.2 lane hl).1.2.1) 0, ?_⟩
  simp only [convertedBus]
  congr 1
  funext xs
  exact BusMultFamily.packWords_contract _

theorem convertComponents_widths (w : BusMultFamily.Word)
    (lanes : List BusConvertFamily.LaneConfig) (offset : Nat) :
    (convertComponents w offset lanes).map Prod.fst = lanes.map (·.nOut) := by
  induction lanes generalizing offset with
  | nil => rfl
  | cons lane lanes ih => simp only [convertComponents, List.map_cons, ih]

/-- Successful final conversion preserves every generated component's width
and packs a canonical word. The bound includes arbitrary noncanonical inputs. -/
theorem convertedBus_shape (c : BusConvertFamily.Configuration)
    (input output : BusMultFamily.Word) (h : convertedBus c input = some output) :
    output.width = (c.lanes.map (·.nOut)).sum ∧ output.bits < 2 ^ output.width := by
  cases hg : BusConvertFamily.gatherFields (convertComponents input 0 c.lanes) with
  | none => simp [convertedBus, hg] at h
  | some fields =>
      have hw : BusMultFamily.packWords (fields.map fun x => ⟨x.1, x.2⟩) = output := by
        simpa [convertedBus, hg] using h
      rw [← hw]
      constructor
      · have widths := BusConvertFamily.gatherFields_widths _ _ hg
        simpa only [BusMultFamily.packWords_width, List.map_map, Function.comp_def,
          convertComponents_widths] using congrArg List.sum widths
      · exact BusMultFamily.packWords_bounded _

/-- No failed component is silently omitted from the output bus. -/
theorem convertedBus_error_iff (c : BusConvertFamily.Configuration)
    (input : BusMultFamily.Word) :
    convertedBus c input = none ↔
      ∃ width, (width, none) ∈ convertComponents input 0 c.lanes := by
  simp only [convertedBus, Option.map_eq_none_iff]
  exact BusConvertFamily.gatherFields_none_iff _

theorem finishValue_contract (c : Config)
    (x : Except BusMultFamily.EvalError BusMultFamily.Word) :
    ValueSpecification c x (finishValue c x) := by
  cases x with
  | error e => simp [ValueSpecification, finishValue]
  | ok w =>
      cases h : c.converter with
      | none => simp [ValueSpecification, finishValue, h]
      | some cv =>
          simp only [ValueSpecification, finishValue, h]
          exact ⟨convertedBus cv w, convertedBus_contract cv (converter_valid c cv h) w, rfl⟩

theorem data_pipeline_formula (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    executeData c data input t =
      (delayedDataSpecification c (coefficientTrace c data input) t).map
        (BusMultFamily.Packet.map (finishValue c)) := by
  simp only [executeData, BusMultFamily.registers_clock, BusMultFamily.mapStream,
    delayedDataSpecification]
  split
  · rw [BusMultFamily.executeData_contract]
    rfl
  · rfl

theorem data_contract (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    DataSpecification c (coefficientTrace c data input) t (executeData c data input t) := by
  rw [data_pipeline_formula]
  unfold DataSpecification
  cases h : delayedDataSpecification c (coefficientTrace c data input) t with
  | none => rfl
  | some packet => exact ⟨finishValue c packet.value, finishValue_contract c _, rfl⟩

theorem side_contract (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    executeSide c data input t = sideSpecification c (coefficientTrace c data input) t := by
  unfold executeSide sideSpecification
  cases h : c.multiplier.miscDelay with
  | none =>
      simp only [BusMultFamily.registers_clock]
      split <;> rfl
  | some delay =>
      rw [BusMultFamily.registers_compose]
      simp only [BusMultFamily.registers_clock, multiplierInputs, routedInputs]

/-- Complete public parent contract for every resolved generated drawing,
every resolved coefficient data set, and arbitrary unbounded input histories.
All child-correctness obligations are discharged, not premises. -/
theorem family_contract (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : FamilyContract c data input (execute c data input) := by
  refine ⟨coefficientTrace c data input,
    CoeffGenFamily.family_contract c.coefficient data c.source.miscWidth
      (coefficientInput c.source input), ?_⟩
  intro t
  exact ⟨data_contract c data input t,
    congrArg (Option.map (unpackAi c.source)) (side_contract c data input t),
    congrArg (Option.map (unpackSync c.source)) (side_contract c data input t),
    by simp only [execute, observe, side_contract]⟩

theorem run_shape (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (length : Nat) : (run c data input length).length = length := by
  simp [run]

theorem run_prefix (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (short long : Nat) (h : short ≤ long) :
    (run c data input long).take short = run c data input short := by
  simp [run, BusMultFamily.take_map, List.take_range, Nat.min_eq_left h]

theorem converter_state_shape (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    (converterState c data input t).length = postMultiplierLatency c := by
  exact BusMultFamily.bankState_shape _ _ _

theorem converter_state_initial (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) :
    converterState c data input 0 = List.replicate (postMultiplierLatency c) none := by
  exact BusMultFamily.bankState_initial _ _

theorem converter_state_step (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t index : Nat) (h : index + 1 < postMultiplierLatency c) :
    (converterState c data input (t + 1))[index + 1]? =
      (converterState c data input t)[index]? := by
  unfold converterState
  rw [BusMultFamily.bankState_cell_step _ _ t (index + 1) h,
    BusMultFamily.bankState_cell _ _ t index (by omega)]

/-- Actual output-packet identity, independent of equal payloads or numerical
success. The clock is the coefficient child's output clock at the multiplier. -/
theorem multiplier_clock_identity (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) (packet : BusMultFamily.Packet DataResult)
    (h : executeData c data input t = some packet) :
    packet.origin + c.multiplier.dataDelay + postMultiplierLatency c = t := by
  simp only [executeData, BusMultFamily.registers_clock, BusMultFamily.mapStream] at h
  split at h
  next depth =>
    cases hm : BusMultFamily.executeData c.multiplier (multiplierInputs c data input)
        (t - postMultiplierLatency c) with
    | none => simp [hm] at h
    | some original =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      have hi := BusMultFamily.output_identity c.multiplier (multiplierInputs c data input)
        (t - postMultiplierLatency c) original hm
      cases h
      change original.origin + c.multiplier.dataDelay + postMultiplierLatency c = t
      omega
  next depth => simp at h

/-- Original input-event identity is present only after coefficient fill. -/
theorem source_clock_identity (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t event : Nat) (packet : BusMultFamily.Packet DataResult)
    (present : executeData c data input t = some packet)
    (origin : inputOrigin c data packet = some event) :
    event + totalDataLatency c data = t := by
  have hp := multiplier_clock_identity c data input t packet present
  unfold inputOrigin at origin
  split at origin
  next hc =>
    have he := Option.some.inj origin
    unfold totalDataLatency
    omega
  next hc => simp at origin

theorem no_duplicate_source_event (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t u event : Nat) (p q : BusMultFamily.Packet DataResult)
    (hp : executeData c data input t = some p) (hq : executeData c data input u = some q)
    (op : inputOrigin c data p = some event) (oq : inputOrigin c data q = some event) : t = u := by
  have ht := source_clock_identity c data input t event p hp op
  have hu := source_clock_identity c data input u event q hq oq
  omega

theorem source_event_ordering (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t u a b : Nat) (p q : BusMultFamily.Packet DataResult)
    (hp : executeData c data input t = some p) (hq : executeData c data input u = some q)
    (op : inputOrigin c data p = some a) (oq : inputOrigin c data q = some b) :
    a < b ↔ t < u := by
  have ht := source_clock_identity c data input t a p hp op
  have hu := source_clock_identity c data input u b q hq oq
  omega

theorem downstream_startup (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat)
    (h : t < c.multiplier.dataDelay + postMultiplierLatency c) :
    executeData c data input t = none := by
  rw [data_pipeline_formula]
  unfold delayedDataSpecification
  split
  next hc =>
    have hd : ¬ c.multiplier.dataDelay ≤ t - postMultiplierLatency c := by omega
    simp [BusMultFamily.dataSpec, BusMultFamily.origin, hd]
  next hc => rfl

theorem downstream_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    executeData c data input (event + c.multiplier.dataDelay + postMultiplierLatency c) =
      (do let a ← (multiplierInputs c data input).a event
          let b ← (multiplierInputs c data input).b event
          pure ⟨event, finishValue c (BusMultFamily.busSpec c.multiplier (a, b))⟩) := by
  simp only [executeData, BusMultFamily.registers_clock]
  simp only [Nat.le_add_left, ite_eq_left, Nat.add_sub_cancel_right, BusMultFamily.mapStream,
    BusMultFamily.delivery]
  cases ha : (multiplierInputs c data input).a event <;>
    cases hb : (multiplierInputs c data input).b event <;>
    simp [BusMultFamily.Packet.map]

/-- Every physical input event reaches the public data output, even when the
numerical result records a source mismatch or an overflow error. No enable or
fairness premise is required because the downstream pipeline runs freely. -/
theorem source_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    ∃ packet, executeData c data input (event + totalDataLatency c data) = some packet ∧
      inputOrigin c data packet = some event := by
  obtain ⟨word, hw, hm⟩ := coefficient_delivery c data input event
  let packet : BusMultFamily.Packet DataResult :=
    ⟨event + coefficientLatency c data,
      finishValue c (BusMultFamily.busSpec c.multiplier
        (⟨CoeffGenFamily.packedWidth word, word.packed⟩,
         ⟨c.source.dataWidth, (input event).bi % 2 ^ c.source.dataWidth⟩))⟩
  refine ⟨packet, ?_, ?_⟩
  · have hd := downstream_delivery c data input (event + coefficientLatency c data)
    simpa [totalDataLatency, Nat.add_assoc, multiplierInputs, routedInputs, hw, hm,
      packedInput_bi, packet] using hd
  · simp [packet, inputOrigin]

/-- The misc carrier uses exactly the data delay for every successful parent
configuration; the decoded carrier comes from the same original input clock. -/
theorem side_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    executeSide c data input (event + totalDataLatency c data) =
      some (inputTail c.source (input event)).bits := by
  obtain ⟨word, hw, hm⟩ := coefficient_delivery c data input event
  have ht : c.multiplier.dataDelay + postMultiplierLatency c ≤
      event + totalDataLatency c data := by
    unfold totalDataLatency
    omega
  have sub : event + totalDataLatency c data -
      (c.multiplier.dataDelay + postMultiplierLatency c) = event + coefficientLatency c data := by
    unfold totalDataLatency
    omega
  simp only [executeSide, (multiplier_pipeline_alignment c).1, BusMultFamily.registers_compose,
    BusMultFamily.registers_clock, ite_eq_left ht, sub]
  simp [multiplierInputs, routedInputs, hm, packedInput_tail]

/-- All public sidebands align with the delivered data event. ai is normalized
to its declared bus width; sync and async enable are preserved exactly. -/
theorem public_sideband_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    (execute c data input (event + totalDataLatency c data)).ao =
        some ((input event).ai % 2 ^ c.source.dataWidth) ∧
    (execute c data input (event + totalDataLatency c data)).sync =
        some (input event).sync ∧
    (execute c data input (event + totalDataLatency c data)).dvalid =
        (if c.source.async then some (some (input event).enable) else none) := by
  simp only [execute, observe, side_delivery, Option.map_some, inputTail_ai, inputTail_sync]
  refine ⟨True.intro, True.intro, ?_⟩
  cases ha : c.source.async <;> simp [ha, inputTail_enable]

/-- A quantified end-to-end useful-operation statement. It joins data event
identity, output presence and every sideband at the same physical clock. -/
theorem complete_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    ∃ packet,
      (execute c data input (event + totalDataLatency c data)).bwo = some packet ∧
      inputOrigin c data packet = some event ∧
      (execute c data input (event + totalDataLatency c data)).ao =
        some ((input event).ai % 2 ^ c.source.dataWidth) ∧
      (execute c data input (event + totalDataLatency c data)).sync =
        some (input event).sync ∧
      (execute c data input (event + totalDataLatency c data)).dvalid =
        (if c.source.async then some (some (input event).enable) else none) := by
  obtain ⟨packet, hp, ho⟩ := source_delivery c data input event
  exact ⟨packet, hp, ho, public_sideband_delivery c data input event⟩

/-- The public word width is determined by the final generated lane bank.
Floating configurations expose multiplier lanes directly; fixed configurations
expose the signed conversion lanes. -/
def outputDataWidth (c : Config) : Nat :=
  match c.converter with
  | none => (c.multiplier.lanes.map fun lane => lane.format.outputWidth).sum
  | some conversion => (conversion.lanes.map (·.nOut)).sum

/-- Every successful public numerical word has exactly the final generated
bus width and canonical bits. This includes every physical clock, arbitrary
input histories, and present coefficient-startup words; arithmetic error
observations remain separate constructors rather than invented hardware flags. -/
theorem public_word_shape (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) (packet : BusMultFamily.Packet DataResult)
    (word : BusMultFamily.Word)
    (present : (execute c data input t).bwo = some packet)
    (value : packet.value = .word word) :
    word.width = outputDataWidth c ∧ word.bits < 2 ^ word.width := by
  change executeData c data input t = some packet at present
  simp only [executeData, BusMultFamily.registers_clock, BusMultFamily.mapStream] at present
  split at present
  next depth =>
    cases hm : BusMultFamily.executeData c.multiplier (multiplierInputs c data input)
        (t - postMultiplierLatency c) with
    | none => simp [hm] at present
    | some original =>
      simp only [hm, Option.map_some, Option.some.injEq] at present
      have result := (congrArg BusMultFamily.Packet.value present).trans value
      change finishValue c original.value = .word word at result
      cases hv : original.value with
      | error reason => simp [hv, finishValue] at result
      | ok product =>
        cases hc : c.converter with
        | none =>
          have hw : product = word := by simpa [hv, finishValue, hc] using result
          have shape := BusMultFamily.executeData_success_shape c.multiplier
            (multiplierInputs c data input) (t - postMultiplierLatency c)
            original product hm hv
          simpa only [outputDataWidth, hc, hw] using shape
        | some conversion =>
          cases hg : convertedBus conversion product with
          | none => simp [hv, finishValue, hc, hg, packageConverted] at result
          | some converted =>
            have hw : converted = word := by
              simpa [hv, finishValue, hc, hg, packageConverted] using result
            have shape := convertedBus_shape conversion product converted hg
            simpa only [outputDataWidth, hc, hw] using shape
  next depth => simp at present

/-! ### Universal graph completeness (Pilot Gate G1 §9.2) -/

/-- Both endpoints of every generated numbered wire name generated nodes. -/
theorem generatedWires_endpoints_in_nodes (d : Drawing) :
    ∀ w ∈ generatedWires d,
      w.source.node ∈ generatedNodes d ∧ w.target.node ∈ generatedNodes d := by
  cases d with
  | general c =>
    cases hf : c.source.floating <;> cases ha : c.source.async <;>
      by_cases hp : 0 < postPipelineLatency c.source <;>
      simp [generatedWires, generatedNodes, hf, ha, hp, finalProductNode,
        finalMiscNode, finalMiscPort, postProductNode, postMiscNode, postMiscPort, wire]
  | quarterTurn c =>
    cases ha : c.source.async <;>
      simp [generatedWires, generatedNodes, ha, wire] <;>
      intro a x hx hw <;> rcases hw with rfl | rfl | rfl | rfl <;> simp [hx]

/-- Every generated endpoint names an existing one-based port, including the
unbounded three-slice/three-pack fanout of every quarter-turn lane. -/
theorem generatedWires_ports_valid (d : Drawing) :
    ∀ w ∈ generatedWires d, PortsValid d w := by
  cases d with
  | general c =>
    cases hf : c.source.floating <;> cases ha : c.source.async <;>
      by_cases hp : 0 < postPipelineLatency c.source <;>
      simp [generatedWires, PortsValid, inputArity, outputArity, Drawing.parameters,
        hf, ha, hp, finalProductNode, finalMiscNode, finalMiscPort,
        postProductNode, postMiscNode, postMiscPort, wire]
  | quarterTurn c =>
    cases ha : c.source.async <;>
      simp [generatedWires, PortsValid, inputArity, outputArity, Drawing.parameters, ha, wire] <;>
      intro a x hx hw <;> rcases hw with rfl | rfl | rfl | rfl <;>
      simp [inputArity, outputArity] <;> omega

/-- The core graph includes all three input packing edges and both independent
coefficient/misc routes into the multiplier. This is stronger than output-only
driver checks and rejects deletion of any required internal edge. -/
theorem general_internal_wiring (c : Config) :
    wire .bi 1 .busCreate 1 ∈ generatedWires (.general c) ∧
    wire .syncIn 1 .busCreate 2 ∈ generatedWires (.general c) ∧
    wire .ai 1 .busCreate 3 ∈ generatedWires (.general c) ∧
    wire .syncIn 1 .coefficient 1 ∈ generatedWires (.general c) ∧
    wire .coefficient 1 .multiplier 1 ∈ generatedWires (.general c) ∧
    wire .preSplit 1 .multiplier 2 ∈ generatedWires (.general c) ∧
    wire .preSplit 2 .multiplier 3 ∈ generatedWires (.general c) ∧
    wire .busCreate 1 .coefficient (if c.source.async then 3 else 2) ∈ generatedWires (.general c) ∧
    wire .coefficient (if c.source.async then 3 else 2) .preSplit 1 ∈ generatedWires (.general c) := by
  cases ha : c.source.async <;> simp [generatedWires, ha]

/-- Each enabled sideband input, terminated child-valid port, and public-valid
output has its concrete source port. -/
theorem general_async_wiring (c : Config) (ha : c.source.async = true) :
    wire .en 1 .busCreate 4 ∈ generatedWires (.general c) ∧
    wire .en 1 .coefficient 2 ∈ generatedWires (.general c) ∧
    wire .coefficient 2 .terminator 1 ∈ generatedWires (.general c) ∧
    wire .postSplit 3 .dvalid 1 ∈ generatedWires (.general c) := by
  simp [generatedWires, ha]

theorem general_post_pipeline_wiring (c : Config) (hp : 0 < postPipelineLatency c.source) :
    wire .multiplier 1 .productPipeline 1 ∈ generatedWires (.general c) ∧
    wire .multiplier 2 .miscPipeline 1 ∈ generatedWires (.general c) := by
  simp [generatedWires, hp]

theorem general_conversion_wiring (c : Config) (hf : c.source.floating = false) :
    wire (postProductNode c.source) 1 .converter 1 ∈ generatedWires (.general c) ∧
    wire (postMiscNode c.source) (postMiscPort c.source) .converter 2 ∈ generatedWires (.general c) := by
  simp [generatedWires, hf]

theorem general_public_drivers (c : Config) :
    wire (finalProductNode c.source) 1 .bwo 1 ∈ generatedWires (.general c) ∧
    wire (finalMiscNode c.source) (finalMiscPort c.source) .postSplit 1 ∈ generatedWires (.general c) ∧
    wire .postSplit 1 .syncOut 1 ∈ generatedWires (.general c) ∧
    wire .postSplit 2 .ao 1 ∈ generatedWires (.general c) := by
  simp [generatedWires]

/-- Every requested quarter-turn lane includes its inverter and all four
numbered slice/pack connections, including real payload and imaginary bypass. -/
theorem quarter_turn_lane_wiring (c : QuarterTurnConfig) (lane : Nat)
    (hl : lane < c.source.nInputs.toNat) :
    Node.invertSign lane ∈ generatedNodes (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 1) (.invertSign lane) 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 3) .rotationPack (3 * lane + 1) ∈ generatedWires (.quarterTurn c) ∧
    wire (.invertSign lane) 1 .rotationPack (3 * lane + 2) ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 2) .rotationPack (3 * lane + 3) ∈ generatedWires (.quarterTurn c) := by
  have hi : lane ∈ List.range c.source.nInputs.toNat := List.mem_range.mpr hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcast : (lane : Int) < c.source.nInputs := by omega
    simp [generatedNodes, hcast]
  all_goals
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨lane, hi, by simp⟩

theorem quarter_turn_public_drivers (c : QuarterTurnConfig) :
    wire .bi 1 .rotationSplit 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .ai 1 .rotationAiDelay 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationAiDelay 1 .ao 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationPack 1 .rotationDataDelay 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationDataDelay 1 .bwo 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .syncIn 1 .rotationSyncDelay 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationSyncDelay 1 .syncOut 1 ∈ generatedWires (.quarterTurn c) ∧
    (c.source.async = true →
      wire .en 1 .rotationValidDelay 1 ∈ generatedWires (.quarterTurn c) ∧
      wire .rotationValidDelay 1 .dvalid 1 ∈ generatedWires (.quarterTurn c)) := by
  cases ha : c.source.async <;> simp [generatedWires, ha]

/-- Public output completeness is proved with explicit paths beginning at
public inputs and traversing the full parent graph. No empty driver relation
or assumed connectivity premise can satisfy this contract. -/
theorem public_outputs_reachable (d : Drawing) : PubliclyDriven d := by
  cases d with
  | general c =>
    intro output ho
    cases hf : c.source.floating <;> cases ha : c.source.async <;>
      by_cases hp : 0 < postPipelineLatency c.source <;>
      simp only [publicOutputs, Drawing.parameters, ha, Bool.false_eq_true,
        ite_false, ite_true, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl <;>
      simp [publicInputs, Drawing.parameters, outputRoute, hf, ha, hp,
        DirectedPath, generatedWires, finalProductNode, finalMiscNode,
        finalMiscPort, postProductNode, postMiscNode, postMiscPort, wire, exists_or]
  | quarterTurn c =>
    have hn : 0 < c.source.nInputs.toNat := by have := c.nInputsPositive; omega
    have hsplit := (quarter_turn_lane_wiring c 0 hn).2.2.1
    intro output ho
    cases ha : c.source.async <;>
      simp only [publicOutputs, Drawing.parameters, ha, Bool.false_eq_true,
        ite_false, ite_true, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl <;>
      simp [publicInputs, Drawing.parameters, outputRoute, ha,
        DirectedPath, generatedWires, wire] <;>
      exact ⟨3, 1, 0, c.nInputsPositive, Or.inl ⟨rfl, rfl⟩⟩

/-- Both generator branches have a nonempty graph, all endpoints, every
public output, and paths to the actual inputs. -/
theorem generated_graph_complete (d : Drawing) :
    generatedNodes d ≠ [] ∧ generatedWires d ≠ [] ∧
    (∀ w ∈ generatedWires d,
      w.source.node ∈ generatedNodes d ∧ w.target.node ∈ generatedNodes d) ∧
    (∀ w ∈ generatedWires d, PortsValid d w) ∧ PubliclyDriven d := by
  refine ⟨?_, ?_, generatedWires_endpoints_in_nodes d, generatedWires_ports_valid d, public_outputs_reachable d⟩
  · cases d <;> simp [generatedNodes]
  · cases d <;> simp [generatedWires]

/-! ### Exact floating quarter-turn and unified drawing contract -/

/-- The payload below the sign bit is unchanged, and the new sign is exactly
one minus the old bit. The proof applies to every input bit pattern. -/
theorem flipSignBit_contract (width bits : Nat) (hw : 0 < width) :
    flipSignBit width bits < 2 ^ width ∧
    flipSignBit width bits % 2 ^ (width - 1) = bits % 2 ^ (width - 1) ∧
    flipSignBit width bits / 2 ^ (width - 1) = 1 - (bits / 2 ^ (width - 1)) % 2 := by
  have hp : 0 < 2 ^ (width - 1) := Nat.two_pow_pos _
  have hm : bits % 2 ^ (width - 1) < 2 ^ (width - 1) := Nat.mod_lt _ hp
  have hs : (bits / 2 ^ (width - 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have he : 2 ^ width = 2 * 2 ^ (width - 1) := by
    calc
      2 ^ width = 2 ^ ((width - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (width - 1) := by rw [Nat.pow_succ]; omega
  have hsign : 1 - (bits / 2 ^ (width - 1)) % 2 ≤ 1 := Nat.sub_le _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold flipSignBit
    have hprod := Nat.mul_le_mul_right (2 ^ (width - 1)) hsign
    omega
  · simp [flipSignBit, Nat.add_mod]
  · exact Casper.Blocks.CosinFamily.unpackHigh_packWords (width - 1) _ _ hm

/-- A quarter-turn lane puts Im in the upper component, flips only Re's sign,
and keeps a canonical packed word. No floating arithmetic or NaN canonicalization
is involved. -/
theorem quarter_turn_lane_contract (width re im : Nat) (hw : 0 < width) :
    (quarterTurnLane width re im).width = 2 * width ∧
    (quarterTurnLane width re im).bits / 2 ^ width = im % 2 ^ width ∧
    (quarterTurnLane width re im).bits % 2 ^ width = flipSignBit width re ∧
    (quarterTurnLane width re im).bits < 2 ^ (2 * width) := by
  have hs := (flipSignBit_contract width re hw).1
  have hp := Nat.two_pow_pos width
  have hi := Nat.mod_lt im hp
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact Casper.Blocks.CosinFamily.unpackHigh_packWords width _ _ hs
  · exact Casper.Blocks.CosinFamily.unpackLow_packWords width _ _ hs
  · change (im % 2 ^ width) * 2 ^ width + flipSignBit width re < 2 ^ (2 * width)
    rw [Nat.two_mul, Nat.pow_add]
    have hx : (im % 2 ^ width + 1) * 2 ^ width ≤ 2 ^ width * 2 ^ width :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at hx
    omega

/-- Complete packed-word refinement with independently specified slices and
lane order. This forbids an identity datapath masquerading as a rotation. -/
theorem quarter_turn_word_contract (c : QuarterTurnConfig) (bits : Nat) :
    quarterTurnWord c.source bits = quarterTurnWordSpec c.source bits ∧
    (quarterTurnWord c.source bits).width = c.source.dataWidth ∧
    (quarterTurnWord c.source bits).bits < 2 ^ c.source.dataWidth := by
  have hw : 0 ≤ componentWidth c.source := by have := c.widthGreaterOne; omega
  have hn : 0 ≤ c.source.nInputs := by have := c.nInputsPositive; omega
  have sumConst (xs : List Nat) (width : Nat) :
      (xs.map fun _ => width).sum = xs.length * width := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have shape : (quarterTurnWord c.source bits).width = c.source.dataWidth := by
    simp only [quarterTurnWord, BusMultFamily.packWords_width, List.map_map,
      Function.comp_def, quarterTurnLane]
    change ((List.range c.source.nInputs.toNat).map
      (fun _ => 2 * (componentWidth c.source).toNat)).sum =
        (2 * c.source.nInputs * componentWidth c.source).toNat
    rw [sumConst, List.length_range,
      Int.toNat_mul (Int.mul_nonneg (by decide) hn) hw,
      Int.toNat_mul (by decide) hn]
    simp [Nat.mul_assoc, Nat.mul_comm]
  refine ⟨?_, shape, ?_⟩
  · unfold quarterTurnWord quarterTurnWordSpec
    rw [BusMultFamily.packWords_contract]
    congr 1
    apply List.map_congr_left
    intro lane _
    simp [quarterTurnComponents, quarterTurnLane, flipSignBit, Nat.add_assoc]
  · rw [← shape]
    exact BusMultFamily.packWords_bounded _

/-- Kernel-checked execution of all four delay paths for arbitrary clocks,
including startup, stalls, and simultaneous sync/disable. -/
theorem quarter_turn_contract (c : QuarterTurnConfig) (input : Nat → Input) (t : Nat) :
    executeQuarterTurn c input t = quarterTurnSpecification c input t := by
  unfold executeQuarterTurn quarterTurnSpecification
  simp only [(quarter_turn_word_contract c _).1]
  simp only [BusMultFamily.registers_clock]
  by_cases ht : t < rotationLatency c
  · have hn : ¬ rotationLatency c ≤ t := by omega
    simp [ht, hn]
  · have hn : rotationLatency c ≤ t := by omega
    simp [ht, hn]

theorem quarter_turn_complete_delivery (c : QuarterTurnConfig) (input : Nat → Input) (event : Nat) :
    executeQuarterTurn c input (event + rotationLatency c) =
      ⟨some ⟨event, .word (quarterTurnWord c.source (input event).bi)⟩,
       some ((input event).ai % 2 ^ c.source.dataWidth), some (input event).sync,
       if c.source.async then some (some (input event).enable) else none⟩ := by
  rw [quarter_turn_contract]
  simp [quarterTurnSpecification, ← (quarter_turn_word_contract c _).1]

/-- Parent-specific forwarding of all fixed coefficient contracts. The wrappers
below retain the accepted primitive boundary for resolved coefficient values. -/
theorem coefficient_phase_precision (p : Parameters) (q : Casper.FeedbackOsc.Rounding) :
    (CoeffGenFamily.analyze (coefficientParameters p q)).phaseFraction =
      ((CoeffGenFamily.coefficientAt (CoeffGenFamily.reversedCoeffs (coefficientParameters p q)) 0 : Int) : Rat) /
        CoeffGenFamily.powTwo p.fftSize ∧
    CoeffGenFamily.phaseFormatSpecifier = "%.17g" := by
  exact ⟨rfl, CoeffGenFamily.phase_formatting_full_precision⟩

theorem coefficient_phase_propagation (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (a : CoeffGenFamily.Analysis) (bits : Nat) (multiple : Int) (pipeline : Nat) :
    (CoeffGenFamily.oscillatorParameters (coefficientParameters p q) a bits multiple pipeline).phaseInitial =
      a.phaseFraction ∧
    let plan := CoeffGenFamily.storagePlan (coefficientParameters p q) a bits multiple
    (CoeffGenFamily.cosinRaw (coefficientParameters p q) bits multiple plan).phaseNumerator =
      plan.residualPhase.num ∧
    (CoeffGenFamily.cosinRaw (coefficientParameters p q) bits multiple plan).phaseDenominator =
      plan.residualPhase.den ∧
    plan.residualPhase = a.phaseFraction -
      (CoeffGenFamily.floorRat (a.phaseFraction * 4) : Rat) / 4 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem coefficient_progression_complete (p : Parameters) :
    CoeffGenFamily.sourceInOrder p.coeffs = true ↔
      ∀ i, i + 2 < p.coeffs.length →
        CoeffGenFamily.coefficientAt p.coeffs (i + 2) - CoeffGenFamily.coefficientAt p.coeffs (i + 1) =
          CoeffGenFamily.coefficientAt p.coeffs (i + 1) - CoeffGenFamily.coefficientAt p.coeffs i :=
  CoeffGenFamily.source_in_order_iff_all_adjacent_diffs _

theorem coefficient_sharing_memory (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (a : CoeffGenFamily.Analysis) (tableBits : Nat) (multipleBits : Int) :
    let plan := CoeffGenFamily.storagePlan (coefficientParameters p q) a tableBits multipleBits
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
      (tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  CoeffGenFamily.sharing_updates_n_brams _ _ _ _

theorem coefficient_period_counter_bypassed (c : CoeffGenFamily.OscConfig)
    (h : c.stepPeriod = 0) :
    oscillatorPeriodCounter c = none ∧
      ("en/1", "feedback_osc/2") ∈ CoeffGenFamily.generatedWires (.oscillator c) := by
  simp [oscillatorPeriodCounter, CoeffGenFamily.generatedWires, h]

theorem coefficient_period_counter_configured (c : CoeffGenFamily.OscConfig)
    (h : c.stepPeriod ≠ 0) :
    ∃ block, oscillatorPeriodCounter c = some block ∧
      (block.name, block.source) ∈ CoeffGenFamily.generatedNodes (.oscillator c) ∧
      CoeffGenFamily.getParamStr block.params "implementation" = some "Fabric" ∧
      CoeffGenFamily.getParamStr block.params "n_bits" = some (toString c.stepPeriod) ∧
      CoeffGenFamily.getParamStr block.params "rst" = some "on" ∧
      CoeffGenFamily.getParamStr block.params "en" = some (if c.source.async then "on" else "off") ∧
      ("rst/1", "counter/1") ∈ CoeffGenFamily.generatedWires (.oscillator c) ∧
      (c.source.async = true →
        ("en/1", "counter/2") ∈ CoeffGenFamily.generatedWires (.oscillator c)) := by
  unfold oscillatorPeriodCounter
  rw [if_neg h]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [CoeffGenFamily.generatedNodes, h]
  · simp [CoeffGenFamily.generatedWires, h]
  · intro ha
    simp [CoeffGenFamily.generatedWires, CoeffGenFamily.Config.source, h, ha]

/-- Wide coefficient storage is lossless for every representable ROM word,
covering both lookup and oscillator packed coefficient pairs. -/
theorem coefficient_wide_storage_exact (width : Nat) (word : Int)
    (hw : width ≤ 64) (hb : 0 ≤ word ∧ word < Casper.FeedbackOsc.pow2 width) :
    Casper.FeedbackOsc.concatenate (Casper.FeedbackOsc.unsignedCoeffRom width word) = word ∧
    (53 < width → Casper.FeedbackOsc.unsignedCoeffRom width word =
      .split (word / 4294967296) (word % 4294967296)) := by
  have h := Casper.FeedbackOsc.rom_exact width word hw hb
  exact ⟨h.1, fun hh => (h.2.2 hh).1⟩

theorem coefficient_singleton_floating_format (c : CoeffGenFamily.StaticConfig)
    (data : CoeffGenFamily.ResolvedData) (miscWidth : Nat) (input : Nat → CoeffGenFamily.Input)
    (t : Nat) (hfl : c.format ≠ .fixed) :
    ∃ word, (CoeffGenFamily.staticOutput c data miscWidth input t).coefficient = some word ∧
      word.format = c.format ∧ word.binaryPoint = 0 ∧ word.componentWidth = c.width ∧
      word.realBits = (data.staticWords c).1.val ∧
      word.imaginaryBits = (data.staticWords c).2.val := by
  refine ⟨_, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp [hfl]

theorem coefficient_singleton_split_exact (width word : Nat)
    (hw : 32 ≤ width) (hb : word < CoeffGenFamily.modulus width) :
    CoeffGenFamily.joinWord32 (CoeffGenFamily.splitWord32 word).1
      (CoeffGenFamily.splitWord32 word).2 = word ∧
    (CoeffGenFamily.splitWord32 word).1 < CoeffGenFamily.modulus (width - 32) ∧
    (CoeffGenFamily.splitWord32 word).2 < CoeffGenFamily.modulus 32 :=
  CoeffGenFamily.splitWord32_roundtrip width word hw hb

/-- The repaired oscillator output carries the selected floating format and
adds the conversion delay equally to coefficient and misc transport. -/
theorem coefficient_oscillator_floating_format (c : CoeffGenFamily.OscConfig)
    (data : CoeffGenFamily.ResolvedData) (miscWidth : Nat) (input : Nat → CoeffGenFamily.Input)
    (t : Nat) (hfl : c.outputFormat ≠ .fixed) :
    ∃ word, (CoeffGenFamily.execute (.oscillator c) data miscWidth input
      (t + CoeffGenFamily.oscillatorTotalLatency c data)).coefficient = some word ∧
      word.format = c.outputFormat ∧ word.binaryPoint = 0 ∧ word.componentWidth = c.outputWidth ∧
      (CoeffGenFamily.execute (.oscillator c) data miscWidth input
        (t + CoeffGenFamily.oscillatorTotalLatency c data)).misc =
          (if c.source.misc then some ((input t).misc % CoeffGenFamily.modulus miscWidth) else none) := by
  obtain ⟨word, hp, hf, hb, hw, _⟩ :=
    CoeffGenFamily.floating_oscillator_converts_output c data miscWidth input t hfl
  exact ⟨word, hp, hf, hb, hw,
    (CoeffGenFamily.oscillator_public_sidebands c data miscWidth input t).2⟩

theorem coefficient_oscillator_feasible_child (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (a : CoeffGenFamily.Analysis) (bits : Nat) (multiple : Int) (timing : Casper.FeedbackOsc.TimingChoice)
    (h : CoeffGenFamily.checkOscillatorFeasibility (coefficientParameters p q) bits = .feasible timing)
    (hb : 0 ≤ p.bramLatency) (hm : 0 ≤ p.multLatency) (ha : 0 ≤ timing.addLatency)
    (hc : 0 ≤ p.convLatency) (hr : 4 * p.rotationBits ≤ 9007199254740992) :
    ∃ child, Casper.FeedbackOsc.resolveConfig (CoeffGenFamily.oscillatorParameters
        (coefficientParameters p q) a bits multiple timing.wclBits) = .ready child ∧
      child.timing = timing :=
  CoeffGenFamily.oscillator_timing_matches_child _ _ _ _ _ h hb hm ha hc hr

/-- Behavioral refinement and full structural completeness for every legal
general or quarter-turn drawing and every unbounded input history. -/
theorem complete_drawing_contract (d : Drawing) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) :
    DrawingContract d data input (executeDrawing d data input) ∧
    generatedNodes d ≠ [] ∧ generatedWires d ≠ [] ∧
    (∀ w ∈ generatedWires d,
      w.source.node ∈ generatedNodes d ∧ w.target.node ∈ generatedNodes d) ∧
    (∀ w ∈ generatedWires d, PortsValid d w) ∧ PubliclyDriven d := by
  refine ⟨?_, generated_graph_complete d⟩
  cases d with
  | general c => exact family_contract c data input
  | quarterTurn c => exact quarter_turn_contract c input

theorem multiplier_data_latency_exact (c : Config) :
    c.multiplier.dataDelay = (fanLatency c.source).toNat + c.source.multLatency.toNat +
      c.source.addLatency.toNat + (effectiveMultPipeLatency c.source).toNat := by
  obtain ⟨_, _, _, ex, af, bf, ls, _, _, he⟩ :=
    multiplier_resolve_fields _ _ c.multiplierReady
  rw [he]
  have hfan : 0 ≤ fanLatency c.source := by
    unfold fanLatency
    split
    · omega
    · split <;> omega
  have fan := BusMultFamily.fan_latency_sum_exact
    (multiplierParameters c.source c.rounding c.overflowCode) hfan
  simp only [BusMultFamily.Resolved.dataDelay]
  rw [fan]
  cases hf : c.source.floating <;>
    cases hp : pipelineMultEnabled c.source <;>
    simp [multiplierParameters, redrawMultiplierParameters,
      BusMultFamily.Params.extraLatency, BusMultFamily.Params.both,
      BusMultFamily.Params.embedded, effectiveMultPipeLatency, hf, hp] <;>
    simp_all [pipelineMultEnabled] <;> omega

theorem coefficient_singleton_branch (c : Config) (h : c.source.coeffs.length = 1) :
    ∃ child, c.coefficient = .constant child := by
  have hr := c.coefficientReady
  have hl : (coefficientParameters c.source c.rounding).coeffs.length = 1 := h
  unfold CoeffGenFamily.resolve at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr
      · simp only [hl, ite_true] at hr
        split at hr
        · cases hr
        · split at hr
          · cases hr
          · split at hr
            · cases hr
            · exact ⟨_, (CoeffGenFamily.Resolution.ready.inj hr).symm⟩

theorem converter_resolved_latency (r : BusConvertFamily.RawConfiguration)
    (cv : BusConvertFamily.Configuration) (h : r.resolve = .ok (.circuit cv)) :
    cv.latency = r.latency.toNat ∧ 0 ≤ r.latency := by
  unfold BusConvertFamily.RawConfiguration.resolve at h
  split at h
  · cases h
  · cases h
  · unfold BusConvertFamily.admitExpanded at h
    split at h
    · cases h
    · split at h
      · cases h
      · unfold BusConvertFamily.admitConfiguration at h
        dsimp only at h
        split at h
        · cases h
          exact ⟨rfl, by omega⟩
        · cases h

theorem conversion_latency_exact (c : Config) :
    conversionLatency c = if c.source.floating then 0 else c.source.convLatency.toNat := by
  cases hc : c.converter with
  | none =>
    have hf := c.converterReady
    rw [hc] at hf
    simp only [ConverterReady] at hf
    simp [conversionLatency, hc, hf]
  | some cv =>
    have hf := c.converterReady
    rw [hc] at hf
    have hl := (converter_resolved_latency _ _ hf.2).1
    simp [conversionLatency, hc, hf.1, hl, converterParameters]

/-- Exact source-derived delay of every successful general drawing, including
coefficient conversion, singleton fan register, embedded multiply pipeline,
paired post-adder pipeline, and fixed output conversion. -/
theorem total_data_latency_exact (c : Config) (data : CoeffGenFamily.ResolvedData) :
    totalDataLatency c data = coefficientLatency c data +
      ((fanLatency c.source).toNat + c.source.multLatency.toNat +
       c.source.addLatency.toNat + (effectiveMultPipeLatency c.source).toNat) +
      (c.source.addPipeLatency.toNat + if c.source.floating then 0 else c.source.convLatency.toNat) := by
  simp only [totalDataLatency, multiplier_data_latency_exact, postMultiplierLatency,
    postPipelineLatency, conversion_latency_exact]

/-- CASPER-051: every legal fixed singleton has the input register shared by
the optimized paths and the same complete pipeline sum; misc aligns to it. -/
theorem fixed_singleton_latency_exact (c : Config) (data : CoeffGenFamily.ResolvedData)
    (hf : c.source.floating = false) (hs : c.source.coeffs.length = 1) :
    totalDataLatency c data =
      1 + c.source.multLatency.toNat + c.source.addLatency.toNat +
      (effectiveMultPipeLatency c.source).toNat + c.source.addPipeLatency.toNat +
      c.source.convLatency.toNat ∧
    c.multiplier.miscDelay = some c.multiplier.dataDelay := by
  obtain ⟨child, hc⟩ := coefficient_singleton_branch c hs
  refine ⟨?_, (multiplier_pipeline_alignment c).1⟩
  rw [total_data_latency_exact]
  simp [coefficientLatency, hc, fanLatency, hf, hs, Nat.add_assoc]

end Casper.TwiddleGeneralFamily


namespace Casper.TwiddleGeneralFamily
namespace Simulink
open Casper.Simulink

variable (c : Config) (data : CoeffGenFamily.ResolvedData)

def inputs : Ports :=
  join (bus Bool (packed c.source.dataWidth)) (bus (PLift (c.source.async = true)) flagTy)

def outputs : Ports :=
  join ⟨Bool, fun b => packed (if b then outputDataWidth c else c.source.dataWidth), true⟩
    (bus (PLift (c.source.async = true)) flagTy)

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  ⟨((x t).data (.inl false)).toNat, ((x t).data (.inl true)).toNat, (x t).sync,
    if h : c.source.async then (x t).data (.inr ⟨h⟩) != 0 else true⟩

/-- Absent words and arithmetic errors read as zero. The contract retains the full result. -/
def decode (y : Output) : PortFrame (outputs c) :=
  let b := match y.bwo.map (·.value) with
    | some (.word w) => w.bits
    | _ => 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun q : Bool => if q then b else y.ao.getD 0)
    (fun _ => (y.dvalid.join.getD false).toNat) i), y.sync.getD false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ execute c data (encode c x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ y, FamilyContract c data (encode c x) y ∧ (block c data).run x = decode c ∘ y :=
  ⟨_, family_contract c data (encode c x), rfl⟩

theorem sync_at (u : Nat → Input) (t : Nat) :
    (execute c data u t).sync.getD false =
      shift (totalDataLatency c data) false (fun k => (u k).sync) t := by
  unfold shift
  split
  · rename_i h
    have he := (public_sideband_delivery c data u (t - totalDataLatency c data)).2.1
    rw [Nat.sub_add_cancel h] at he
    rw [he]
    rfl
  · rename_i h
    change ((executeSide c data u t).map (unpackSync c.source)).getD false = false
    unfold executeSide
    rw [(multiplier_pipeline_alignment c).1]
    change ((BusMultFamily.registers
      (BusMultFamily.registers (multiplierInputs c data u).misc c.multiplier.dataDelay)
      (postMultiplierLatency c) t).map (unpackSync c.source)).getD false = false
    rw [BusMultFamily.registers_compose, BusMultFamily.registers_clock]
    split
    · have ht : t - (c.multiplier.dataDelay + postMultiplierLatency c) <
          coefficientLatency c data := by unfold totalDataLatency at h; omega
      simp [multiplierInputs, routedInputs, coefficient_misc_startup c data u _ ht, unpackSync]
    · rfl

theorem sync : SyncContract (block c data) (totalDataLatency c data) :=
  ⟨rfl, rfl, fun x => funext (sync_at c data (encode c x))⟩

end Simulink
end Casper.TwiddleGeneralFamily
