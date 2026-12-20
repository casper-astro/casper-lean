import CasperLean.Blocks.ButterflyDirectFamilyContract

/-!
Source-to-execution latency and register-state bridges. Signed source delays
are shown nonnegative from successful concrete child resolution before their
natural-number execution clocks are related to the source expressions. Both
adder banks contribute to the data registers and the public control path.
-/
namespace Casper.ButterflyDirectFamily

/-- Every unsuccessful nonempty parent construction retains its actual child
or source result. Neither an unresolved child nor a rejected parameter becomes
an executable empty drawing. -/
def NonRuntimeResolution : Resolution → Prop
  | .empty => False
  | .constructionFailure _ => True
  | .negativeCoefficientZeroDelay _ => True
  | .stageTwoResult _ => True
  | .generalResult _ => True
  | .replicationFailure _ => True
  | .adderResult _ _ => True
  | .conversionModeFailure _ => True
  | .converterResult _ => True
  | .fanExpressionBoundary _ _ => True
  | .normalizationResult _ _ => True
  | .outputSplitFailure _ => True
  | .negativeSideLatency _ => True
  | .ready _ => False

theorem source_resolution_partition (p : Parameters) :
    resolve p = .empty ∨ (∃ c, resolve p = .ready c) ∨ NonRuntimeResolution (resolve p) := by
  cases h : resolve p <;> simp [NonRuntimeResolution]

/-- Successful resolution preserves the complete caller-supplied source
record; every non-runtime result has no executable record to compare. -/
def SourcePreserved (p : Parameters) : Resolution → Prop
  | .ready c => c.source = p
  | _ => True

theorem finish_interface_source (core : CoreConfig)
    (converter : Option BusConvertFamily.Configuration) (hc : ConverterReady core.source converter)
    (norm0 norm1 : Option BusConvertFamily.Configuration)
    (hn : NormalizationsReady core.source norm0 norm1)
    (fan : Nat) (hf : FanReady core.source fan) :
    SourcePreserved core.source (finishInterface core converter hc norm0 norm1 hn fan hf) := by
  unfold finishInterface
  split
  · trivial
  · split
    · rfl
    · trivial

theorem resolve_norm1_source (core : CoreConfig)
    (converter : Option BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) (hd : Dynamic core.source)
    (fan : Nat) (hf : FanReady core.source fan)
    (norm0 : BusConvertFamily.Configuration)
    (h0 : (normalizationParameters core.source false).resolve = .ok (.circuit norm0)) :
    SourcePreserved core.source (resolveNorm1 core converter hc hd fan hf norm0 h0) := by
  unfold resolveNorm1
  split
  · exact finish_interface_source _ _ _ _ _ _ _ _
  · trivial

theorem resolve_norm0_source (core : CoreConfig)
    (converter : Option BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) (hd : Dynamic core.source)
    (fan : Nat) (hf : FanReady core.source fan) :
    SourcePreserved core.source (resolveNorm0 core converter hc hd fan hf) := by
  unfold resolveNorm0
  split
  · exact resolve_norm1_source _ _ _ _ _ _ _ _
  · trivial

theorem resolve_fan_source (core : CoreConfig)
    (converter : Option BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) :
    SourcePreserved core.source (resolveFan core converter hc) := by
  unfold resolveFan
  split
  · split
    · exact resolve_norm0_source _ _ _ _ _ _
    · trivial
  · exact finish_interface_source _ _ _ _ _ _ _ _

theorem resolve_converter_source (core : CoreConfig) (hf : core.source.floating = false)
    (request : ConversionRequest) (hr : conversionRequest core.source = .ok request) :
    SourcePreserved core.source (resolveConverter core hf request hr) := by
  unfold resolveConverter
  split
  · exact resolve_fan_source _ _ _
  · trivial

theorem resolve_conversion_source (core : CoreConfig) :
    SourcePreserved core.source (resolveConversion core) := by
  unfold resolveConversion
  split
  · exact resolve_fan_source _ _ _
  · split
    · trivial
    · exact resolve_converter_source _ _ _ _

theorem resolve_minus_source (twiddle : TwiddleBuilt) (hn : 0 < twiddle.source.nInputs)
    (plus : BusAddsubFamily.Config)
    (hp : BusAddsubFamily.resolveConfig (adderParameters twiddle.source false) = .generated plus) :
    SourcePreserved twiddle.source (resolveMinus twiddle hn plus hp) := by
  unfold resolveMinus
  split
  · exact resolve_conversion_source _
  · trivial

theorem resolve_after_twiddle_source (twiddle : TwiddleBuilt) :
    SourcePreserved twiddle.source (resolveAfterTwiddle twiddle) := by
  unfold resolveAfterTwiddle
  split
  · split
    · exact resolve_minus_source _ _ _ _
    · trivial
  · trivial

theorem resolve_source_invariant (p : Parameters) : SourcePreserved p (resolve p) := by
  unfold resolve
  repeat' first | exact resolve_after_twiddle_source _ | trivial | split

theorem resolve_source (p : Parameters) (c : Config) (h : resolve p = .ready c) :
    c.source = p := by
  have hs := resolve_source_invariant p
  rw [h] at hs
  exact hs

/-- The raw-parameter entry theorem includes the source-record bridge and the
closed independent execution contract, with no assumed child output law. -/
theorem resolved_source_contract (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) :
    c.source = p ∧ FamilyContract c data input (execute c data input) :=
  ⟨resolve_source p c resolved, family_contract c data input⟩

theorem converter_admit_metadata (raw : BusConvertFamily.RawConfiguration)
    (expanded : BusConvertFamily.ExpandedConfiguration)
    (config : BusConvertFamily.Configuration)
    (h : BusConvertFamily.admitExpanded raw expanded = .ok (.circuit config)) :
    0 ≤ raw.latency ∧ config.latency = raw.latency.toNat ∧
      config.of = (raw.of == "on") ∧ config.misc = (raw.misc == "on") ∧
      config.complex = (raw.cmplx == "on") := by
  unfold BusConvertFamily.admitExpanded at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hnonnegative
      dsimp only at h
      unfold BusConvertFamily.admitConfiguration at h
      split at h
      · cases h
        exact ⟨by omega, rfl, rfl, rfl, rfl⟩
      · cases h

theorem raw_converter_metadata (raw : BusConvertFamily.RawConfiguration)
    (config : BusConvertFamily.Configuration)
    (h : raw.resolve = .ok (.circuit config)) :
    0 ≤ raw.latency ∧ config.latency = raw.latency.toNat ∧
      config.of = (raw.of == "on") ∧ config.misc = (raw.misc == "on") ∧
      config.complex = (raw.cmplx == "on") := by
  unfold BusConvertFamily.RawConfiguration.resolve at h
  split at h
  · cases h
  · cases h
  · exact converter_admit_metadata raw _ config h

theorem conversion_request_latency (p : Parameters) (request : ConversionRequest)
    (h : conversionRequest p = .ok request) : request.latency = p.convLatency := by
  cases hq : quantizationCode p.quantization with
  | none => simp [conversionRequest, hq] at h
  | some q =>
      cases ho : overflowCode p.overflow with
      | none => simp [conversionRequest, hq, ho] at h
      | some o =>
          simp only [conversionRequest, hq, ho, pure, Except.pure] at h
          cases h
          rfl

theorem config_converter_metadata (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) :
    c.source.floating = false ∧ 0 ≤ c.source.convLatency ∧
      cv.latency = c.source.convLatency.toNat ∧ cv.of = true ∧
      cv.misc = false ∧ cv.complex = true := by
  have ready := c.converterReady
  rw [hc] at ready
  obtain ⟨hf, request, hr, hcv⟩ := ready
  have hm := raw_converter_metadata (converterRaw request) cv hcv
  have hl := conversion_request_latency c.source request hr
  exact ⟨hf, by simpa [converterRaw, hl] using hm⟩

section FinalConverter
open Casper.BusConvertFamily

/-- Scalar type and menu codes are broadcast, then interleaved real/imaginary. -/
theorem scalar_descriptor (n : Nat) (x : Int) :
    expandVector n true (.scalar x) = List.replicate (2*n) x := by
  simp only [expandVector, repeatRow, RawArray.scalar, RawArray.row, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.div_one, ↓reduceIte, duplicateRow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ (n := n)]
    simp only [List.flatten_cons, List.cons_append, List.nil_append, List.flatMap_cons,
      ih, List.replicate_succ]

theorem converter_expansion (r : ConversionRequest) (e : ExpandedConfiguration)
    (h : sourceExpand (converterRaw r) = .ok (.populated e))
    (hn : 0 < r.complexLanes) :
    e.rawLanes.length = 2 * r.complexLanes.toNat ∧
    ∀ l ∈ e.rawLanes, l.typeIn = 1 ∧ l.typeOut = 1 ∧
      l.quantization = r.quantization ∧ l.overflow = r.overflow := by
  have hm : groupMaximum (converterRaw r).inputLengths = r.complexLanes.toNat := by
    simp [groupMaximum, RawConfiguration.inputLengths, converterRaw, RawArray.row, RawArray.scalar]
    <;> omega
  unfold sourceExpand at h
  dsimp only at h
  repeat' first | split at h | contradiction | (cases h <;> done)
  rw [hm] at h
  cases h
  constructor
  · simp [ExpandedConfiguration.rawLanes, converterRaw]
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' : i < 2 * r.complexLanes.toNat := by
      simpa [converterRaw] using List.mem_range.mp hi
    have hx (x : Int) : (expandVector r.complexLanes.toNat true (.scalar x))[i]! = x := by
      rw [scalar_descriptor, getElem!_pos _ _ (by simpa using hi'), List.getElem_replicate]
    simp only [converterRaw, beq_self_eq_true, hx, and_self]

/-- Each successfully decoded lane uses the codes from its own descriptor. -/
theorem resolved_lane_modes (ls : List RawLane) (ys : List LaneConfig) (i : Nat)
    (q o : Int) (h : resolveLaneModes true i ls = .ok ys)
    (hs : ∀ l ∈ ls, l.typeIn = 1 ∧ l.typeOut = 1 ∧ l.quantization = q ∧ l.overflow = o) :
    ys.length = ls.length ∧ ∀ y ∈ ys, y.inputArithmetic = .signed ∧
      y.requestedTypeOut = true ∧ decodeQuantization q = some y.quantization ∧
      decodeOverflow o = some y.overflow := by
  induction ls generalizing ys i with
  | nil => simp [resolveLaneModes] at h; subst ys; simp
  | cons l ls ih =>
    obtain ⟨hi, ho, hq, hov⟩ := hs l (by simp)
    simp only [resolveLaneModes, ho, hq, hov, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte, pure, bind, Except.bind, Except.pure] at h
    cases hq' : decodeQuantization q <;>
      simp only [hq'] at h <;>
      try contradiction
    cases ho' : decodeOverflow o <;>
      simp only [ho'] at h <;>
      try contradiction
    cases ht : resolveLaneModes true (i+1) ls with
    | error err =>
      simp [ht] at h
      repeat' first | contradiction | split at h
    | ok tail =>
      simp [ht] at h
      repeat' first | contradiction | split at h
      obtain ⟨hl, hy⟩ := ih tail _ ht (fun x hx => hs x (by simp [hx]))
      cases h
      simp [hl, hi, inputArithmeticOfCode]
      simpa only [hq', ho', Option.some.injEq] using hy

theorem converter_modes (r : ConversionRequest) (cv : Configuration)
    (hn : 0 < r.complexLanes) (hc : (converterRaw r).resolve = .ok (.circuit cv)) :
    cv.lanes.length = 2 * r.complexLanes.toNat ∧
    ∀ l ∈ cv.lanes, l.inputArithmetic = .signed ∧ l.requestedTypeOut = true ∧
      decodeQuantization r.quantization = some l.quantization ∧
      decodeOverflow r.overflow = some l.overflow := by
  unfold RawConfiguration.resolve at hc
  split at hc <;> try cases hc
  rename_i e he
  obtain ⟨hlen, hs⟩ := converter_expansion r e he hn
  unfold admitExpanded at hc
  split at hc <;> try contradiction
  rename_i ls hl
  split at hc <;> try contradiction
  dsimp only at hc
  unfold admitConfiguration at hc
  split at hc <;> try contradiction
  cases hc
  change resolveLanes true e.rawLanes = .ok ls at hl
  unfold resolveLanes at hl
  cases ha : validateInputLanes 0 0 e.rawLanes <;>
    simp only [ha, bind, Except.bind] at hl <;> try contradiction
  have hh := resolved_lane_modes e.rawLanes ls 0 _ _ hl hs
  exact ⟨hh.1.trans hlen, hh.2⟩

end FinalConverter

theorem converter_request_fields (p : Parameters) (r : ConversionRequest)
    (h : conversionRequest p = .ok r) :
    r.complexLanes = 2 * p.nInputs ∧ quantizationCode p.quantization = some r.quantization ∧
      overflowCode p.overflow = some r.overflow := by
  cases hq : quantizationCode p.quantization with
  | none => simp [conversionRequest, hq] at h
  | some q =>
    cases ho : overflowCode p.overflow with
    | none => simp [conversionRequest, hq, ho] at h
    | some o =>
      simp only [conversionRequest, hq, ho, pure, Except.pure] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- All four components per input lane inherit the caller's policies. The
checked signed convert_of domain is a consequence of actual resolution. -/
theorem final_converter_lanes (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) :
    cv.lanes.length = 4 * c.source.nInputs.toNat ∧
    ∀ l ∈ cv.lanes, l.inputArithmetic = .signed ∧ l.requestedTypeOut = true ∧
      BusConvertFamily.ConvertOfLaneValid l ∧
      (quantizationCode c.source.quantization).bind BusConvertFamily.decodeQuantization =
        some l.quantization ∧
      (overflowCode c.source.overflow).bind BusConvertFamily.decodeOverflow = some l.overflow := by
  have hr := c.converterReady
  rw [hc] at hr
  obtain ⟨_, r, hreq, hcv⟩ := hr
  obtain ⟨hn, hq, ho⟩ := converter_request_fields _ _ hreq
  have hp := c.nInputsPositive
  obtain ⟨hcount, hfields⟩ := converter_modes r cv (by omega) hcv
  refine ⟨by omega, ?_⟩
  intro l hl
  obtain ⟨hi, ht, hq', ho'⟩ := hfields l hl
  have henabled := (config_converter_metadata c cv hc).2.2.2.1
  rw [hq, ho]
  exact ⟨hi, ht, ((config_converter_valid c cv hc).2.2 l hl).2 ⟨henabled, ht⟩, hq', ho'⟩

theorem resolved_error_and_round_even (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    (c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (c.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) := by
  obtain ⟨_, _, _, hq, ho⟩ := (final_converter_lanes c cv hc).2 l hl
  constructor
  · rintro (h | h) <;> rw [h] at ho <;> exact (Option.some.inj ho.symm)
  · intro h
    rw [h] at hq
    exact Option.some.inj hq.symm


/-- For each of the actual converter fields the exported flag sees the
signed result after rounding and before the output overflow action. -/
theorem resolved_rounding_flag (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (input : PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) := by
  have hl := (final_converter_lanes c cv hc).2 l (by simp [layout])
  simpa only [hl.1, BusConvertFamily.inputInteger] using
    signed_flag_after_rounding cv (config_converter_valid c cv hc)
      (config_converter_metadata c cv hc).2.2.2.1 input pre l post layout hl.2.1

theorem fixed_converter_exists (c : Config) (hf : c.source.floating = false) :
    ∃ cv, c.converter = some cv := by
  cases hc : c.converter with
  | none =>
      have hn := converter_none_is_floating c hc
      simp [hf] at hn
  | some cv => exact ⟨cv, rfl⟩

theorem fixed_conversion_nonnegative (c : Config) (hf : c.source.floating = false) :
    0 ≤ c.source.convLatency := by
  obtain ⟨cv, hc⟩ := fixed_converter_exists c hf
  exact (config_converter_metadata c cv hc).2.1

theorem config_norm0_metadata (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.norm0 = some cv) :
    cv.latency = 0 ∧ cv.of = false ∧ cv.misc = false ∧ cv.complex = true := by
  have ready := c.normalizationReady
  rw [hc] at ready
  cases h1 : c.norm1 with
  | none => simp [NormalizationsReady, h1] at ready
  | some other =>
      simp only [NormalizationsReady, h1] at ready
      have hr : (normalizationParameters c.source false).resolve = .ok (.circuit cv) := by
        exact ready.2.1
      have hm := raw_converter_metadata (normalizationParameters c.source false) cv hr
      simpa [normalizationParameters] using hm.2

theorem config_norm1_metadata (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.norm1 = some cv) :
    cv.latency = 0 ∧ cv.of = false ∧ cv.misc = false ∧ cv.complex = true := by
  have ready := c.normalizationReady
  rw [hc] at ready
  cases h0 : c.norm0 with
  | none => simp [NormalizationsReady, h0] at ready
  | some other =>
      simp only [NormalizationsReady, h0] at ready
      have hr : (normalizationParameters c.source true).resolve = .ok (.circuit cv) := by
        exact ready.2.2
      have hm := raw_converter_metadata (normalizationParameters c.source true) cv hr
      simpa [normalizationParameters] using hm.2

theorem static_normalizations (c : Config) (h : ¬ Dynamic c.source) :
    c.norm0 = none ∧ c.norm1 = none := by
  have ready := c.normalizationReady
  cases h0 : c.norm0 <;> cases h1 : c.norm1 <;>
    simp_all [NormalizationsReady]

/-- Terminated shift inputs cannot affect either floating or static fixed
normalization. This holds for every selector history, including startup. -/
theorem static_scaling_identity (c : Config) (h : ¬ Dynamic c.source)
    (input : Nat → Input) (words : Nat → Option PackedWord) :
    scaledTrace c input words = words := by
  obtain ⟨h0, h1⟩ := static_normalizations c h
  funext t
  simp [scaledTrace, h0, h1, normalization]

def replaceShift (input : Nat → Input) (shift : Nat → Bool) : Nat → Input :=
  fun t => { input t with shift := shift t }

theorem twiddleFor_shift_history_irrelevance (p : Parameters) (twiddle : TwiddleConfig)
    (data : TwiddleEnvironment twiddle) (input : Nat → Input) (shift : Nat → Bool) :
    executeTwiddleFor p twiddle data (replaceShift input shift) =
      executeTwiddleFor p twiddle data input := by
  cases twiddle with
  | passThrough =>
      funext t
      change executeWireTwiddle p.async 0 (replaceShift input shift) t =
        executeWireTwiddle p.async 0 input t
      rw [wire_twiddle_contract, wire_twiddle_contract]
      unfold wireTwiddleSpecification
      split <;> rfl
  | coeffZero delay =>
      funext t
      change executeWireTwiddle p.async delay (replaceShift input shift) t =
        executeWireTwiddle p.async delay input t
      rw [wire_twiddle_contract, wire_twiddle_contract]
      unfold wireTwiddleSpecification
      split <;> rfl
  | coeffOne delay =>
      funext t
      have hw : executeWireTwiddle p.async delay (replaceShift input shift) t =
          executeWireTwiddle p.async delay input t := by
        rw [wire_twiddle_contract, wire_twiddle_contract]
        unfold wireTwiddleSpecification
        split <;> rfl
      simp only [executeTwiddleFor, fixedCoeffOne, hw]
  | quarterTurn c => rfl
  | stageTwo c => rfl
  | general c => rfl

theorem twiddle_shift_history_irrelevance (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (shift : Nat → Bool) :
    executeTwiddle c data (replaceShift input shift) = executeTwiddle c data input :=
  twiddleFor_shift_history_irrelevance c.source c.twiddle data input shift

theorem static_trace_input_irrelevance (c : Config) (h : ¬ Dynamic c.source)
    (left right : Nat → Input) (twiddle : Nat → TwiddleOutput) :
    traceAfterTwiddle c left twiddle = traceAfterTwiddle c right twiddle := by
  simp only [traceAfterTwiddle, selectedTrace, static_scaling_identity c h]

theorem static_downstream_input_irrelevance (c : Config) (h : ¬ Dynamic c.source)
    (left right : Nat → Input) (twiddle : Nat → TwiddleOutput) :
    executeAfterTwiddle c left twiddle = executeAfterTwiddle c right twiddle := by
  exact congrArg (fun stages : Trace => publicObservation c twiddle stages.data stages.overflow)
    (static_trace_input_irrelevance c h left right twiddle)

theorem static_shift_history_irrelevance (c : Config) (h : ¬ Dynamic c.source)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → Input) (shift : Nat → Bool) :
    execute c data (replaceShift input shift) = execute c data input := by
  unfold execute
  rw [twiddle_shift_history_irrelevance]
  exact static_downstream_input_irrelevance c h _ _ _

theorem floating_shift_history_irrelevance (c : Config) (hf : c.source.floating = true)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → Input) (shift : Nat → Bool) :
    execute c data (replaceShift input shift) = execute c data input :=
  static_shift_history_irrelevance c (by simp [Dynamic, hf]) data input shift

open Casper.BusAddsubFamily in
theorem child_makeLanes_latency_nonnegative (p : Casper.BusAddsubFamily.Params)
    (n : Casper.BusAddsubFamily.Normalized) (a b : List Casper.BusAddsubFamily.Field)
    (remaining start : Nat) (previous : Casper.BusAddsubFamily.SwitchState)
    (lanes : List Casper.BusAddsubFamily.Lane)
    (h : Casper.BusAddsubFamily.makeLanes p n a b (remaining + 1) start previous = .ok lanes) :
    0 ≤ p.latency := by
  unfold makeLanes at h
  dsimp only at h
  cases hq : n.quantizations.values[start]? <;>
    simp only [hq, bind, pure, Except.bind, Except.pure] at h <;> try contradiction
  rename_i q
  generalize hsw : selectSwitches previous (n.outTypes.values.getD start 0) q
    (n.overflows.values.getD start 0) (n.operations.values.getD start 0) = sw at h
  cases hsub : sw.subtract <;>
    simp only [hsub] at h <;> try contradiction
  cases hsigned : sw.signed <;>
    simp only [hsigned] at h <;> try contradiction
  cases hnearest : sw.nearestAway <;>
    simp only [hnearest] at h <;> try contradiction
  cases hoverflow : sw.overflow <;>
    simp only [hoverflow] at h <;> try contradiction
  have hi : ¬ (p.implementation ≠ "behavioral HDL" ∧
      p.implementation ≠ "fabric core" ∧ p.implementation ≠ "DSP48 core") := by
    intro hbad
    simp only [ite_eq_left hbad] at h <;> contradiction
  simp only [ite_eq_right hi] at h
  have hn : ¬ p.latency < 0 := by
    intro hbad
    simp only [ite_eq_left hbad] at h <;> contradiction
  omega

open Casper.BusAddsubFamily in
theorem child_generate_latency_nonnegative (p : Casper.BusAddsubFamily.Params)
    (n : Casper.BusAddsubFamily.Normalized) (c : Casper.BusAddsubFamily.Config)
    (hn : 0 < n.count) (h : Casper.BusAddsubFamily.generate p n = .ok c) :
    0 ≤ p.latency := by
  unfold generate at h
  dsimp only at h
  split at h <;>
    (try simp only [bind, pure, Except.bind, Except.pure] at h) <;>
    try contradiction
  cases ha : childFields "a" n.aWidths n.aPoints n.aTypes <;>
    simp only [ha] at h <;> try contradiction
  rename_i a
  cases hb : childFields "b" n.bWidths n.bPoints n.bTypes <;>
    simp only [hb] at h <;> try contradiction
  rename_i b
  cases hl : makeLanes p n a b n.count 0 {} <;>
    simp only [hl] at h <;> try contradiction
  rename_i lanes
  have hcount : n.count = (n.count - 1) + 1 := by omega
  rw [hcount] at hl
  exact child_makeLanes_latency_nonnegative p n a b (n.count - 1) 0 {} lanes hl

theorem child_resolve_latency_nonnegative (p : BusAddsubFamily.Params)
    (c : BusAddsubFamily.Config) (h : BusAddsubFamily.resolveConfig p = .generated c) :
    0 ≤ p.latency := by
  obtain ⟨n, _, hg⟩ := BusAddsubFamily.resolveConfig_generated p c h
  have hlen := (BusAddsubFamily.generate_success _ _ _ hg).2
  have hn := BusAddsubFamily.generated_lanes_nonempty p c h
  have hcount : 0 < n.count := by omega
  have hl := child_generate_latency_nonnegative (BusAddsubFamily.floatSetup p) n c hcount hg
  simpa only [(child_float_setup_metadata p).1] using hl

theorem config_add_latency_nonnegative (c : Config) :
    0 ≤ effectiveAddLatency c.source :=
  child_resolve_latency_nonnegative (adderParameters c.source false) c.plus c.plusReady

theorem add_pipeline_nonnegative (p : Parameters) : 0 ≤ addPipeline p := by
  unfold addPipeline
  split <;> omega

theorem mux_latency_nonnegative (p : Parameters) : 0 ≤ muxLatency p := by
  unfold muxLatency
  split <;> omega

theorem adder_cycles_source (c : Config) :
    (adderCycles c : Int) = effectiveAddLatency c.source + 2 * addPipeline c.source := by
  rcases config_plus_metadata c with ⟨hl, hp, _⟩
  have ha := config_add_latency_nonnegative c
  have hq := add_pipeline_nonnegative c.source
  unfold adderCycles
  rw [hl, hp]
  omega

theorem conversion_cycles_source (c : Config) :
    (conversionCycles c : Int) = if c.source.floating then 0 else c.source.convLatency := by
  cases hc : c.converter with
  | none =>
      have hf := converter_none_is_floating c hc
      simp [conversionCycles, hc, hf]
  | some cv =>
      rcases config_converter_metadata c cv hc with ⟨hf, hn, hl, _⟩
      simp only [conversionCycles, hc, hf, Bool.false_eq_true, ↓reduceIte]
      rw [hl]
      omega

theorem mux_cycles_source (c : Config) :
    (muxCycles c : Int) = if c.source.floating then 0 else muxLatency c.source := by
  have hn := mux_latency_nonnegative c.source
  cases hf : c.source.floating
  · simp only [muxCycles, hf, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp [muxCycles, hf]

/-- Exact signed source expression for the actual downstream data registers. -/
theorem data_tail_cycles_source (c : Config) :
    (dataTailCycles c : Int) = tailDataLatency c.source := by
  have ha := adder_cycles_source c
  have hm := mux_cycles_source c
  have hc := conversion_cycles_source c
  unfold dataTailCycles tailDataLatency
  cases hf : c.source.floating <;> simp only [hf, Bool.false_eq_true,
    ↓reduceIte] at * <;> omega

theorem control_tail_cycles_source (c : Config) :
    (controlTailCycles c : Int) = tailControlLatency c.source := by
  have h := c.sideLatencyNonnegative
  unfold controlTailCycles
  omega

/-- The real adder registers, mux and final conversion have exactly the same
total latency as the independently configured sync and validity delays. -/
theorem data_control_alignment (c : Config) :
    dataTailCycles c = controlTailCycles c := by
  have hd := data_tail_cycles_source c
  have hc := control_tail_cycles_source c
  rw [pipeline_alignment] at hd
  omega

theorem fixed_banks_counted (c : Config) (hf : c.source.floating = false) :
    (controlTailCycles c : Int) = effectiveAddLatency c.source +
      2 * max 0 c.source.addPipeLatency + muxLatency c.source + c.source.convLatency ∧
    controlTailCycles c = dataTailCycles c := by
  refine ⟨?_, (data_control_alignment c).symm⟩
  rw [control_tail_cycles_source]
  simp only [tailControlLatency, hf, Bool.false_eq_true, ↓reduceIte]
  omega

/-- The delay before the fan and the fan itself share exactly the available
time. This includes zero-latency adders and the bypassed twiddle. -/
theorem selector_clock (c : Config) (data : TwiddleEnvironment c.twiddle) :
    selectCycles c = twiddleLatency c data + adderCycles c := by
  rw [select_cycles_exact, select_latency_exact c data]
  obtain ⟨hl, hp, _⟩ := config_plus_metadata c
  unfold adderCycles
  rw [hl, hp]
  unfold addPipeline
  split <;> omega

theorem selector_delivery (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    shiftSelect c input (event + twiddleLatency c data + adderCycles c) =
      (input event).shift := by
  unfold shiftSelect
  rw [Nat.add_assoc, ← selector_clock c data, pipeline_delivery]

/-- A single event identifies both data contributors and both marker values.
The theorem holds even for an invalid sample, with no enable assumption. -/
theorem aligned_event_delivery (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    let t := event + twiddleLatency c data + dataTailCycles c
    contributors c (executeTwiddle c data input) t =
      some ⟨event + twiddleLatency c data, some event, some event, some event⟩ ∧
    (execute c data input t).sync = some (input event).sync ∧
    (execute c data input t).valid =
      (if c.source.async then some (some (input event).enable) else none) := by
  refine ⟨no_event_loss c data input event, ?_⟩
  obtain ⟨hs, hv⟩ := sideband_delivery c input (executeTwiddle c data input)
    (event + twiddleLatency c data)
  obtain ⟨h₁, h₂⟩ := twiddle_delivery_sidebands c data input event
  rw [← data_control_alignment, h₁] at hs
  rw [← data_control_alignment, h₂] at hv
  exact ⟨hs, by cases ha : c.source.async <;> simpa [execute, ha] using hv⟩

/-- The sampled shift is the original event's shift. All values and control
observations refer to one physical delivery clock. -/
theorem aligned_sample_delivery (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    let tw := executeTwiddle c data input (event + twiddleLatency c data)
    let y := execute c data input (event + twiddleLatency c data + dataTailCycles c)
    ∃ result, SampleContract c (input event).shift tw.a tw.b result ∧
      y.plus = splitPlus (publicBusWidth c) result.data ∧
      y.minus = splitMinus (publicBusWidth c) result.data ∧
      y.sync = some (input event).sync ∧
      y.valid = (if c.source.async then some (some (input event).enable) else none) := by
  obtain ⟨result, sample, hp, hm⟩ := data_delivery c data input event
  rw [← pipeline_contract] at sample
  change SampleContract c (shiftSelect c input _) _ _ _ at sample
  rw [selector_delivery] at sample
  exact ⟨result, sample, hp, hm, (aligned_event_delivery c data input event).2⟩

theorem floating_pipeline_alignment (c : Config) (hf : c.source.floating = true) :
    dataTailCycles c = controlTailCycles c := by
  have hd := data_tail_cycles_source c
  have hc := control_tail_cycles_source c
  have ha := floating_timing_aligned c.source hf
  omega

theorem fixed_detector_delivery_latency (c : Config) (hf : c.source.floating = false) :
    tailFlagLatency c.source = some ((dataTailCycles c + 1 : Nat) : Int) := by
  rw [tailFlagLatency, hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← data_tail_cycles_source]
  simp

/-- Explicit contents of every register in the parent's ordinary delay banks.
Register zero receives the newest sample; all updates are simultaneous. -/
def registerState {α : Type} (depth : Nat) (input : Nat → α) (initial : α)
    (time : Nat) : Fin depth → α :=
  fun index => pipeline (index.val + 1) input initial time

theorem register_state_initial {α : Type} (depth : Nat) (input : Nat → α)
    (initial : α) (index : Fin depth) : registerState depth input initial 0 index = initial := rfl

theorem register_state_newest {α : Type} (depth : Nat) (input : Nat → α)
    (initial : α) (time : Nat) :
    registerState (depth + 1) input initial (time + 1) ⟨0, by omega⟩ = input time := rfl

theorem register_state_shift {α : Type} (depth : Nat) (input : Nat → α)
    (initial : α) (time : Nat) (index : Fin depth) :
    registerState (depth + 1) input initial (time + 1) ⟨index.val + 1, by omega⟩ =
      registerState (depth + 1) input initial time ⟨index.val, by omega⟩ := rfl

theorem register_state_clock {α : Type} (depth : Nat) (input : Nat → α)
    (initial : α) (time : Nat) (index : Fin depth) :
    registerState depth input initial time index =
      if index.val + 1 ≤ time then input (time - (index.val + 1)) else initial :=
  pipeline_contract (index.val + 1) input initial time

theorem register_state_output {α : Type} (depth : Nat) (input : Nat → α)
    (initial : α) (time : Nat) :
    registerState (depth + 1) input initial time ⟨depth, by omega⟩ =
      pipeline (depth + 1) input initial time := rfl

def shiftRegisterState (c : Config) (input : Nat → Input) (time : Nat) :
    Fin (selectCycles c) → Bool :=
  registerState (selectCycles c) (fun t => (input t).shift) false time

def muxRegisterState (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (time : Nat) : Fin (muxCycles c) → Option PackedWord :=
  registerState (muxCycles c) (traceAfterTwiddle c input twiddle).scaled
    (normalizationFill c) time

def conversionRegisterState (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (time : Nat) : Fin (conversionCycles c) → Option PackedWord :=
  registerState (conversionCycles c)
    (fun t => ((traceAfterTwiddle c input twiddle).converted t).data) (conversionFill c) time

def syncRegisterState (c : Config) (twiddle : Nat → TwiddleOutput) (time : Nat) :
    Fin (controlTailCycles c) → Option Bool :=
  registerState (controlTailCycles c) (fun t => (twiddle t).sync) (some false) time


/-! The general route carries an executable coefficient resolver. Invert that
resolver before using a mode-specific law. In particular, a raw oscillator
record with an unrelated output format or an unsuccessful preflight cannot
satisfy the following equations for the selected child. -/
section CoefficientResolution

open CoeffGenFamily

theorem explicit_lookup_ne_oscillator (p : CoeffGenFamily.Parameters) (a : Analysis)
    (bits : Nat) (multiple : Option Int) (plan : Option StoragePlan) (o : OscConfig) :
    resolveExplicitLookup p a bits multiple plan ≠ .ready (.oscillator o) := by
  intro h
  unfold resolveExplicitLookup at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

theorem lookup_ne_oscillator (p : CoeffGenFamily.Parameters) (a : Analysis)
    (bits : Nat) (multiple : Int) (o : OscConfig) :
    resolveLookup p a bits multiple ≠ .ready (.oscillator o) := by
  intro h
  unfold resolveLookup at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · exact explicit_lookup_ne_oscillator _ _ _ _ _ _ h
    · split at h <;> cases h

theorem oscillator_resolution (p : CoeffGenFamily.Parameters) (o : OscConfig)
    (h : CoeffGenFamily.resolve p = .ready (.oscillator o)) :
    let bits := Nat.log2 p.coeffs.length
    let a := analyze p
    (∃ timing, checkOscillatorFeasibility p bits = .feasible timing ∧
      o.pipelineDelayBits = timing.wclBits ∧
      o.childParameters = oscillatorParameters p a bits (a.multipleBits.getD 0) timing.wclBits) ∧
    o.outputFormat = selectedFormat p ∧ o.outputWidth = (effectiveWidth p).toNat ∧
    o.extraConvertLatency = (if p.floating then p.convLatency.toNat else 0) ∧
    o.stepPeriod = p.stepPeriod.toNat ∧ o.analysis = a := by
  unfold CoeffGenFamily.resolve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h
        · unfold resolveDynamic at h
          split at h
          · cases h
          · dsimp only at h
            split at h
            · exact (explicit_lookup_ne_oscillator _ _ _ _ _ _ h).elim
            · split at h
              · cases h
              · split at h
                · split at h
                  · cases h
                  · cases h
                  · rename_i timing htiming
                    unfold resolveOscillator at h
                    split at h
                    · cases h
                    · dsimp only at h
                      split at h
                      · cases h
                        exact ⟨⟨timing, htiming, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
                      · cases h
                  · exact (lookup_ne_oscillator _ _ _ _ _ h).elim
                · exact (lookup_ne_oscillator _ _ _ _ _ h).elim

theorem singleton_resolution (g : TwiddleGeneralFamily.Config)
    (hs : g.source.coeffs.length = 1) :
    let p := g.coefficient.source
    ∃ s, g.coefficient = .constant s ∧
      s.format = selectedFormat p ∧ s.width = (effectiveWidth p).toNat ∧
      s.wideSplit = (!p.floating && decide (53 < effectiveWidth p)) ∧
      (p.floating = false → s.width ≤ 64) := by
  have hr := g.coefficientReady
  have hl : (TwiddleGeneralFamily.coefficientParameters g.source g.rounding).coeffs.length = 1 := hs
  dsimp only
  rw [TwiddleGeneralFamily.coefficient_source_preserved]
  unfold CoeffGenFamily.resolve at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr
      · dsimp only at hr
        split at hr
        · cases hr
        · split at hr
          · cases hr
          · split at hr
            · cases hr
            · rename_i hbound
              refine ⟨_, (CoeffGenFamily.Resolution.ready.inj hr).symm, rfl, rfl, rfl, ?_⟩
              intro hf
              simp only [hf, Bool.not_false, true_and] at hbound
              dsimp only
              omega

end CoefficientResolution

/-- The generated final converter uses legal popup labels for every physical
lane. Normalization recovers exactly the vendor quantizer and overflow modes. -/
theorem delegated_converter_popups (c : Config) (v : BusConvertFamily.Configuration)
    (hv : c.converter = some v) :
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow) := by
  refine ⟨(config_converter_metadata c v hv).2.2.2.1, ?_⟩
  intro lane _
  have h := BusConvertFamily.convertOf_sent_labels_in_popups lane.quantization lane.overflow
  exact ⟨h.1, h.2, BusConvertFamily.convertOf_normalized_labels_match_vendor _ _⟩

section StageTwoDelegation

open TwiddleStage2

theorem delegated_stage_source (c : Config) (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) : s.raw = stageTwoParameters c.source := by
  have h := c.twiddleReady
  rw [hs] at h
  exact stage_resolve_source _ s h.2

/-- Both permutations and the intervening negation read the same floating
component width. The expansion splits at precisely one half-bus. -/
theorem delegated_stage_widths (c : Config) (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (hf : c.source.floating = true) :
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
        ("outputArithmeticType", .scalar 0)] := by
  have h := delegated_stage_source c s hs
  have hw : outputComponentWidth c.source = effectiveExp s.raw + effectiveFrac s.raw := by
    rw [h]
    by_cases ht : c.source.floatSelection = 2 <;>
      simp [outputComponentWidth, hf, stageTwoParameters, effectiveExp, effectiveFrac,
        selectedFloatType, selectedExpWidth, selectedFracWidth, ht]
  dsimp only
  rw [hw]
  exact floating_packed_fields s (by rw [h]; exact hf)

/-- The original mask delay reaches both the negate request and the actual
delivery clock, including floating stage two. -/
theorem delegated_stage_delay (c : Config) (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (input : Nat → Input) (t : Nat) :
    (s.total : Int) = c.source.bramLatency +
      (c.source.multLatency + c.source.convLatency + effectiveAddLatency c.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + c.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t := by
  obtain ⟨ht, hn, he⟩ := conversion_clock_contract s (stageHistory s input) t
  have h := delegated_stage_source c s hs
  rw [h] at ht hn
  rw [h]
  exact ⟨ht, hn, he⟩

end StageTwoDelegation

section GeneralDelegation

open TwiddleGeneralFamily

theorem delegated_general_source (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) : g.source = generalParameters c.source := by
  have h := c.twiddleReady
  rw [hg] at h
  exact general_resolve_source _ g h.2

theorem delegated_multiplier_source (g : TwiddleGeneralFamily.Config) :
    g.multiplier.parameters = multiplierParameters g.source g.rounding g.overflowCode := by
  obtain ⟨_, _, _, _, _, _, _, _, _, he⟩ := multiplier_resolve_fields _ _ g.multiplierReady
  rw [he]

/-- The repaired pre/post splitters use the parent floating width and preserve
the actual enable, sync and payload in the packed carrier. -/
theorem delegated_general_widths (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true) (u : Input) :
    let x := generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (outputBusWidth c.source).toNat ∧
    (preSplit g.source).widths = .row [outputBusWidth c.source,
      outputBusWidth c.source + 1 + if c.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, outputBusWidth c.source] ++ if c.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (c.source.async = true → unpackEnable side = u.enable) := by
  have h := delegated_general_source c g hg
  have hp : g.source.async = c.source.async := by rw [h]; rfl
  have hw : packedWidth g.source = outputBusWidth c.source := by
    rw [h]
    by_cases ht : c.source.floatSelection = 2 <;>
      simp [outputBusWidth, outputComponentWidth, packedWidth, componentWidth,
        generalParameters, hf, TwiddleGeneralFamily.selectedExpWidth,
        TwiddleGeneralFamily.selectedFracWidth, selectedExpWidth, selectedFracWidth, selectedFloatType, ht]
  dsimp only
  refine ⟨by rw [TwiddleGeneralFamily.Parameters.dataWidth, hw],
    by rw [preSplit, hw, hp], by rw [postSplit, hw, hp], ?_⟩
  rw [← hp]
  exact packedInput_roundtrip g.source (generalInputs (fun _ => u) 0)

/-- Either spelling sets code two on the selected child. A floating multiplier
uses that code directly. Fixed arithmetic forwards it to the final quantizer. -/
theorem delegated_general_error (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g)
    (he : c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error") :
    g.overflowCode = 2 ∧
    (c.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (c.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) := by
  have hs := delegated_general_source c g hg
  have hcode := g.overflowAssigned
  have hl : g.source.overflow = "Error" := by
    rw [hs]
    change childOverflow c.source.overflow = _
    rcases he with he | he <;> rw [he] <;> rfl
  rw [hl, error_overflow_decoded.1] at hcode
  have ho := (Option.some.inj hcode).symm
  refine ⟨ho, ?_, ?_⟩
  · intro hf
    rw [delegated_multiplier_source, ho, hs]
    simp [multiplierParameters, redrawMultiplierParameters, generalParameters, hf]
  · intro hf
    have hh := converter_presence g
    rw [hs] at hh
    cases hv : g.converter with
    | none => simp [hv, generalParameters, hf] at hh
    | some v => exact ⟨v, rfl, by rw [← ho]; exact converter_is_validated g v hv⟩

/-- The actual floating CC multiplier receives the even token at every lane. -/
theorem delegated_even_selector (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true)
    (hq : c.source.quantization = "Round  (unbiased: Even Values)") :
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < c.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization c.source.nInputs.toNat).linear i) =
          some .roundEven := by
  have hs := delegated_general_source c g hg
  have hr := g.roundingAssigned
  have hc : g.source.quantization = c.source.quantization := by rw [hs]; rfl
  rw [hc, hq] at hr
  have he : g.rounding = .nearestEven := (Option.some.inj
    (show some FeedbackOsc.Rounding.nearestEven = some g.rounding from hr)).symm
  have h : g.multiplier.parameters.quantization = .scalar 2 := by
    rw [delegated_multiplier_source, he]
    exact floating_even_selector_forwarded _ _ (by rw [hs]; exact hf)
  refine ⟨h, ?_⟩
  intro i hi
  rw [h]
  simp [BusMultFamily.fpCmultLabels, BusMultFamily.Matrix.scalar, BusMultFamily.Matrix.row,
    BusMultFamily.Matrix.isVector, BusMultFamily.Matrix.linear, List.getD, Nat.mod_one, hi,
    BusMultFamily.quantToken]

/-- Both generated post-multiplier delays share the requested positive depth.
The exact latency law covers zero and negative requests as well. -/
theorem delegated_post_pipeline (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) :
    (postPipelineLatency g.source : Int) = max 0 c.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = c.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < c.source.addPipeLatency →
      wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) := by
  have hs := delegated_general_source c g hg
  have hp : g.source.addPipeLatency = c.source.addPipeLatency := by rw [hs]; rfl
  rw [← hp]
  exact ⟨post_pipeline_latency_exact _, (multiplier_pipeline_alignment g).1,
    (multiplier_pipeline_alignment g).2, fun h => general_post_pipeline_wiring g (by
      unfold postPipelineLatency
      omega)⟩

/-- Reuse overwrites the previous multiplier parameters, including both vector
counts and both pipeline fields, with those of the actual fixed drawing. -/
theorem delegated_redraw (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (old : BusMultFamily.Params) :
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source := by
  rw [delegated_multiplier_source]
  exact ⟨redraw_overwrites_all_child_parameters _ _ _ _,
    fixed_redraw_resets_floating _ _ _ _ (by rw [delegated_general_source c g hg]; exact hf)⟩

/-- Compare a legal general singleton directly with the delay requested from
both optimized fixed children at the same settings. Nonnegative multiplier,
adder and conversion latencies follow from the selected arithmetic children. -/
theorem delegated_singleton_latency (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData) :
    (totalDataLatency g data : Int) = coefficientZeroDelay c.source ∧
    (totalDataLatency g data : Int) = (negateReal c.source).cspLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay := by
  have hs := delegated_general_source c g hg
  have hgf : g.source.floating = false := by rw [hs]; exact hf
  have hgl : g.source.coeffs.length = 1 := by rw [hs]; exact hl
  obtain ⟨ht, hside⟩ := fixed_singleton_latency_exact g data hgf hgl
  obtain ⟨hm, ha, _⟩ := multiplier_resolve_fields _ _ g.multiplierReady
  have hm' : ¬ g.source.multLatency < 0 := hm
  have ha' : ¬ g.source.addLatency < 0 := ha rfl
  have hc : 0 ≤ g.source.convLatency := by
    have hp := converter_presence g
    cases hv : g.converter with
    | none => simp [hv, hgf] at hp
    | some v => exact (converter_resolved_latency _ _ (converter_is_validated _ _ hv)).2
  have hx : (effectiveMultPipeLatency g.source).toNat =
      (if !g.source.useHdl && g.source.useEmbedded then (max 0 g.source.multPipeLatency).toNat
       else 0) := by
    cases hh : g.source.useHdl <;> cases he : g.source.useEmbedded <;>
      simp [effectiveMultPipeLatency, pipelineMultEnabled, multiplierImplementation, hgf, hh, he] <;>
      split <;> omega
  have h : (totalDataLatency g data : Int) = coefficientZeroDelay c.source := by
    rw [ht, hx, optimized_fixed_latency _ hf]
    rw [hs] at hm' ha' hc ⊢
    simp only [generalParameters] at hm' ha' hc ⊢
    by_cases hb : (!c.source.useHdl && c.source.useEmbedded) = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨h, h, hside⟩

/-- The coefficient child in the resolved butterfly retains the exact
coefficient list, precision, controls, bounds and timing sent by the parent. -/
theorem delegated_coefficient_source (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) :
    g.coefficient.source = coefficientParameters (generalParameters c.source) g.rounding := by
  rw [coefficient_source_preserved, delegated_general_source c g hg]

/-- The initial dyadic phase and residual quadrant phase survive composition
with both child adapters. -/
theorem delegated_phase (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (bits : Nat) (multiple : Int) (pipe : Nat) :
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
      CoeffGenFamily.phaseFormatSpecifier = "%.17g" := by
  rw [delegated_coefficient_source c g hg]
  exact ⟨rfl, rfl, rfl, rfl, rfl, CoeffGenFamily.phase_formatting_full_precision⟩

/-- Progression recognition includes the last adjacent difference. -/
theorem delegated_progression (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) :
    (CoeffGenFamily.analyze g.coefficient.source).inOrder = true ↔
      2 < c.source.coeffs.length ∧
      ∀ i, i + 2 < c.source.coeffs.length →
        CoeffGenFamily.coefficientAt c.source.coeffs (i+2) -
          CoeffGenFamily.coefficientAt c.source.coeffs (i+1) =
        CoeffGenFamily.coefficientAt c.source.coeffs (i+1) -
          CoeffGenFamily.coefficientAt c.source.coeffs i := by
  rw [delegated_coefficient_source c g hg]
  change (decide (2 < c.source.coeffs.length) && CoeffGenFamily.sourceInOrder c.source.coeffs) =
    true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, CoeffGenFamily.source_in_order_iff_all_adjacent_diffs]

/-- When this butterfly uses a cosin lookup, recover the actual storage plan
and the exact BRAM count following sharing, including non-decimated tables. -/
theorem delegated_shared_memory (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters c.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) := by
  have hs := delegated_coefficient_source c g hg
  rw [hl] at hs
  change l.source = _ at hs
  have hm := l.modeSource
  rw [hmode] at hm
  obtain ⟨mb, hmb, hp, hraw⟩ := hm
  refine ⟨⟨mb, hmb, by rw [← hs]; exact hp, hraw⟩, ?_⟩
  rw [hp]
  exact CoeffGenFamily.sharing_updates_n_brams _ _ _ _

/-- Both packed storage paths preserve every input bit. The oscillator proof
uses the effective child licensed by its actual resolver. -/
theorem delegated_wide_rom (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) :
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
  ⟨delegated_coefficient_source c g hg, fun o _ => FeedbackOsc.physical_table_exact _ _ o.childReady,
    fun _ _ _ _ child _ _ => Blocks.CosinFamily.packed_rom_exact child⟩

/-- Successful oscillator selection requires a feasible timing choice, a
successfully resolved child, and a strictly positive reference-address slice. -/
theorem delegated_oscillator_feasible (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o) :
    let p := coefficientParameters (generalParameters c.source) g.rounding
    let bits := Nat.log2 c.source.coeffs.length
    let a := CoeffGenFamily.analyze p
    (∃ timing, CoeffGenFamily.checkOscillatorFeasibility p bits = .feasible timing ∧
      o.pipelineDelayBits = timing.wclBits ∧
      o.childParameters = CoeffGenFamily.oscillatorParameters p a bits
        (a.multipleBits.getD 0) timing.wclBits) ∧
    FeedbackOsc.resolveConfig o.childParameters = .ready o.child ∧
    0 < o.childParameters.phaseStepsBits -
      ((o.child.timing.wclBits : Int) + FeedbackOsc.clampedReferences o.childParameters) := by
  have hr := g.coefficientReady
  rw [ho, delegated_general_source c g hg] at hr
  exact ⟨(oscillator_resolution _ _ hr).1, o.childReady,
    FeedbackOsc.ready_choice_slice_positive _ _ o.childReady⟩

/-- Conversion acts on both signed components before packing. The same
original event appears in the coefficient origins and delayed misc carrier. -/
theorem delegated_oscillator_format (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o) (hf : c.source.floating = true)
    (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) (t : Nat) :
    let p := g.coefficient.source
    let u := generalInputs input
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
      w.realBits = encode raw.re ∧ w.imaginaryBits = encode raw.im := by
  have hsrc := delegated_general_source c g hg
  have hgf : g.source.floating = true := by rw [hsrc]; exact hf
  have hr := g.coefficientReady
  rw [ho] at hr
  obtain ⟨_, hfmt, hw, hd, _⟩ := oscillator_resolution _ _ hr
  have hne : o.outputFormat ≠ .fixed := by
    rw [hfmt]
    simp [CoeffGenFamily.selectedFormat, coefficientParameters, Blocks.CosinFamily.selectFormat, hgf]
    split <;> decide
  have hconv : o.extraConvertLatency = c.source.convLatency.toNat := by
    rw [hd, hsrc]
    simp [coefficientParameters, generalParameters, hf]
  have hmis := (coefficient_delivery g data (generalInputs input) t).choose_spec.2
  refine ⟨hconv, hmis, ?_⟩
  dsimp only
  rw [coefficient_source_preserved, ← hfmt, ← hw]
  simp only [coefficientTrace, coefficientLatency, ho]
  exact CoeffGenFamily.floating_oscillator_converts_output o data g.source.miscWidth
    (coefficientInput g.source (generalInputs input)) t hne

/-- The StepPeriod counter is bypassed at zero, otherwise the actual counter
receives the implementation, reset, enable and width assignments. -/
theorem delegated_period_counter (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o) :
    o.stepPeriod = c.source.stepPeriod.toNat ∧
    (o.stepPeriod = 0 → oscillatorPeriodCounter o = none ∧
      ("en/1", "feedback_osc/2") ∈ CoeffGenFamily.generatedWires g.coefficient) ∧
    (o.stepPeriod ≠ 0 → ∃ block, oscillatorPeriodCounter o = some block ∧
      (block.name, block.source) ∈ CoeffGenFamily.generatedNodes g.coefficient ∧
      CoeffGenFamily.getParamStr block.params "implementation" = some "Fabric" ∧
      CoeffGenFamily.getParamStr block.params "n_bits" = some (toString o.stepPeriod) ∧
      CoeffGenFamily.getParamStr block.params "rst" = some "on" ∧
      CoeffGenFamily.getParamStr block.params "en" = some (if o.source.async then "on" else "off") ∧
      ("rst/1", "counter/1") ∈ CoeffGenFamily.generatedWires g.coefficient ∧
      (o.source.async = true → ("en/1", "counter/2") ∈ CoeffGenFamily.generatedWires g.coefficient)) := by
  have hr := g.coefficientReady
  rw [ho, delegated_general_source c g hg] at hr
  rw [ho]
  exact ⟨(oscillator_resolution _ _ hr).2.2.2.2.1, coefficient_period_counter_bypassed o,
    coefficient_period_counter_configured o⟩

/-- A floating constant takes its format from the selected parent. The public
coefficient trace carries the two already-resolved floating code words. -/
theorem delegated_singleton_format (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    ∃ s w, g.coefficient = .constant s ∧
      (coefficientTrace g data (generalInputs input) t).coefficient = some w ∧
      w.format = Blocks.CosinFamily.selectFormat true c.source.floatSelection ∧
      w.binaryPoint = 0 ∧ w.componentWidth = (outputComponentWidth c.source).toNat ∧
      w.realBits = (data.staticWords s).1.val ∧ w.imaginaryBits = (data.staticWords s).2.val := by
  have hs := delegated_general_source c g hg
  obtain ⟨s, h, hfmt, hw, _⟩ := singleton_resolution g (by rw [hs]; exact hl)
  rw [delegated_coefficient_source c g hg] at hfmt hw
  have hsel : s.format = Blocks.CosinFamily.selectFormat true c.source.floatSelection := by
    rw [hfmt]
    by_cases ht : c.source.floatSelection = 2 <;>
      simp [CoeffGenFamily.selectedFormat, coefficientParameters, generalParameters,
        Blocks.CosinFamily.selectFormat, TwiddleGeneralFamily.selectedFloatType,
        selectedFloatType, hf, ht]
  have hwidth : s.width = (outputComponentWidth c.source).toNat := by
    rw [hw]
    by_cases ht : c.source.floatSelection = 2 <;>
      simp [CoeffGenFamily.effectiveWidth, coefficientParameters, generalParameters, hf, ht,
        outputComponentWidth, TwiddleGeneralFamily.selectedFloatType,
        TwiddleGeneralFamily.selectedExpWidth, TwiddleGeneralFamily.selectedFracWidth,
        selectedFloatType, selectedExpWidth, selectedFracWidth]
  have hne : s.format ≠ .fixed := by
    rw [hsel]
    simp [Blocks.CosinFamily.selectFormat]
    split <;> decide
  obtain ⟨w, hout, hfmt', hbp, hw', hreal, himag⟩ :=
    coefficient_singleton_floating_format s data g.source.miscWidth
      (coefficientInput g.source (generalInputs input)) t hne
  refine ⟨s, w, h, ?_, hfmt'.trans hsel, hbp, hw'.trans hwidth, hreal, himag⟩
  rw [coefficientTrace, h]
  exact hout

/-- Narrow fixed words reach the trace unchanged. Above 53 bits both
real and imaginary codes round-trip the generated 32-bit split/concat. -/
theorem delegated_singleton_bits (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (hl : c.source.coeffs.length = 1) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) :
    ∃ s w, g.coefficient = .constant s ∧
      (coefficientTrace g data (generalInputs input) t).coefficient = some w ∧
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
          parts.2 < CoeffGenFamily.modulus 32) := by
  have hs := delegated_general_source c g hg
  obtain ⟨s, h, _, hw, hsplit, hmax⟩ := singleton_resolution g (by rw [hs]; exact hl)
  rw [delegated_coefficient_source c g hg] at hw hsplit hmax
  have hw' : s.width = c.source.coeffBitWidth.toNat := by
    simpa [CoeffGenFamily.effectiveWidth, coefficientParameters, generalParameters, hf] using hw
  have hs' : s.wideSplit = decide (53 < s.width) := by
    rw [hw']
    simp [hsplit, CoeffGenFamily.effectiveWidth, coefficientParameters, generalParameters, hf]
  have hmax' : s.width ≤ 64 := hmax hf
  refine ⟨s, ⟨(data.staticWords s).1.val, (data.staticWords s).2.val, s.width,
      if s.format = .fixed then (s.width : Int) - 1 else 0, s.format, none, none⟩, h, ?_, ?_⟩
  · rw [coefficientTrace, h]
    rfl
  · refine ⟨hw', hmax', rfl, rfl, hs', ?_⟩
    intro hwide
    obtain ⟨_, _, _, _, _, _, h1, h2, _, h3, h4, _⟩ :=
      (CoeffGenFamily.generatedGraph_constant_complete s).2.2.2.1 hwide
    rw [h]
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro code hcode
    have hgt : 53 < s.width := of_decide_eq_true (hs'.symm.trans hwide)
    apply coefficient_singleton_split_exact s.width code (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl
    · exact (data.staticWords s).1.isLt
    · exact (data.staticWords s).2.isLt

/-- Floating [1] bypasses arithmetic. Its lane splitter uses sign, payload
and imaginary fields at the selected floating width. It still decodes Error
and drives every generated public port through the bitwise rotation graph. -/
theorem delegated_quarter_turn (c : Config) (q : QuarterTurnConfig)
    (hq : c.twiddle = .quarterTurn q) :
    let w := outputComponentWidth c.source
    c.source.floating = true ∧ c.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate c.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q) := by
  have hr := c.twiddleReady
  rw [hq] at hr
  have hs := quarter_resolve_source _ q hr.2
  have hf := q.floating
  have hl := q.singleton
  rw [hs] at hf hl
  change c.source.floating = true at hf
  refine ⟨hf, hl, ?_, ?_, public_outputs_reachable _⟩
  · rw [hs]
    by_cases ht : c.source.floatSelection = 2 <;>
      simp [rotationSplit, generalParameters, componentWidth, outputComponentWidth,
        TwiddleGeneralFamily.selectedExpWidth, TwiddleGeneralFamily.selectedFracWidth,
        selectedFloatType, selectedExpWidth, selectedFracWidth, hf, ht]
  · intro he
    have hp := q.overflowAssigned
    have hx : q.source.overflow = "Error" := by
      rw [hs]
      change childOverflow c.source.overflow = _
      rcases he with he | he <;> rw [he] <;> rfl
    rw [hx, error_overflow_decoded.1] at hp
    exact (Option.some.inj hp).symm

end GeneralDelegation


/-- Branches of coeff_gen_timing after preflight has chosen the coefficient
drawing. Lookup width and memory choice do not alter the address delay. -/
def coefficientTiming : CoeffGenFamily.Config → Nat
  | .constant _ => 0
  | .lookup q => q.source.addLatency.toNat + q.source.convLatency.toNat +
      q.source.bramLatency.toNat + 2 + (if q.source.floating then q.source.convLatency.toNat else 0)
  | .oscillator q => q.child.timing.wcl + 1 + q.extraConvertLatency

theorem coefficient_timing_exact (child : CoeffGenFamily.Config) :
    staticCoefficientLatency child = coefficientTiming child := by
  cases child with
  | constant _ => rfl
  | lookup q => exact CoeffGenFamily.lookup_latency_exact q
  | oscillator q =>
      rw [staticCoefficientLatency, FeedbackOsc.resolved_output_latency _ _ q.childReady]
      rfl

/-- The fixed mux only consumes a twiddle delay on the dynamic path.
The optional embedded multiplier register bank appears once in the
twiddle, independently of both downstream adder pipeline banks. -/
def dynamicTwiddleDelay (p : Parameters) (t : TwiddleConfig) : Int :=
  let embedded := if !p.useHdl && p.useEmbedded then max 0 p.multPipeLatency else 0
  match t with
  | .passThrough => 0
  | .coeffZero _ | .coeffOne _ =>
      1 + p.multLatency + effectiveAddLatency p + p.convLatency + max 0 p.addPipeLatency + embedded
  | .stageTwo _ => p.bramLatency + p.multLatency + effectiveAddLatency p + p.convLatency
  | .general g =>
      (coefficientTiming g.coefficient : Int) + (if p.coeffs.length = 1 then 1 else 0) +
      p.multLatency + effectiveAddLatency p + p.convLatency + max 0 p.addPipeLatency + embedded
  | .quarterTurn _ => 0

open TwiddleGeneralFamily in
theorem dynamic_twiddle_delay_exact (p : Parameters) (t : TwiddleConfig)
    (hr : TwiddleReady p t) (hf : p.floating = false) :
    (staticTwiddleLatency t : Int) = dynamicTwiddleDelay p t := by
  cases t with
  | passThrough => rfl
  | coeffZero d =>
      rw [staticTwiddleLatency, hr.2.2, Int.toNat_of_nonneg hr.2.1]
      exact optimized_fixed_latency p hf
  | coeffOne d =>
      rw [staticTwiddleLatency, hr.2.2, Int.toNat_of_nonneg hr.2.1]
      exact optimized_fixed_latency p hf
  | stageTwo s =>
      have hs := stage_resolve_source (stageTwoParameters p) s hr.2
      rw [staticTwiddleLatency, s.total_exact, hs]
      simp only [TwiddleStage2.totalRaw, TwiddleStage2.postRaw, stageTwoParameters,
        dynamicTwiddleDelay]
      omega
  | quarterTurn q =>
      have hs := quarter_resolve_source (generalParameters p) q hr.2
      have h := q.floating
      rw [hs] at h
      exact Bool.noConfusion (hf.symm.trans h)
  | general g =>
      have hs := general_resolve_source (generalParameters p) g hr.2
      have fg : g.source.floating = false := by rw [hs]; exact hf
      obtain ⟨hm, ha, _⟩ := multiplier_resolve_fields _ _ g.multiplierReady
      have hm' : ¬ g.source.multLatency < 0 := hm
      have ha' : ¬ g.source.addLatency < 0 := ha rfl
      have hc : 0 ≤ g.source.convLatency := by
        have hp := converter_presence g
        cases hv : g.converter with
        | none => simp [hv, fg] at hp
        | some v => exact (converter_resolved_latency _ _ (converter_is_validated _ _ hv)).2
      have hx : (effectiveMultPipeLatency g.source).toNat =
          (if !g.source.useHdl && g.source.useEmbedded then (max 0 g.source.multPipeLatency).toNat
           else 0) := by
        cases hh : g.source.useHdl <;> cases he : g.source.useEmbedded <;>
          simp [effectiveMultPipeLatency, pipelineMultEnabled, multiplierImplementation, fg, hh, he] <;>
          split <;> omega
      rw [staticTwiddleLatency, coefficient_timing_exact, multiplier_data_latency_exact,
        postMultiplierLatency, conversion_latency_exact, hx]
      rw [hs] at hm' ha' hc ⊢
      simp only [generalParameters, dynamicTwiddleDelay, fanLatency, postPipelineLatency,
        hf, Bool.false_eq_true, ite_false] at hm' ha' hc ⊢
      by_cases hl : p.coeffs.length = 1 <;>
        by_cases he : (!p.useHdl && p.useEmbedded) = true <;>
          simp only [hl, he, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem dynamic_selector_timing (c : Config) (hd : Dynamic c.source) :
    selectLatency c = (dynamicTwiddleDelay c.source c.twiddle).toNat +
      ((effectiveAddLatency c.source).toNat + 2 * c.source.addPipeLatency.toNat) ∧
    shiftFanRequest c.source = .resolved c.fanLatency ∧
    effectiveFanLatency c = min (selectLatency c) c.fanLatency := by
  rw [← dynamic_twiddle_delay_exact _ _ c.twiddleReady hd.1]
  have h := c.fanReady
  simp only [FanReady, hd, ite_true] at h
  exact ⟨by simp only [selectLatency, Int.toNat_natCast], h, rfl⟩


open CoeffGenFamily in
/-- On every selected table longer than a pair, the grid actually chosen by
the preflight is regular through its final difference. This includes tables
that are regular only after bit reversal. -/
theorem delegated_grid (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hl : 2 < c.source.coeffs.length) :
    let p := g.coefficient.source
    let a := analyze p
    let xs := if a.inOrder then p.coeffs else reversedCoeffs p
    0 < a.phaseStep ∧ a.multipleBits ≠ none ∧
      (a.inOrder = true → a.firstCoeff = 0) ∧
      (a.inOrder = false → a.bitReversed = true ∧ a.phaseMultiple.den = 1) ∧
      ∀ i, i + 2 < xs.length →
        coefficientAt xs (i+2) - coefficientAt xs (i+1) =
          coefficientAt xs (i+1) - coefficientAt xs i := by
  let p := g.coefficient.source
  have hp : 2 < p.coeffs.length := by
    rw [show p = _ from delegated_coefficient_source c g hg]
    exact hl
  have hr : CoeffGenFamily.resolve p = .ready g.coefficient := by
    rw [show p = _ from TwiddleGeneralFamily.coefficient_source_preserved g]
    exact g.coefficientReady
  have hv : validateSource (analyze p) = none := by
    have hn1 : p.coeffs.length ≠ 1 := by omega
    have hn2 : p.coeffs.length ≠ 2 := by omega
    unfold CoeffGenFamily.resolve at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · split at hr
        · cases hr
        · unfold resolveDynamic at hr
          split at hr
          · cases hr
          · dsimp only at hr
            split at hr
            · cases hr
            · assumption
  have hs := source_validation_contract (analyze p)
  rw [hv, ValidationSpecification] at hs
  have hlen : ¬ (analyze p).vlen ≤ 2 := Nat.not_le_of_lt hp
  simp only [hlen, ↓reduceIte] at hs
  change 0 < (analyze p).phaseStep ∧ (analyze p).multipleBits ≠ none ∧
    ((analyze p).inOrder = true → (analyze p).firstCoeff = 0) ∧
    ((analyze p).inOrder = false → (analyze p).bitReversed = true ∧
      (analyze p).phaseMultiple.den = 1) ∧ _
  rcases hs with ⟨hi, hz, hstep⟩ | ⟨hi, hb, hm, hstep⟩
  · refine ⟨Int.not_le.mp (not_or.mp hstep).1, (not_or.mp hstep).2,
      fun _ => hz, by simp [hi], ?_⟩
    rw [← source_in_order_iff_all_adjacent_diffs]
    change sourceInOrder (if (analyze p).inOrder then p.coeffs else reversedCoeffs p) = true
    simp only [hi, ↓reduceIte]
    exact (Bool.and_eq_true_iff.mp hi).2
  · refine ⟨Int.not_le.mp (not_or.mp hstep).1, (not_or.mp hstep).2,
      by simp [hi], fun _ => ⟨hb, hm⟩, ?_⟩
    rw [← source_in_order_iff_all_adjacent_diffs]
    change sourceInOrder (if (analyze p).inOrder then p.coeffs else reversedCoeffs p) = true
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    exact (Bool.and_eq_true_iff.mp hb).2

theorem public_flag_delivery (c : Config) (hf : c.source.floating = false)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → Input) (event : Nat) :
    let t := event + twiddleLatency c data
    let w := executeTwiddle c data input t
    (execute c data input (t + dataTailCycles c + 1)).overflow =
      (sampleConversion c (input event).shift w.a w.b).flags.map
        (groupedOverflow c.source.nInputs.toNat) := by
  obtain ⟨cv, hv⟩ := fixed_converter_exists c hf
  have h := downstream_flag_delivery c cv hv input (executeTwiddle c data input)
    (event + twiddleLatency c data)
  rw [selector_delivery] at h
  exact h

theorem floating_zero_driver (c : Config) (hf : c.source.floating = true)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → Input) (t : Nat) :
    ⟨.zero, 1, .overflowOut, 1⟩ ∈ (compileCircuit c).wires ∧
    (execute c data input t).overflow = some ⟨c.source.nInputs.toNat, 0⟩ := by
  have hc : c.converter = none := by
    cases h : c.converter with
    | none => rfl
    | some cv => exact Bool.noConfusion (hf.symm.trans (converter_some_is_fixed c cv h))
  exact ⟨by simpa only [hf, ite_true] using (public_output_drivers c).2.2.1,
    floating_overflow_per_input c hc data input t⟩

/-- A reused child may skip its own redraw after a parent cache miss. The
workspace override can retain even an incompatible library link. -/
structure EditorState where
  parentHit : Bool
  childPresent : Bool
  libraryMatch : Bool
  forceReuse : Bool
  childHit : Bool

inductive ChildEdit
  | parentReturn | create | replace | update | forceReuse
  deriving DecidableEq, Repr

def childEdit (s : EditorState) : ChildEdit :=
  if s.parentHit then .parentReturn
  else if !s.childPresent then .create
  else if s.libraryMatch then .update
  else if s.forceReuse then .forceReuse
  else .replace

def applyChildEdit {α : Type} (s : EditorState) (previous fresh redraw : α) : α :=
  match childEdit s with
  | .parentReturn => previous
  | .create | .replace => fresh
  | .update | .forceReuse => if s.childHit then previous else redraw

def retained (s : EditorState) : Bool :=
  s.parentHit || (s.childPresent && (s.libraryMatch || s.forceReuse) && s.childHit)

theorem cache_paths {α : Type} (s : EditorState) (old fresh redraw : α) :
    applyChildEdit s old fresh redraw =
      if retained s then old
      else if !s.childPresent || (!s.libraryMatch && !s.forceReuse) then fresh else redraw := by
  rcases s with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- A retained child is left opaque. Only actual writes carry new settings. -/
theorem rotation_edit_contract (c : Config) (d : Nat) (hc : c.twiddle = .coeffOne d)
    (s : EditorState) (old : NegateCache) (previous : NegateRequest) :
    let request := applyChildEdit s previous (negateReal c.source) (redrawNegate c.source old).2
    if retained s then request = previous
    else request.floating = false ∧ request.overflow = 1 ∧ request.cspLatency = (d : Int) := by
  rw [cache_paths]
  simp only [redrawNegate, ite_self]
  cases hr : retained s
  · exact ⟨rfl, rfl, (coeff_one_parameters c d hc).2.2.2.2.1⟩
  · rfl

theorem multiplier_edit_contract (c : Config) (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (s : EditorState) (previous : BusMultFamily.Params) :
    let request := applyChildEdit s previous
      (TwiddleGeneralFamily.multiplierParameters g.source g.rounding g.overflowCode)
      (TwiddleGeneralFamily.redrawMultiplierParameters previous g.source g.rounding g.overflowCode)
    if retained s then request = previous
    else request = g.multiplier.parameters ∧ request.floatingPoint = false := by
  obtain ⟨he, hmode, _⟩ := delegated_redraw c g hg hf previous
  rw [he] at hmode
  rw [cache_paths, he, ← delegated_multiplier_source g]
  simp only [ite_self]
  cases hr : retained s
  · exact ⟨rfl, hmode⟩
  · rfl

end Casper.ButterflyDirectFamily
