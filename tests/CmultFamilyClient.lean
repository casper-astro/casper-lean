/- Downstream client of the pending cmult API (resealed at 6989d899e). -/
import CasperLean.Candidates

namespace Casper.CmultFamily.PublicClient

example (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat) :
    execute (generate p) input enable t =
      ⟨dataSpec p input enable t, validSpec p enable t⟩ :=
  complete_contract p input enable t

example (p : Params) (input : Stream InputWords) (enable : Enable) (length : Nat) :
    run p input enable length = (List.range length).map
      (fun t => Observation.mk (dataSpec p input enable t) (validSpec p enable t)) :=
  run_contract p input enable length

example (p : Params) :
    FrontSpec p (sourceFront p) ∧ (sourceFront p = .empty ↔ template p) :=
  sourceFront_contract p

example (p : Params) : adapt p = .operational ↔
    sourceFront p = .construct ∧ adapterIssues p = [] := adapt_operational_iff p

example (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) :
    convertFixed quant overflow width inPoint outPoint value =
      convertFixedSpec quant overflow width inPoint outPoint value :=
  convertFixed_eq_spec quant overflow width inPoint outPoint value

example (width re im : Nat) :
    expandFour width (replicateTwo (width + width) (packComplex width re im)) =
      ((re % 2 ^ width, im % 2 ^ width),
       (re % 2 ^ width, im % 2 ^ width)) :=
  replicate_expand_contract width re im

example (wa wb a b : Nat) (hwa : 0 < wa) (hwb : 0 < wb) :
    signedLower (wa + wb) ≤ fixedMul wa wb a b ∧
      fixedMul wa wb a b ≤ signedUpper (wa + wb) :=
  fixedMul_headroom wa wb a b hwa hwb

example (width : Nat) (hw : 0 < width) (x y : Int)
    (hx : signedLower width ≤ x ∧ x ≤ signedUpper width)
    (hy : signedLower width ≤ y ∧ y ≤ signedUpper width) (subtract : Bool) :
    signedLower (width + 1) ≤ (if subtract then x - y else x + y) ∧
      (if subtract then x - y else x + y) ≤ signedUpper (width + 1) :=
  signed_addsub_headroom width hw x y hx hy subtract

example (input mult add pipe : Nat) (q : Quant) (o : Overflow)
    (conjugated async pipelined pipeline : Bool) (impl : ImplementationChoice) :
    adapt (floatingSingleWitness input mult add pipe q o
      conjugated async pipelined pipeline impl) = .operational :=
  floatingSingleWitness_operational input mult add pipe q o
    conjugated async pipelined pipeline impl

example (e f input mult add pipe : Nat) (q : Quant) (o : Overflow)
    (conjugated async pipelined pipeline : Bool) (impl : ImplementationChoice) :
    adapt (floatingCustomWitness e f input mult add pipe q o
      conjugated async pipelined pipeline impl) = .operational :=
  floatingCustomWitness_operational e f input mult add pipe q o
    conjugated async pipelined pipeline impl

example : parseTokens maskTokens = some maskDefaults := maskTokens_parse
example : parseTokens fallbackTokens = some fallbackDefaults := fallbackTokens_parse

-- Deferred CASPER-256 baseline witnesses preserved byte-identically:
example : adapt { fallbackDefaults with pipelineCmultEn := true, pipelineLatency := -1 } =
    .operational := unused_pipeline_negative_accepted

example (p : Params) (enable : Enable) :
    evalControl enable (generate p).input.control = always ∧
    evalControl enable (generate p).products.control = multiplierEnable p enable ∧
    evalControl enable (generate p).interstage.control = always ∧
    evalControl enable (generate p).sums.control = adderEnable p enable ∧
    evalControl enable (generate p).conversion.control = converterEnable p enable :=
  generated_controls p enable

-- Fixed CASPER-093 / CASPER-094 / CASPER-095 / CASPER-259 timing & recovery contracts:
example (p : Params) : p.dvalidClockDelay = p.dataClockDelay := valid_alignment p

example (p : Params) (input : Stream InputWords) (enable : Enable) (n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) (hen : enable n = true) :
    execute (generate p) input enable (n + p.dataClockDelay) =
      ⟨(input n).map (fun w => ⟨n, arithmeticSpec p w⟩), some true⟩ ∧
    (∀ t, inputOrigin p enable t = some n → t = n + p.dataClockDelay) :=
  pipelined_valid_no_stall_loss p input enable n ha hp hen

example (p : Params) (input : Stream InputWords) (enable : Enable) (n : Nat)
    (words : InputWords) (hconfig : adapt p = .operational)
    (ha : p.async = true) (hp : p.pipelinedEnable = true)
    (hf : p.floatingPoint = false) (ho : p.overflow = .flagError)
    (hen : enable n = false) (hi : input n = some words) :
    execute (generate p) input enable (n + p.dataClockDelay) =
      ⟨some ⟨n, .ok 0⟩, some false⟩ :=
  pipelined_flag_error_discard_safe p input enable n words hconfig ha hp hf ho hen hi

example (input : Stream InputWords) :
    execute (generate pipelinedNonembedded) input oneCycleGap 4 =
      ⟨(input 0).map (fun w => ⟨0, arithmeticSpec pipelinedNonembedded w⟩), some true⟩ :=
  pipelinedNonembedded_observation_at_four input

example (p : Params) (n : Nat) :
    inputOrigin p always (n + p.dataClockDelay) = some n :=
  inputOrigin_continuous_delivery p n

example (p : Params) (input : Stream InputWords) (n : Nat) :
    executeData (generate p) input always (n + p.dataClockDelay) =
      (input n).map (fun words => Packet.mk n (arithmeticSpec p words)) :=
  continuous_delivery p input n

example (p : Params) (input : Stream InputWords) (n : Nat) (words : InputWords)
    (hconfig : adapt p = .operational) (hinput : input n = some words) :
    evaluateFamily p input always (n + p.dataClockDelay) =
      .running ⟨some ⟨n, arithmeticSpec p words⟩,
        validSpec p always (n + p.dataClockDelay)⟩ :=
  operational_continuous_delivery p input n words hconfig hinput

example (p : Params) (hconfig : adapt p = .operational)
    (hf : p.floatingPoint = true) :
    p.widthA = p.floatFormat.width ∧ p.widthB = p.floatFormat.width ∧
      p.outWidth = p.floatFormat.width :=
  operational_floating_widths p hconfig hf

example (p : Params) (words : InputWords) (bits : Nat)
    (hconfig : adapt p = .operational) (result : arithmeticSpec p words = .ok bits) :
    bits < 2 ^ (2 * p.outWidth) :=
  arithmeticSpec_output_bounded p words bits hconfig result

example (p : Params) (input : Stream InputWords) (enable : Enable)
    (t origin bits : Nat) (hconfig : adapt p = .operational)
    (result : executeData (generate p) input enable t = some ⟨origin, .ok bits⟩) :
    bits < 2 ^ (2 * p.outWidth) :=
  executeData_output_bounded p input enable t origin bits hconfig result

example (p : Params) (hconfig : adapt p = .operational) :
    arithmeticSpec p (0, 0) = .ok 0 :=
  operational_zero_result p hconfig

example (p : Params) (n : Nat) (hconfig : adapt p = .operational) :
    evaluateFamily p (fun _ => some (0, 0)) always (n + p.dataClockDelay) =
      .running ⟨some ⟨n, .ok 0⟩, validSpec p always (n + p.dataClockDelay)⟩ :=
  operational_zero_delivery p n hconfig

example (p : Params) (enable : Enable) (depth t u n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (ht : inputOrigin p enable t = some n) (hu : inputOrigin p enable u = some n) :
    serviceCount enable t = serviceCount enable u :=
  common_enable_identity_no_duplicate_service p enable depth t u n ha hp hd ht hu

example (p : Params) (enable : Enable) (depth t u n m : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (htu : t ≤ u) (ht : inputOrigin p enable t = some n)
    (hu : inputOrigin p enable u = some m) : n ≤ m :=
  common_enable_identity_order p enable depth t u n m ha hp hd htu ht hu

example (p : Params) (enable : Enable) (depth t u n m : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (htu : t ≤ u) (ht : inputOrigin p enable t = some n)
    (hu : inputOrigin p enable u = some m)
    (hservice : serviceCount enable t < serviceCount enable u) : n < m :=
  common_enable_identity_strict_order p enable depth t u n m ha hp hd htu ht hu hservice

-- Hardened MATLAB/graph/callback/reuse/annotation/munge contracts:
example (p : Params) :
    ∀ w ∈ (expectedGraph p).wires,
      w.srcBlock ∈ (expectedGraph p).nodeNames ∧ w.dstBlock ∈ (expectedGraph p).nodeNames :=
  graph_wires_well_formed p

example (p : Params) :
    ∀ n ∈ (expectedGraph p).nodes, n.refblk = "xbsIndex_r4/Delay" →
      (n.params.lookup "latency").isSome = true ∧ n.params.lookup "csp_latency" = none :=
  graph_delay_param_spelling p

example (p : Params) :
    ∀ n ∈ (expectedGraph p).nodes,
      n.refblk ∈ ["xbsIndex_r4/Mult", "xbsIndex_r4/AddSub", "xbsIndex_r4/Convert"] →
      n.params.lookup "en" = some (if p.commonCE then "on" else "off") :=
  graph_arithmetic_en_contract p

example (c1 c2 : NumClass) (n : Int) (hne : c1 ≠ c2) :
    sameValues (MatlabValue.ofInt n c1) (MatlabValue.ofInt n c2) = false :=
  sameValues_separates_all_11_classes c1 c2 n hne

example (blk : BlockNode) (name refblk q : String)
    (passed libDefaults : List (String × String)) (forceReuse : Bool)
    (hsame : blk.refblk = refblk ∨ forceReuse = true)
    (hmiss : ∀ kv ∈ passed, kv.1 ≠ q) :
    (reuseBlock (some blk) name refblk passed libDefaults forceReuse).params.lookup q =
      blk.params.lookup q :=
  reuseBlock_preserves_omitted blk name refblk q passed libDefaults forceReuse hsame hmiss

example (f : FloatFormat) (raw : Nat)
    (h : raw / 2 ^ f.fractionBits % 2 ^ f.expWidth = 0) :
    flushSubnormal f raw =
      floatFields f (decide (raw / 2 ^ (f.width - 1) % 2 = 1)) 0 0 :=
  flushSubnormal_zero_exponent f raw h

example (f : FloatFormat) (negative : Bool) (magnitude : Nat) (exponent : Int)
    (hm : 0 < magnitude)
    (he : exponent + (Nat.log2 magnitude : Int) < 1 - (f.bias : Int)) :
    encodePrimitiveFloat f (.finite negative magnitude exponent) =
      floatFields f negative 0 0 :=
  encodePrimitiveFloat_underflow f negative magnitude exponent hm he

example (f : FloatFormat) (x y : Nat) (a b : Bool) (n m : Nat) (e d : Int)
    (hx : decodePrimitiveFloat f x = .finite a n e)
    (hy : decodePrimitiveFloat f y = .finite b m d) :
    mulFloat f x y = encodePrimitiveFloat f (.finite (a != b) (n * m) (e + d)) :=
  mulFloat_finite_contract f x y a b n m e d hx hy

example :
    encodeFloat ⟨3, 4⟩ (.finite false 120 (-9)) = 8 ∧
    mulFloat ⟨3, 4⟩ 12 18 = 0 ∧
    mulFloat ⟨3, 4⟩ 76 18 = 64 :=
  custom_preround_underflow_witness

example :
    mulFloat singleFormat 0x00800000 0x3f7fffff = 0 ∧
    mulFloat singleFormat 0x80800000 0x3f7fffff = 0x80000000 :=
  single_preround_underflow_witness

example : sourceFront maskDefaults = .empty := mask_default_is_empty
example : adapt fallbackDefaults = .operational := fallback_default_operational

#check @registers_history
#check @productBank_contract
#check @inventory_public_metadata
#check @inventory_float_den_spelling
#check @fixedWitness_operational
#check @floatingSingleWitness_format
#check @floatingCustomWitness_format
#check @continuous_zero_stream_present
#check @inputDelay_nonpositive
#check @serviceIndex_no_duplicate_service
#check @serviceIndex_order
#check @serviceIndex_strict_order
#check @single_negative_zero_witness
#check @custom_subnormal_witness
#check @decodePrimitiveFloat_nonzero_exponent
#check @encodePrimitiveFloat_normal
#check @addFloat_finite_contract
#check @single_subnormal_input_flush_witness
#check @custom_normal_underflow_flush_witness
#check @single_normal_underflow_flush_witness
#check @graph_embedded_pipeline_contract
#check @graph_flag_error_mux_contract
#check @graph_valid_chain_contract
#check @graph_conjugation_and_output_contract
#check @annotation_contract
#check @annotation_witnesses
#check @empty_template_clears_annotation
#check @callback_invalid_preserves_drawing
#check @callback_hit_preserves_drawing
#check @callback_child_error_short_circuits
#check @munge_deferred_until_success
#check @munge_not_applied_on_other_value
#check @cache_library_never_hits
#check @cache_invalidated_never_hits
#check @cache_class_drift_misses
#check @isequal_vs_isequaln_edge_cases
#check @sameValues_key_properties
#check @scalar_cell_strcmp_contract
#check @normalization_and_maskInteger_contract
#check @utf16_boundaries
#check @utf16_roundtrip
#check @stalledEmbedded_recovers_all_origins
#check @pipelinedNonembedded_recovers_zero
#check @pipelined_flag_error_witness
#check @commonCeEmbedded_recovers_zero
#check @conjugation_witness

end Casper.CmultFamily.PublicClient
