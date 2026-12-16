import CasperLean.Candidates

namespace Casper.DecFir.Client

example : maskDefaults.nInputs = 0 ∧ fallbackDefaults.nInputs = 1 := default_distinction

-- Both public ports are obtained through the exported execution contract.
example (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (t : Nat) :
    (execute c r x sync t).sync = syncSpec c sync t ∧
      (execute c r x sync t).data = dataSpecification c r x t := by
  have correct := execute_correct c r x sync t
  exact ⟨congrArg Output.sync correct, congrArg Output.data correct⟩

-- Optional absence is characterized by the contributing input events.
example (c : Config) (r : ArithmeticResolution) (x : Inputs) (t : Nat)
    (valid : c.Valid) :
    (dataExecute c r x t).isSome = true ↔
      c.pipelineDepth ≤ t ∧ FrameService c x (t - c.pipelineDepth) :=
  data_presence_exact c r x t valid.1 valid.2.1

-- Input service yields a real output with every contribution identified once.
example (c : Config) (r : ArithmeticResolution) (x : Inputs) (frame : Nat)
    (valid : c.Valid) (total : TotalInputs c x) (ready : c.historyDepth ≤ frame) :
    ∃ token, dataExecute c r x (frame + c.pipelineDepth) = some token ∧
      token.origins = frameOrigins c frame ∧ token.origins.Nodup ∧
      token.origins.length = 2 * c.lanes * c.originalColumns := by
  have present := data_progress c r x frame valid.1 valid.2.1 total ready
  cases output : dataExecute c r x (frame + c.pipelineDepth) with
  | none => simp [output] at present
  | some token =>
      refine ⟨token, rfl, ?_, ?_⟩
      · exact data_identity_exact c r x frame valid.1 valid.2.1 token output
      · exact data_contributions_unique c r x frame token valid.1 valid.2.1 ready output

-- A continuation may change later inputs without changing an observed prefix.
example (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (sx sy : Nat → Bool) (clocks : Nat)
    (dataAgree : ∀ lane side s, s < clocks → x lane side s = y lane side s)
    (syncAgree : ∀ s, s < clocks → sx s = sy s) :
    runPrefix c r x sx clocks = specificationPrefix c r y sy clocks :=
  (run_prefix_consistent c r x y sx sy clocks dataAgree syncAgree).trans
    (run_prefix_correct c r y sy clocks)

-- The same frame reaches both public ports even for consecutive high syncs.
example (c : Config) (r : ArithmeticResolution) (x : Inputs) (s : Nat → Bool) (t : Nat) :
    execute c r x s (t + c.pipelineDepth) = ⟨s t, frameResult c r x t⟩ ∧
    (execute c r x s (t + c.pipelineDepth + 1)).sync = s (t+1) := by
  constructor
  · unfold execute
    rw [sync_delivery,data_delivery]
  · exact congrArg Prod.snd (adjacent_sync_preserved c s t)

example (c : Config) (s : Nat → Bool) (t : Nat) :
    syncExecute c s t = true ↔ ∃ j, t = j + c.pipelineDepth ∧ s j = true :=
  sync_output_iff c s t

example (c : Config) :
    syncRequest c = ("sync_pipeline","xbsIndex_r4/Delay",
      [("en","off"),("latency",toString c.preSyncLatency)]) ∧
    c.pipelineDepth = c.multLatency + ceilLog2 c.lanes * c.addLatency + c.convLatency +
      (if c.folded then c.addLatency else 0) + ceilLog2 c.columns * c.addLatency :=
  ⟨source_sync_all c,(complete_latency c).1⟩

example (raw : RawConfig) (c : Config) (active : resolve raw = .active c) :
    c.Valid ∧ ({} : ArithmeticResolution).WellFormed c := by
  have valid := resolve_active_valid raw c active
  exact ⟨valid, (default_arithmetic_wellformed c valid).1⟩

-- Successful resolution is exactly the recorded source/adapter domain.
example (raw : RawConfig) : resolve raw = .active (sourceConfig raw) ↔ Resolvable raw :=
  resolve_active_iff raw

-- Both the library and programmatic fallback go through the parser.
example : parseFields (readFields []) true true = some fallbackDefaults ∧
    getVar [] "unlisted" = .invalid "NaN" := fallback_arguments.2

example (f : Fields) (a : Arguments) : readFields (callback f ++ a) = f :=
  (callback_arguments f a).2

example (a : Arguments) (v : Argument) (k : String) (h : k ≠ "coeff") :
    getVar ((k,v)::a) "coeff" = getVar a "coeff" := (first_key a "coeff" k v h).2

example (a : Arguments) (r : RawConfig) :
    stateArgs a r = [("defaults",.defaults fallbackArgs),
      ("fir_draw_version",.arg (.number "double" 4))] ++
      a.map (fun x => (x.1,.arg x.2)) ++ [("coeff_text",.expression
        (if r.nInputs = 0 then [] else r.coeffs.map (serialize r.coeffKind)))] := ordered_key a r

-- Constant hash and coincident values cannot hide even a class-only change.
example (r : RawConfig) (a : Arguments) :
    cacheHit (fun _ => 17)
      (saveState (fun _ => 17) false (stateArgs (("n_inputs",.number "logical" 1)::a) r))
      (("n_inputs",.number "double" 1)::a) r = false := by
  apply collision_rejected
  simp

example (s : Saved) (hash : HashFn) (a : Arguments) (r : RawConfig)
    (hit : cacheHit hash s a r = true) :
    s.snapshot = some (stateArgs a r) ∧ s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") =
      some (.expression (coefficientText r)) :=
  ((typed_cache_iff hash s a r).mp hit).2.2

example (hash : HashFn) (a : Arguments) (r : RawConfig) :
    cacheHit hash (saveState hash false (stateArgs a r)) a r = true ∧
    cacheHit hash (invalidate (saveState hash false (stateArgs a r))) a r = false :=
  ⟨(saved_snapshot hash a r).2.2.2,(invalidation_contract _ hash a r).1⟩

example (s : Saved) (hash : HashFn) (a : Arguments) (r : RawConfig) (e : AdapterError)
    (h : parseFields (readFields a) true true = some r) (reject : validate r = some e) :
    runCallback true true true true false false a hash s = (.rejected e,s) := by
  rw [callback_lifecycle _ _ _ _ _ _ _ _ _ h,reject]

example (r : RawConfig) (n : 0 < r.nInputs) (w : r.coeffWidth ≤ 0) (hit : Bool) :
    initializeModel true true hit r = .rejected .nonpositiveCoefficientWidth :=
  active_width_required r n w true hit

example (r : RawConfig) (n : 0 < r.nInputs)
    (h : r.coeffs.length % r.nInputs.toNat ≠ 0) (hit : Bool) :
    ∃ e, initializeModel true true hit r = .rejected e :=
  count_mismatch_rejected r n h true hit

example (r : RawConfig) (c : Config) (h : resolve r = .active c) (i j : Nat) :
    r.coeffs.length % r.nInputs.toNat = 0 ∧
    Casper.FirDblTap.prepare (tapArgs c i j) ≠ .clear :=
  ⟨(active_width_and_count r c h).2.2.2.1,(active_taps_nonempty r c h i j).2⟩

example (r : RawConfig) :
    ({r with coeffShape := some (r.coeffs.length,1)}).sourceCoeffs = r.coeffs ∧
    sourceConfig {r with coeffShape := some (1,r.coeffs.length)} =
      sourceConfig {r with coeffShape := some (r.coeffs.length,1)} :=
  (vector_normalization r).2.2

example : resolve { nInputs := 2, coeffs := [oneCoefficient, ⟨2,1⟩], coeffShape := some (2,1) } =
    .active (sourceConfig { nInputs := 2, coeffs := [oneCoefficient, ⟨2,1⟩] }) := column_vector_active

example (n : Nat) (xs : List DecimalCoeff) (h : selectFold n xs = true) :
    (xs.take (xs.length / 2)).map DecimalCoeff.value =
      (xs.reverse.take (xs.length / 2)).map DecimalCoeff.value :=
  ((exact_fold_iff n xs).mp h).2.2.2.2.2

example (a b : DecimalCoeff) (h : a.value ≠ b.value) :
    selectFold 1 [a,b] = false := distinct_pair_unfolded a b h

example : selectFold 1 [⟨1,100000000000000000⟩,⟨2,100000000000000000⟩] = false :=
  exact_precision_witness.1

example (c : Config) (n : 1 < c.lanes) :
    sourceInnerAdderRequestKeys c = ["n_inputs","csp_latency","first_stage_hdl","adder_imp"] ∧
    sourceInnerAdderRequestAccepted c = true := by
  simpa [n] using column_tree_keys c

example (c : Config) :
    treeArgs c true = [("n_inputs",.number "double" c.lanes),("csp_latency",.number "double" c.addLatency),
      ("first_stage_hdl",.text (if c.absorbAdders then "on" else "off")),("adder_imp",.text (implText c.adderImpl))] :=
  (tree_requests c).1

example (same force : Bool) : reuseTree true false same force = .replace := by
  simpa using (child_reuse 1 true false same force).2

example : sourceAdderTreeMaskKeys = ["n_inputs","csp_latency","adder_imp","first_stage_hdl",
    "floating_point","dvalid_en","float_type","frac_width","exp_width"] :=
  mask_disclosure.2.2.2.2.1

example : (dataExecute foldedTwo {} twoRows 1).map (fun o => o.value.bits) = some 7680 :=
  folded_two_lane_value.2.2

example (k : String) (x : DecimalCoeff) (h : k = "int64" ∨ k = "uint64" → x.den = 1) :
    readLiteral (serialize k x) = x := literal_roundtrip k x h

example (n : Int) (lo : -2^63 ≤ n) (hi : n < 2^64) :
    Casper.FirDblTap.joinSigned ((n / 2^32) % 2^33) (n % 2^32) = n :=
  signed_words_reconstruct n lo hi

example (c : Config) (r : ArithmeticResolution) (col lane : Nat)
    (h : c.coeffKind = "int64" ∨ c.coeffKind = "uint64" → (selectedCoefficient c col lane).den = 1) :
    let x := (c.coeffs[col * c.lanes + (c.lanes - 1 - lane)]?).getD ⟨0,1⟩
    coefficientWord c r col lane =
      Casper.FirDblTap.coefficient ⟨c.coeffWidth,true,c.coeffBP⟩
        (if wideFactor c.coeffKind x then .roundInf else r.coefficientQuant) .saturate ⟨x.num,x.den⟩ :=
  (coefficient_transport_contract c r col lane h).1

-- Unequal lane values distinguish the source's reversed coefficient slice.
example :
    (dataExecute laneWitnessConfig {} unequalLanes 0).map
      (fun token => token.value.bits) = some 768 :=
  lane_order_numeric_witness.2

-- Even at zero arithmetic latency the folded path retains a history register.
example : dataExecute foldedNumericConfig {} increasingReal 0 = none ∧
    (dataExecute foldedNumericConfig {} increasingReal 1).map
      (fun token => token.value.bits) = some 768 :=
  folded_age_numeric_witness.2

-- Two columns on a ramp expose which column multiplies the newest sample.
example : (dataExecute columnWitnessConfig {} increasingReal 1).map
    (fun token => token.value.bits) = some 512 :=
  column_order_numeric_witness.2.2

-- Full-precision Shift wraps inside its input format before the saturating Convert.
example :
    Casper.FirDblTap.decode
      (finalValue shiftWitnessConfig { outputOverflow := .saturate } shiftWitnessWord) = -6 :=
  shift_wraps_before_saturation_witness.1

-- Different tie rules remain observable at the public numerical boundary.
example :
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesAway } {} ⟨⟨8, true, 1⟩, 5⟩) ≠
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesEven } {} ⟨⟨8, true, 1⟩, 5⟩) := by
  rw [rounding_modes_witness.2.1, rounding_modes_witness.2.2.1]
  decide

-- A prior token emerges when the current physical input is absent.
example : isolatedComponents 0 .real 2 = none ∧
    (dataExecute (syncWitnessConfig 2) {} isolatedComponents 2).map
      (fun token => token.value.bits) = some 258 :=
  ⟨by decide, pipeline_drain_witness.2.2.1⟩

-- A resolved legacy callback uses both fallback paths, even when the pairs are present.
example (xs : List DecimalCoeff) (bits : Int) :
    parseFields ⟨.number "double" 2,.vector "single" none xs,.number "double" bits,
      .number "double" 9,.text "Truncate",.number "double" 3,.number "double" 4,
      .number "double" 5,.number "double" 17,.number "double" 16,
      .text "off",.text "Fabric",.number "double" 6⟩ false false =
      some { nInputs := 2, coeffs := xs, coeffKind := "single", outWidth := bits,
             outBP := none, coeffWidth := 17, coeffBP := 16, addLatency := 3,
             multLatency := 4, convLatency := 5, lshift := none, quantization := .truncate,
             absorbAdders := false, adderImpl := .fabric } :=
  parsed_parameters 2 bits 9 3 4 5 17 16 6 "single" "double" xs none false false
    (by decide) _ _ _ .truncate false .fabric rfl rfl rfl

example (a : Arguments) (s : Saved) (hash : HashFn) (hit : treeHit hash s a = true) :
    s.snapshot = some (treeKey a) := ((tree_cache_iff hash s a).mp hit).2.2

example (c : Config) (i : Nat) (s : Saved) (hash : HashFn) (w : 0 < c.coeffWidth) :
    columnDecision true .create hash s c i = .rebuilt := by
  simpa [Nat.ne_of_gt w] using independent_child_cache true .create hash s c i

example (c : Config) (i : Nat) (s : Saved) (hash : HashFn) :
    columnDecision false .retain hash s c i = .untouched := by
  simpa using independent_child_cache false .retain hash s c i

example (x : DecimalCoeff) :
    serialize "int64" x = .shifted "int64" 17 (x.num / 2^32) (x.num % 2^32) :=
  (literal_contract "int64" x).1

example (c : Config) (i j : Nat) (h : c.coeffKind = "double") :
    Casper.FirDblTap.selectFeed (tapScalar c i j) = .direct := by
  rw [tap_feed_selection]
  simp [wideFactor,h]

example (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    ∃ c : Config, c.Valid ∧ c.folded = true ∧ c.lanes = n ∧ c.columns = k :=
  folded_all_shapes n k hn hk

example (c : Config) (i j : Nat) (hi : i < c.columns) (hj : j < c.lanes) :
    sourceCoefficientIndex c i j + (backwardFrameAge c i * c.lanes + j) + 1 =
      (2 * c.columns) * c.lanes := folded_pair_mirror_identity c i j hi hj

example (c : Config) (i j t : Nat) (hj : j < c.lanes) (hi : i ≤ t) :
    (t-i)*c.lanes + j + coefficientIndex c i j = t*c.lanes + (c.lanes-1) :=
  ordinary_serial_anchor c i j t hj hi

-- The graph connects both public outputs and terminates both inner syncs.
example (c : Config) :
    (⟨⟨.sum .real,1⟩,⟨.syncOut,1⟩⟩ : SourceWire) ∈ sourceWires c ∧
    (⟨⟨.pack,1⟩,⟨.dataOut,1⟩⟩ : SourceWire) ∈ sourceWires c := by
  rw [complete_source_graph]
  simp

example (c : Config) (multi : 1 < c.lanes) :
    (ColumnNode.tree .real,1,ColumnNode.term .real,1) ∈ columnEdges c ∧
    (ColumnNode.tree .imag,1,ColumnNode.term .imag,1) ∈ columnEdges c := by
  rw [column_routing]
  simp [multi]

example (c : Config) (s : Nat → Bool) (t : Nat) (early : t < c.pipelineDepth) :
    syncExecute c s t = false := by rw [sync_transport,ite_eq_left early]

example (d t : Nat) (x : Signal) (i : Fin d) :
    Casper.FirDblTap.nextStageState (x t) (registerState d x t) i =
      if t+1 < i.val+1 then none else x (t+1-(i.val+1)) := by
  rw [← register_state_transition, register_state_closed]

example (c : Config) (r : ArithmeticResolution) (x y : Word) :
    (convertValue c r x).bits < 2^c.outWidth ∧
    (packValue c x y).bits / 2^c.outWidth = x.bits % 2^c.outWidth :=
  ⟨(conversion_numerical_contract c r x).2.1,(pack_components c x y).1⟩

example (x y : Word) :
    Casper.FirDblTap.decode (Casper.FirDblTap.mulValue .full x y) =
      Casper.FirDblTap.decode x * Casper.FirDblTap.decode y ∧
    Casper.FirDblTap.decode (Casper.FirDblTap.addValue false .full x y) =
      Casper.FirDblTap.alignedCode x (max x.format.bp y.format.bp) +
      Casper.FirDblTap.alignedCode y (max x.format.bp y.format.bp) :=
  ⟨full_multiplication_exact x y,full_addition_exact false x y⟩

example (c : Config) (a b : Nat) :
    (a+c.pipelineDepth = b+c.pipelineDepth ↔ a = b) ∧
    (a+c.pipelineDepth < b+c.pipelineDepth ↔ a < b) ∧
    (ceilLog2 c.columns ≤ a ↔ c.columns ≤ 2^a) :=
  ⟨delivery_clock_unique c a b,delivery_clock_order c a b,ceilLog2_le_iff c.columns a⟩

-- The active width guard precedes even a matching saved state.
example (r : RawConfig) (n : 0 < r.nInputs) (w : r.coeffWidth ≤ 0) (ok : Bool) :
    initializeModel true ok true r = .rejected .nonpositiveCoefficientWidth := by
  apply validation_precedes_cache
  rw [validation_contract, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left w]

example (r : RawConfig) (h : r.nInputs = 0) :
    validate r = none ∧ resolve r = .empty := empty_precedes_bad_settings r h

example (r : RawConfig) :
    ({r with outBP := none}).effectiveBP = r.outWidth - 1 ∧
    ({r with lshift := none}).effectiveShift = 1 :=
  ⟨legacy_binpoint r, legacy_shift r⟩

example (id : String) :
    parseFields {readFields [] with coefficients := .invalid id} true true = none ∧
    parseFields {readFields [] with width := .invalid id} true true = none :=
  ⟨(malformed_fields id).2.1,(malformed_fields id).2.2.2.2.2.2.2.2.1⟩

example (a : Argument) :
    numberOf a = (match a with | .number _ v => some v | _ => none) ∧
    parseQuant (.text "Truncate") = some .truncate ∧ parseSwitch (.text "off") = some false :=
  ⟨(field_decoders a).1,popup_choices.1,popup_choices.2.2.2.2.2.2.1⟩

example : maskDefaults.coeffBP = 24 ∧ fallbackDefaults.coeffWidth = 25 := by
  rw [full_mask_defaults.1,full_mask_defaults.2]
  decide

example (h : HashFn) (s : Saved) (a : Arguments) :
    runCallback false true true true false false a h s = (.maskMismatch,s) ∧
    runCallback true false true true false false libraryArgs h s = (.evaluationFailure,s) :=
  ⟨mask_first a _ _ _ _ _ h s, inactive_callback false false false h s⟩

example (v : Option Bool) :
    evaluationOK true true true true v = true ↔ v = some true := by
  simpa using evaluated_edits true true true true v

example (h : HashFn) (r : RawConfig) (xs : List DecimalCoeff) (a : Arguments) :
    cacheHit h (saveState h false (stateArgs
      (("coeff",.vector r.coeffKind (some (1,2)) xs)::a) r))
      (("coeff",.vector r.coeffKind (some (2,1)) xs)::a) r = false :=
  vector_orientation_misses h r 2 (by decide) xs a

example (c : Config) (i : Nat) :
    (columnWrites c i).lookup "adder_imp" = some (.text (implText c.adderImpl)) ∧
    (columnKey c i).lookup "mult_latency" = some (.arg (.number "double" c.multLatency)) := by
  refine ⟨(column_write_order c i).2.2.1,?_⟩
  rw [column_arguments]
  rfl

example (c : Config) (i j : Nat) :
    (tapArgs c i j).map Prod.fst = if c.folded then
      ["factor","add_latency","mult_latency","coeff_bit_width","coeff_bin_pt"]
      else ["factor","csp_latency","coeff_bit_width","coeff_bin_pt"] := by
  rw [tap_arguments]
  cases c.folded <;> rfl

-- SLX mask callback order is independent of the order of reuse_block writes.
example (c : Config) (inner : Bool) (dv fp ft exp frac : Argument) :
    (treeCallback c inner dv fp ft exp frac).map Prod.fst =
      ["n_inputs","csp_latency","adder_imp","dvalid_en","floating_point","float_type",
       "exp_width","frac_width","first_stage_hdl"] ∧
    (treeKey (treeCallback c inner dv fp ft exp frac)).lookup "exp_width" = some (.arg exp) := by
  have hk := tree_callback_snapshot c inner dv fp ft exp frac
  refine ⟨hk.1,?_⟩
  rw [hk.2]
  rfl

example (a : Arguments) :
    (treeKey a).lookup "adder_tree_draw_version" = some (.arg (.number "double" 5)) := by
  rw [tree_state_order]
  rfl

example (v w : Argument) :
    getTreeLatency [("latency",v),("csp_latency",w)] = w ∧
    getTreeLatency [("latency",v)] = v := by
  constructor <;> rw [tree_latency_precedence] <;> rfl

example : ("float_type",true,false,true) ∈ treeParameterFlags ∧
    savedDelay 4 = (3,true) ∧ savedDelay 0 = (2,false) := by
  have hc := saved_mask_controls 0
  rw [hc.1]
  exact ⟨by decide,hc.2.1,hc.2.2.1⟩

example (n : Nat) :
    stageSources 3 = [(0,some 1),(2,none)] ∧ treeSync 1 n = none ∧ treeSync n 0 = none := by
  rw [stage_pairing, tree_sync_path, tree_sync_path]
  simp
  decide

end Casper.DecFir.Client
