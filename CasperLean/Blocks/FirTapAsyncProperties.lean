import CasperLean.Blocks.FirTapAsync
import CasperLean.Core.Ports

/-!
# Complete resolved FIR tap contract

The principal executable entry point is `execute`, and its public resolved-family
runner is `runFamily`. `execute_eq_spec` proves the independent public numerical
and history specification. The remaining suite exposes configuration coverage,
the exact internal register state, startup, arbitrary stalls, input-event identity,
composition, progress, public port shape, and distinguishing productive witnesses.
No theorem assumes child correctness or an implementation/specification equality.
-/

namespace CasperLean.FirTapAsync

theorem addLane_eq_spec (policy : LanePolicy) (a b : Fixed) :
    add policy.addPrecision a (secondOperand policy b) = specAddLane policy a b := by
  cases h : policy.subtract <;>
    simp [secondOperand, specAddLane, add, addExact, h]

theorem addFrame_eq_specAddFrame (c : Config) (x : Frame) :
    addFrame c x = specAddFrame c x := by
  simp [addFrame, specAddFrame, addLane_eq_spec]

theorem mulPair_eq_specMulPair (c : Config) (x : Pair) :
    mulPair c x = specMulPair c x := rfl

theorem preAdder_eq_specPreAdder (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    preAdder c initial dv input t = specPreAdder c initial dv input t := by
  cases h : c.doubled <;>
    simp [preAdder, specPreAdder, directPair, h, pipeOut_contract,
      addFrame_eq_specAddFrame]

theorem execute_eq_spec (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    execute c initial dv input t = spec c initial dv input t := by
  simp [execute, spec, pipeOut_contract, mulPair_eq_specMulPair,
    preAdder_eq_specPreAdder]

theorem runFamily_contract (resolved : Resolved) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    runFamily resolved initial dv input t = familySpec resolved initial dv input t := by
  cases resolved <;> simp [runFamily, familySpec, execute_eq_spec]

theorem mask_defaults_exact :
    libraryDefaults = ⟨.numeric ⟨1, 0⟩, ⟨"double","double","double","double","double"⟩,
      true, true, 1, 2, 0, 24, "off", "off"⟩ := rfl

theorem precision_selection (p : LanePolicy) :
    p.addPrecision = (if p.addFull then .full
      else .quantized ⟨18, 16, true⟩ p.addRounding p.addOverflow) ∧
    p.multPrecision = (if p.multFull then .full
      else .quantized ⟨18, 17, p.multSigned⟩ p.multRounding p.multOverflow) :=
  ⟨rfl, rfl⟩

/-- A positive test for each class, including alignment above 2^53. -/
theorem factor_classification (f : TapFactor) :
    (factorValue f, needsWords f) =
      match f with
      | .numeric x => (x, false)
      | .small x => (⟨x, 0⟩, false)
      | .int64 x => (⟨x.toInt, 0⟩, decide (x = Int64.maxValue ∨
          x.toInt.natAbs % 2 ^ (x.toInt.natAbs.log2 - 52) ≠ 0))
      | .uint64 x => (⟨x.toNat, 0⟩, decide (x = 18446744073709551615 ∨
          x.toNat % 2 ^ (x.toNat.log2 - 52) ≠ 0)) := by
  cases f <;> simp only [factorValue, needsWords, losesBits, Prod.mk.injEq, true_and]
  all_goals first | rfl | (apply Bool.eq_iff_iff.mpr; simp)

theorem coefficient_route (f : TapFactor) (w : Int) :
    driveFor f w =
      if w ≠ 0 ∧ needsWords f then .words (factorValue f).code
      else match f with
        | .numeric _ => .plain
        | _ => .cast := by cases f <;> rfl

theorem wide_value_range (f : TapFactor) (h : needsWords f = true) :
    -9223372036854775808 ≤ (factorValue f).code ∧
    (factorValue f).code < 18446744073709551616 ∧ (factorValue f).point = 0 := by
  cases f with
  | int64 x =>
    have := x.toInt_lt
    have := x.le_toInt
    simp only [factorValue, and_true]
    omega
  | uint64 x =>
    have := x.toNat_lt
    simp only [factorValue, and_true]
    omega
  | _ => contradiction

theorem configuration_fields (p : Params) (q : Policies) (d : Bool) :
    let c := makeConfig p q d
    c.asyncOps = decide (p.asyncSetting = "on") ∧ c.doubled = d ∧
    c.multLatency = p.multLatency.toNat ∧ c.addLatency = (if d then p.addLatency.toNat else 0) ∧
    c.coeffFormat = ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩ ∧
    c.policies = q ∧ c.drive = driveFor p.factor p.coeffBitWidth := by
  simp only [makeConfig, and_true]
  apply Bool.eq_iff_iff.mpr
  simp

/-- Signed Constant conversion is independent of the legacy coeffSigned flag.
    Wide conversion is independent of *all* coefficient policy fields. -/
theorem coefficient_conversion (p : Params) (q : Policies) (d : Bool) :
    let fmt : WordFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
    (makeConfig p q d).coefficient =
      if p.coeffBitWidth ≠ 0 ∧ needsWords p.factor then
        applyPrecision (.quantized fmt .nearestAway .saturate) (factorValue p.factor)
      else applyPrecision (.quantized fmt q.coeffRounding q.coeffOverflow) (factorValue p.factor) := by
  by_cases h : p.coeffBitWidth ≠ 0 ∧ needsWords p.factor
  · obtain ⟨lo, hi, pt⟩ := wide_value_range p.factor h.2
    have eq := (signedConcat_exact _ lo hi).2.2.2.2
    simp only [makeConfig, driveFor, ite_eq_left h, eq]
    rw [← pt]
  · simp only [makeConfig, driveFor, ite_eq_right h]
    cases p.factor <;> rfl

theorem configured_coefficient_range (p : Params) (policies : Policies) (doubled : Bool) :
    (makeConfig p policies doubled).coeffFormat.Contains
      (makeConfig p policies doubled).coefficient.code ∧
    (makeConfig p policies doubled).coefficient.point = p.coeffBinPt := by
  rw [coefficient_conversion]
  split <;> exact applyPrecision_range _ _ _ _

theorem validation_order (p : Params) :
    wordError p =
      if p.coeffBitWidth ≠ 0 ∧ needsWords p.factor then
        if p.widthAttributes = false ∨ p.coeffBitWidth ≤ 0 ∨ p.coeffBitWidth > 4096
          then some .invalidWideWidth
        else if p.pointAttributes = false then some .invalidWidePoint else none
      else none := by
  by_cases w : p.coeffBitWidth = 0
  · simp [wordError, w]
  cases h : needsWords p.factor <;>
    simp [wordError, w, h, show p.coeffBitWidth < 1 ↔ p.coeffBitWidth ≤ 0 by omega, Bool.or_eq_true, or_assoc]

theorem addFrame_real_quantized_range (c : Config) (x : Frame)
    (h : c.policies.realLane.addFull = false) :
    (WordFormat.mk 18 16 true).Contains (addFrame c x).real.code ∧
    (addFrame c x).real.point = 16 := by
  simpa [addFrame, LanePolicy.addPrecision, h] using
    add_quantized_range ⟨18, 16, true⟩ c.policies.realLane.addRounding
      c.policies.realLane.addOverflow x.a (secondOperand c.policies.realLane x.c)

theorem addFrame_imag_quantized_range (c : Config) (x : Frame)
    (h : c.policies.imagLane.addFull = false) :
    (WordFormat.mk 18 16 true).Contains (addFrame c x).imag.code ∧
    (addFrame c x).imag.point = 16 := by
  simpa [addFrame, LanePolicy.addPrecision, h] using
    add_quantized_range ⟨18, 16, true⟩ c.policies.imagLane.addRounding
      c.policies.imagLane.addOverflow x.b (secondOperand c.policies.imagLane x.d)

theorem mulPair_real_quantized_range (c : Config) (x : Pair)
    (h : c.policies.realLane.multFull = false) :
    (WordFormat.mk 18 17 c.policies.realLane.multSigned).Contains (mulPair c x).real.code ∧
    (mulPair c x).real.point = 17 := by
  simpa [mulPair, LanePolicy.multPrecision, h] using
    mul_quantized_range ⟨18, 17, c.policies.realLane.multSigned⟩
      c.policies.realLane.multRounding c.policies.realLane.multOverflow c.coefficient x.real

theorem mulPair_imag_quantized_range (c : Config) (x : Pair)
    (h : c.policies.imagLane.multFull = false) :
    (WordFormat.mk 18 17 c.policies.imagLane.multSigned).Contains (mulPair c x).imag.code ∧
    (mulPair c x).imag.point = 17 := by
  simpa [mulPair, LanePolicy.multPrecision, h] using
    mul_quantized_range ⟨18, 17, c.policies.imagLane.multSigned⟩
      c.policies.imagLane.multRounding c.policies.imagLane.multOverflow c.coefficient x.imag

theorem mulPair_real_full_precision (c : Config) (x : Pair)
    (h : c.policies.realLane.multFull = true) :
    (mulPair c x).real =
      ⟨c.coefficient.code * x.real.code, c.coefficient.point + x.real.point⟩ := by
  simp [mulPair, LanePolicy.multPrecision, h, mul, mulExact]

theorem mulPair_imag_full_precision (c : Config) (x : Pair)
    (h : c.policies.imagLane.multFull = true) :
    (mulPair c x).imag =
      ⟨c.coefficient.code * x.imag.code, c.coefficient.point + x.imag.point⟩ := by
  simp [mulPair, LanePolicy.multPrecision, h, mul, mulExact]

theorem resolve_configuration_coverage (p : Params) (policies : Policies) :
    resolve p policies =
      match wordError p with
      | some e => .error e
      | none =>
        if p.coeffBitWidth = 0 then .ok .empty
        else if p.coeffBitWidth < 0 then .error .negativeCoefficientWidth
        else if p.multLatency < 0 then .error .negativeMultLatency
        else if p.dblSetting = "on" ∧ p.addLatency < 0 then .error .negativeAddLatency
        else .ok (.active (makeConfig p policies (p.dblSetting == "on"))) := by
  by_cases hd : p.dblSetting = "on"
  · cases he : wordError p <;> simp [resolve, resolveDouble, resolveBody, hd, he]
  · have hb : (p.dblSetting == "on") = false := beq_eq_false_iff_ne.mpr hd
    cases he : wordError p <;> simp [resolve, resolveBody, hd, hb, he]

theorem resolve_width_zero (p : Params) (policies : Policies) (h : p.coeffBitWidth = 0) :
    resolve p policies = .ok .empty := by
  simp [resolve_configuration_coverage, wordError, h]

theorem resolve_library_defaults (policies : Policies) :
    resolve libraryDefaults policies = .ok .empty := by
  exact resolve_width_zero libraryDefaults policies rfl

theorem no_initializer_fallbacks : initializerFallbacks = [] := rfl

theorem resolve_negative_width (p : Params) (policies : Policies) (hv : wordError p = none) (h : p.coeffBitWidth < 0) :
    resolve p policies = .error .negativeCoefficientWidth := by
  simp [resolve_configuration_coverage, hv, h, show p.coeffBitWidth ≠ 0 by omega]

theorem resolve_negative_multiplier (p : Params) (policies : Policies) (hv : wordError p = none)
    (hw : 0 < p.coeffBitWidth) (hm : p.multLatency < 0) :
    resolve p policies = .error .negativeMultLatency := by
  simp [resolve_configuration_coverage, hv, hm, show p.coeffBitWidth ≠ 0 by omega,
    show ¬ p.coeffBitWidth < 0 by omega]

theorem resolve_negative_double_adder (p : Params) (policies : Policies) (hv : wordError p = none)
    (hw : 0 < p.coeffBitWidth) (hm : 0 ≤ p.multLatency)
    (hd : p.dblSetting = "on") (ha : p.addLatency < 0) :
    resolve p policies = .error .negativeAddLatency := by
  simp [resolve_configuration_coverage, hv, hd, ha, show p.coeffBitWidth ≠ 0 by omega,
    show ¬ p.coeffBitWidth < 0 by omega, show ¬ p.multLatency < 0 by omega]

theorem resolve_active (p : Params) (policies : Policies) (hv : wordError p = none)
    (hw : 0 < p.coeffBitWidth) (hm : 0 ≤ p.multLatency)
    (ha : p.dblSetting = "on" → 0 ≤ p.addLatency) :
    resolve p policies = .ok (.active (makeConfig p policies (p.dblSetting == "on"))) := by
  have hbad : ¬ (p.dblSetting = "on" ∧ p.addLatency < 0) := by
    intro h
    have := ha h.1
    omega
  simp [resolve_configuration_coverage, hv, hbad, show p.coeffBitWidth ≠ 0 by omega,
    show ¬ p.coeffBitWidth < 0 by omega, show ¬ p.multLatency < 0 by omega]

/-- Single taps ignore add latency, including negative resolved raw integers. -/
theorem resolve_single_ignores_add (p : Params) (policies : Policies) (a : Int)
    (hd : p.dblSetting ≠ "on") :
    resolve { p with addLatency := a } policies = resolve p policies := by
  simp [resolve, resolveBody, wordError, hd, makeConfig]

theorem width_zero_ignores_negative_latencies (p : Params) (policies : Policies) :
    resolve { p with coeffBitWidth := 0, addLatency := -17, multLatency := -23 }
      policies = .ok .empty := by
  exact resolve_width_zero _ policies rfl

theorem direct_double_rejection_precedes_empty (p : Params) (policies : Policies)
    (hd : p.dblSetting ≠ "on") :
    resolveDouble { p with coeffBitWidth := 0 } policies = .error .directDoubleOnSingle := by
  simp [resolveDouble, wordError, hd]

theorem direct_double_rejection (p : Params) (policies : Policies)
    (hv : wordError p = none) (hd : p.dblSetting ≠ "on") :
    resolveDouble p policies = .error .directDoubleOnSingle := by
  simp [resolveDouble, hv, hd]

theorem lookup_first_key (name other : String) (v : MaskValue) (rest defaults : TapKey) :
    getVar name ((other, v) :: rest) defaults =
      if other = name then some v else getVar name rest defaults := by
  by_cases h : other = name
  · simp [h, getVar, List.lookup]
  · simp [getVar, List.lookup, h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem lookup_fallback (name : String) (defaults : TapKey) :
    getVar name [] defaults = defaults.lookup name ∧ getVar name [] [] = none := by
  simp [getVar]

theorem coefficient_key_text (p : Params) :
    coeffText p = if p.coeffBitWidth = 0 then .blank else
      match p.factor with
      | .int64 x => .shiftedSum "int64" (x.toInt / 4294967296) (x.toInt % 4294967296)
      | .uint64 x => .shiftedSum "uint64" ((x.toNat : Int) / 4294967296) ((x.toNat : Int) % 4294967296)
      | .numeric x => .decimal x
      | .small n => .decimal ⟨n, 0⟩ := by
  cases h : p.factor <;> simp [coeffText, h, factorValue, lowWord]

theorem ordered_drawing_key (p : Params) :
    stateArgs p = [("defaults", .emptyCell), ("fir_draw_version", .number "double" 1),
      ("factor", .factor p.tags.factor p.factor),
      ("add_latency", .number p.tags.add p.addLatency),
      ("mult_latency", .number p.tags.mult p.multLatency),
      ("coeff_bit_width", .number p.tags.width p.coeffBitWidth),
      ("coeff_bin_pt", .number p.tags.point p.coeffBinPt),
      ("async", .text p.asyncSetting), ("dbl", .text p.dblSetting),
      ("coeff_text", .expression (coeffText p))] := rfl

theorem cache_hit_iff (hash : TapHash) (old : TapCache) (p : Params) :
    cacheHit hash old p = true ↔
      old.version = some 3 ∧ old.state = some (hash (stateArgs p)) ∧
      old.snapshot = some (stateArgs p) ∧
      (old.parameters.bind (List.lookup "coeff_text")) = some (.expression (coeffText p)) := by
  simp only [cacheHit, Bool.and_eq_true, beq_iff_eq, and_assoc]
  cases old.parameters <;> simp [getVar]

theorem cache_collision_miss (hash : TapHash) (old : TapCache) (p : Params)
    (stale : old.snapshot ≠ some (stateArgs p)) : cacheHit hash old p = false := by
  simp [← Bool.not_eq_true, cache_hit_iff, stale]

theorem saved_state_contract (hash : TapHash) (library : Bool) (p : Params) :
    saveTap hash library p =
      (if library then ⟨none, none, none, some (stateArgs p), true⟩
       else ⟨some 3, some (hash (stateArgs p)), some (stateArgs p), some (stateArgs p), true⟩) ∧
    cacheHit hash (saveTap hash library p) p = !library := by
  cases library <;> simp [saveTap, cacheHit, getVar, stateArgs, List.lookup]

theorem invalidation_contract (old : TapCache) :
    invalidate old =
      if old.parameters = none then old else {old with state := none} := by
  cases old with
  | mk v s k a b => cases a <;> cases s <;> rfl

theorem cache_lifecycle (hash : TapHash) (old : TapCache) (p : Params)
    (library completed : Bool) (plan : DrawPlan) :
    cacheTrace hash old p library completed plan =
      match plan with
      | .reject _ => (old, old)
      | .retain => (old, old)
      | .rebuild _ => (invalidate old, if completed then saveTap hash library p else invalidate old) := by
  cases plan <;> rfl

theorem interrupted_redraw_misses (hash : TapHash) (old : TapCache) (p next : Params)
    (library doubled : Bool) :
    cacheHit hash (cacheTrace hash old p library false (.rebuild doubled)).2 next = false := by
  cases h : old.parameters <;> simp [cacheTrace, invalidation_contract, h, cacheHit]

theorem direct_child_contract (parent name : String) (hits : List SearchHit)
    (matchesTemplate : Nat → Bool) (forceReuse : Bool) :
    reuseChild parent name hits matchesTemplate forceReuse =
      let path := parent ++ "/" ++ name.replace "/" "//"
      match (hits.filterMap fun hit =>
        if hit.block = true ∧ hit.parent = parent then some hit.handle else none).eraseDups with
      | [] => .create path
      | [id] => if matchesTemplate id = true ∨ forceReuse = true then .configure id
        else .replace id path
      | _ => .multiple := by
  have h : (hits.filter fun hit => hit.block && hit.parent == parent).map SearchHit.handle =
      hits.filterMap (fun hit => if hit.block = true ∧ hit.parent = parent then some hit.handle else none) := by
    induction hits with
    | nil => rfl
    | cons a l ih =>
      by_cases hp : a.parent = parent <;> cases hb : a.block <;> simp [hp, hb, ih]
  simp only [reuseChild, h, Bool.or_eq_true]
  all_goals
    generalize List.eraseDups (α := Nat) _ = l
    cases l with
    | nil => rfl
    | cons _ tail => cases tail <;> rfl

theorem direct_child_examples :
    reuseChild "b" "a/b" [⟨true,"root",1⟩, ⟨false,"b",2⟩] (fun _ => true) false =
      .create ("b/" ++ "a/b".replace "/" "//") ∧
    reuseChild "b" "a" [⟨true,"b",7⟩, ⟨true,"b",7⟩] (fun _ => true) false = .configure 7 ∧
    reuseChild "b" "a" [⟨true,"b",7⟩] (fun _ => false) false = .replace 7 ("b/" ++ "a".replace "/" "//") ∧
    reuseChild "b" "a" [⟨true,"b",7⟩] (fun _ => false) true = .configure 7 ∧
    reuseChild "b" "a" [⟨true,"b",7⟩, ⟨true,"b",8⟩] (fun _ => true) true = .multiple := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem plan_contract (mask : String) (hash : TapHash) (old : TapCache) (p : Params) :
    (planPublic mask hash old p, planDouble mask hash old p) =
      if mask ≠ "fir_tap_async" then (.reject .wrongMaskType, .reject .wrongMaskType)
      else match wordError p with
      | some e => (.reject e, .reject e)
      | none =>
        if cacheHit hash old p then (.retain, .retain)
        else if p.dblSetting = "on" then (.rebuild true, .rebuild true)
        else (.rebuild false, .reject .directDoubleOnSingle) := by
  by_cases hm : mask = "fir_tap_async"
  · by_cases hd : p.dblSetting = "on" <;> cases he : wordError p <;> cases hh : cacheHit hash old p <;>
      simp [planPublic, planDouble, planTap, hm, hd, he, hh]
  · simp [planPublic, planDouble, hm]

theorem scalar_key_lookup (p : Params) :
    getVar "factor" (stateArgs p) [] = some (.factor p.tags.factor p.factor) ∧
    getVar "add_latency" (stateArgs p) [] = some (.number p.tags.add p.addLatency) ∧
    getVar "mult_latency" (stateArgs p) [] = some (.number p.tags.mult p.multLatency) ∧
    getVar "coeff_bit_width" (stateArgs p) [] = some (.number p.tags.width p.coeffBitWidth) ∧
    getVar "coeff_bin_pt" (stateArgs p) [] = some (.number p.tags.point p.coeffBinPt) ∧
    getVar "async" (stateArgs p) [] = some (.text p.asyncSetting) ∧
    getVar "dbl" (stateArgs p) [] = some (.text p.dblSetting) := by
  simp [getVar, stateArgs, List.lookup]

theorem public_dispatch (mask : String) (hash : TapHash) (old : TapCache) (p : Params) :
    planPublic mask hash old p =
      if p.dblSetting = "on" then planDouble mask hash old p
      else if mask = "fir_tap_async" then planTap false hash old p else .reject .wrongMaskType := by
  by_cases hm : mask = "fir_tap_async" <;> simp [planPublic, planDouble, hm]

variable (mask : String) (hash : TapHash) (old : TapCache) (existing : Resolved)
  (p : Params) (q : Policies)

theorem frontend_wrong_mask_precedes_cache (h : mask ≠ "fir_tap_async") :
    resolveFrontend mask hash old existing p q = .error .wrongMaskType ∧
    resolveDoubleFrontend mask hash old existing p q = .error .wrongMaskType := by
  simp [resolveFrontend, resolveDoubleFrontend, planPublic, planDouble, h, finishTap]

theorem validation_precedes_cache (e : ResolveError) (h : wordError p = some e) :
    resolveFrontend "fir_tap_async" hash old existing p q = .error e ∧
    resolveDoubleFrontend "fir_tap_async" hash old existing p q = .error e := by
  by_cases hd : p.dblSetting = "on" <;>
    simp [resolveFrontend, resolveDoubleFrontend, planPublic, planDouble, planTap, h, hd, finishTap]

theorem frontend_cache_preserves_existing (hv : wordError p = none)
    (hit : cacheHit hash old p = true) :
    resolveFrontend "fir_tap_async" hash old existing p q = .ok existing ∧
    resolveDoubleFrontend "fir_tap_async" hash old existing p q = .ok existing := by
  by_cases hd : p.dblSetting = "on" <;>
    simp [resolveFrontend, resolveDoubleFrontend, planPublic, planDouble, planTap, hv, hit, hd, finishTap]

theorem frontend_rebuild (miss : cacheHit hash old p = false) :
    resolveFrontend "fir_tap_async" hash old existing p q = resolve p q ∧
    resolveDoubleFrontend "fir_tap_async" hash old existing p q = resolveDouble p q := by
  by_cases hd : p.dblSetting = "on" <;> cases he : wordError p <;>
    simp [resolveFrontend, resolveDoubleFrontend, planPublic, planDouble, planTap, miss, hd, he,
      resolve, resolveDouble, finishTap]

theorem direct_double_frontend_rejection (hv : wordError p = none)
    (miss : cacheHit hash old p = false) (hd : p.dblSetting ≠ "on") :
    resolveDoubleFrontend "fir_tap_async" hash old existing p q = .error .directDoubleOnSingle :=
  (frontend_rebuild hash old existing p q miss).2.trans (direct_double_rejection p q hv hd)

/-- Joint public and direct result, in source order. The paired equations
    for validation, cache identity and concrete configuration expand the guards. -/
theorem entry_configuration_coverage :
    (resolveFrontend mask hash old existing p q, resolveDoubleFrontend mask hash old existing p q) =
      if mask ≠ "fir_tap_async" then (.error .wrongMaskType, .error .wrongMaskType)
      else match wordError p with
      | some e => (.error e, .error e)
      | none =>
        if cacheHit hash old p then (.ok existing, .ok existing)
        else (resolve p q, if p.dblSetting = "on" then resolve p q else .error .directDoubleOnSingle) := by
  by_cases hm : mask = "fir_tap_async"
  · subst mask
    cases hv : wordError p with
    | some e =>
      obtain ⟨a,b⟩ := validation_precedes_cache hash old existing p q e hv
      simp [a,b]
    | none =>
      cases hit : cacheHit hash old p with
      | true =>
        obtain ⟨a,b⟩ := frontend_cache_preserves_existing hash old existing p q hv hit
        simp [a,b]
      | false =>
        obtain ⟨a,b⟩ := frontend_rebuild hash old existing p q hit
        by_cases hd : p.dblSetting = "on" <;> simp [a,b,resolve,resolveDouble,hd,hv]
  · obtain ⟨a,b⟩ := frontend_wrong_mask_precedes_cache mask hash old existing p q hm
    simp [hm,a,b]

theorem enable_synchronous (c : Config) (dv : Nat → Bool) (t : Nat)
    (h : c.asyncOps = false) : enable c dv t = true := by
  simp [enable, h]

theorem enable_asynchronous (c : Config) (dv : Nat → Bool) (t : Nat)
    (h : c.asyncOps = true) : enable c dv t = dv t := by
  simp [enable, h]

theorem enable_all_true (c : Config) : enable c (fun _ => true) = (fun _ => true) := by
  funext t
  simp [enable]

theorem pipeState_function_contract (initial : PipeState α) (en : Nat → Bool)
    (input : Nat → α) (t : Nat) :
    pipeState initial en input t =
      (fun k => historyRead initial input (serviceHistory en t) k) := by
  funext k
  exact pipeState_contract initial en input t k

def stateSpec (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : ExecutionState :=
  { bypass := fun k => historyRead initial.bypass input (serviceHistory (enable c dv) t) k,
    adder := if c.doubled then some (fun k => historyRead initial.adder
      (fun n => specAddFrame c (input n)) (serviceHistory (enable c dv) t) k) else none,
    multiplier := fun k => historyRead initial.multiplier
      (fun n => specMulPair c (specPreAdder c initial dv input n))
      (serviceHistory (enable c dv) t) k }

theorem stateAt_contract (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    stateAt c initial dv input t = stateSpec c initial dv input t := by
  simp [stateAt, stateSpec, pipeState_function_contract, addFrame_eq_specAddFrame,
    mulPair_eq_specMulPair, preAdder_eq_specPreAdder]

theorem stateAt_initial (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) :
    (stateAt c initial dv input 0).bypass = initial.bypass ∧
    (stateAt c initial dv input 0).multiplier = initial.multiplier ∧
    (stateAt c initial dv input 0).adder =
      (if c.doubled then some initial.adder else none) := by
  simp [stateAt, pipeState]

theorem stateAt_hold (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) (h : enable c dv t = false) :
    stateAt c initial dv input (t + 1) = stateAt c initial dv input t := by
  simp [stateAt, pipeState, h]

theorem stateAt_load (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) (h : enable c dv t = true) :
    stateAt c initial dv input (t + 1) =
      { bypass := pipeShift (stateAt c initial dv input t).bypass (input t),
        adder := if c.doubled then some (pipeShift
          (pipeState initial.adder (enable c dv) (fun n => addFrame c (input n)) t)
          (addFrame c (input t))) else none,
        multiplier := pipeShift (stateAt c initial dv input t).multiplier
          (mulPair c (preAdder c initial dv input t)) } := by
  simp [stateAt, pipeState, h]

/-- Grouping same-enable scalar registers into records does not add a primitive
assumption: every represented lane is exactly its own scalar pipeline. -/
theorem execute_parallel_children (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    (execute c initial dv input t).bypass.a =
      pipeOut 1 (fun k => (initial.bypass k).a) (enable c dv) (fun n => (input n).a) t ∧
    (execute c initial dv input t).bypass.b =
      pipeOut 1 (fun k => (initial.bypass k).b) (enable c dv) (fun n => (input n).b) t ∧
    (execute c initial dv input t).bypass.c =
      pipeOut 1 (fun k => (initial.bypass k).c) (enable c dv) (fun n => (input n).c) t ∧
    (execute c initial dv input t).bypass.d =
      pipeOut 1 (fun k => (initial.bypass k).d) (enable c dv) (fun n => (input n).d) t ∧
    (execute c initial dv input t).arithmetic.real =
      pipeOut c.multLatency (fun k => (initial.multiplier k).real) (enable c dv)
        (fun n => mul c.policies.realLane.multPrecision c.coefficient
          (preAdder c initial dv input n).real) t ∧
    (execute c initial dv input t).arithmetic.imag =
      pipeOut c.multLatency (fun k => (initial.multiplier k).imag) (enable c dv)
        (fun n => mul c.policies.imagLane.multPrecision c.coefficient
          (preAdder c initial dv input n).imag) t := by
  exact ⟨(pipeOut_map Frame.a 1 initial.bypass (enable c dv) input t).symm,
    (pipeOut_map Frame.b 1 initial.bypass (enable c dv) input t).symm,
    (pipeOut_map Frame.c 1 initial.bypass (enable c dv) input t).symm,
    (pipeOut_map Frame.d 1 initial.bypass (enable c dv) input t).symm,
    (pipeOut_map Pair.real c.multLatency initial.multiplier (enable c dv)
      (fun n => mulPair c (preAdder c initial dv input n)) t).symm,
    (pipeOut_map Pair.imag c.multLatency initial.multiplier (enable c dv)
      (fun n => mulPair c (preAdder c initial dv input n)) t).symm⟩

theorem preAdder_parallel_children (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) (hd : c.doubled = true) :
    (preAdder c initial dv input t).real =
      pipeOut c.addLatency (fun k => (initial.adder k).real) (enable c dv)
        (fun n => add c.policies.realLane.addPrecision (input n).a
          (secondOperand c.policies.realLane (input n).c)) t ∧
    (preAdder c initial dv input t).imag =
      pipeOut c.addLatency (fun k => (initial.adder k).imag) (enable c dv)
        (fun n => add c.policies.imagLane.addPrecision (input n).b
          (secondOperand c.policies.imagLane (input n).d)) t := by
  simp only [preAdder, hd, ↓reduceIte]
  exact ⟨(pipeOut_map Pair.real c.addLatency initial.adder (enable c dv)
    (fun n => addFrame c (input n)) t).symm,
    (pipeOut_map Pair.imag c.addLatency initial.adder (enable c dv)
    (fun n => addFrame c (input n)) t).symm⟩

def effectiveAddDepth (c : Config) : Nat := if c.doubled then c.addLatency else 0

def foldedInput (c : Config) (x : Frame) : Pair :=
  if c.doubled then addFrame c x else directPair x

/-- The first segment consists of mapped adder startup values, followed by the
independently initialized multiplier registers. -/
def combinedInitial (c : Config) (initial : Initial) : PipeState Pair :=
  if c.doubled then
    pipeConcatInit c.addLatency (fun k => mulPair c (initial.adder k)) initial.multiplier
  else initial.multiplier

theorem mapped_preAdder_pipeline (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) :
    (fun n => mulPair c (preAdder c initial dv input n)) =
      pipeOut (effectiveAddDepth c) (fun k => mulPair c (initial.adder k))
        (enable c dv) (fun n => mulPair c (foldedInput c (input n))) := by
  funext t
  cases hd : c.doubled with
  | false => simp [preAdder, effectiveAddDepth, foldedInput, pipeOut, hd]
  | true =>
      simpa [preAdder, effectiveAddDepth, foldedInput, hd] using
        (pipeOut_map (mulPair c) c.addLatency initial.adder (enable c dv)
          (fun n => addFrame c (input n)) t).symm

theorem execute_arithmetic_flatten (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    (execute c initial dv input t).arithmetic =
      pipeOut (arithmeticDelay c) (combinedInitial c initial) (enable c dv)
        (fun n => mulPair c (foldedInput c (input n))) t := by
  change pipeOut c.multLatency initial.multiplier (enable c dv)
    (fun n => mulPair c (preAdder c initial dv input n)) t = _
  rw [mapped_preAdder_pipeline]
  have hc := pipeOut_compose (effectiveAddDepth c) c.multLatency
    (fun k => mulPair c (initial.adder k)) initial.multiplier (enable c dv)
    (fun n => mulPair c (foldedInput c (input n))) t
  cases hd : c.doubled <;>
    simpa [effectiveAddDepth, arithmeticDelay, combinedInitial, pipeConcatInit, hd] using hc

theorem adderOrigin_pipeline (c : Config) (dv : Nat → Bool) :
    adderOrigin c dv = pipeOut (effectiveAddDepth c) (fun _ => none) (enable c dv) some := by
  funext t
  cases hd : c.doubled <;> simp [adderOrigin, effectiveAddDepth, pipeOut, hd]

theorem origins_arithmetic (c : Config) (dv : Nat → Bool) (t : Nat) :
    (origins c dv t).arithmetic = pipeOrigin (arithmeticDelay c) (enable c dv) t := by
  change pipeOut c.multLatency (fun _ => none) (enable c dv) (adderOrigin c dv) t = _
  rw [adderOrigin_pipeline, pipeOut_compose]
  simp [pipeOrigin, arithmeticDelay, effectiveAddDepth]

theorem origins_bypass (c : Config) (dv : Nat → Bool) (t : Nat) :
    (origins c dv t).bypass = pipeOrigin 1 (enable c dv) t := rfl

theorem arithmetic_origin_value (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t n : Nat)
    (h : (origins c dv t).arithmetic = some n) :
    (execute c initial dv input t).arithmetic = mulPair c (foldedInput c (input n)) := by
  rw [execute_arithmetic_flatten]
  rw [origins_arithmetic] at h
  cases hd : arithmeticDelay c with
  | zero =>
      simp only [hd] at h ⊢
      have hn : t = n := by simpa [pipeOrigin, pipeOut] using h
      simp [pipeOut, hn]
  | succ d =>
      simp only [hd] at h ⊢
      exact pipeOut_origin d (combinedInitial c initial) (enable c dv) _ t n h

theorem bypass_origin_value (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t n : Nat) (h : (origins c dv t).bypass = some n) :
    (execute c initial dv input t).bypass = input n := by
  exact pipeOut_origin 0 initial.bypass (enable c dv) input t n h

theorem delivered_real_range (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t n : Nat)
    (ho : (origins c dv t).arithmetic = some n) (hp : c.policies.realLane.multFull = false) :
    (WordFormat.mk 18 17 c.policies.realLane.multSigned).Contains
      (execute c initial dv input t).arithmetic.real.code ∧
    (execute c initial dv input t).arithmetic.real.point = 17 := by
  rw [arithmetic_origin_value c initial dv input t n ho]
  exact mulPair_real_quantized_range c _ hp

theorem delivered_imag_range (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t n : Nat)
    (ho : (origins c dv t).arithmetic = some n) (hp : c.policies.imagLane.multFull = false) :
    (WordFormat.mk 18 17 c.policies.imagLane.multSigned).Contains
      (execute c initial dv input t).arithmetic.imag.code ∧
    (execute c initial dv input t).arithmetic.imag.point = 17 := by
  rw [arithmetic_origin_value c initial dv input t n ho]
  exact mulPair_imag_quantized_range c _ hp

theorem arithmetic_identity (c : Config) (dv : Nat → Bool) (d t n : Nat)
    (hd : arithmeticDelay c = d + 1) (h : (origins c dv t).arithmetic = some n) :
    enable c dv n = true ∧ n < t ∧
      serviceCount (enable c dv) t = serviceCount (enable c dv) n + (d + 1) := by
  rw [origins_arithmetic, hd] at h
  exact pipeOrigin_identity d (enable c dv) t n h

theorem bypass_identity (c : Config) (dv : Nat → Bool) (t n : Nat)
    (h : (origins c dv t).bypass = some n) :
    enable c dv n = true ∧ n < t ∧
      serviceCount (enable c dv) t = serviceCount (enable c dv) n + 1 := by
  exact pipeOrigin_identity 0 (enable c dv) t n h

theorem arithmetic_progress (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (d n t : Nat) (hd : arithmeticDelay c = d + 1)
    (hen : enable c dv n = true) (hnt : n < t)
    (hc : serviceCount (enable c dv) t = serviceCount (enable c dv) n + (d + 1)) :
    (origins c dv t).arithmetic = some n ∧
    (execute c initial dv input t).arithmetic = mulPair c (foldedInput c (input n)) := by
  have ho : (origins c dv t).arithmetic = some n := by
    rw [origins_arithmetic, hd]
    exact pipeOrigin_progress d (enable c dv) n t hen hnt hc
  exact ⟨ho, arithmetic_origin_value c initial dv input t n ho⟩

theorem bypass_progress (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (n t : Nat) (hen : enable c dv n = true) (hnt : n < t)
    (hc : serviceCount (enable c dv) t = serviceCount (enable c dv) n + 1) :
    (origins c dv t).bypass = some n ∧ (execute c initial dv input t).bypass = input n := by
  have ho := pipeOrigin_progress 0 (enable c dv) n t hen hnt hc
  exact ⟨ho, bypass_origin_value c initial dv input t n ho⟩

theorem arithmetic_no_duplication (c : Config) (dv : Nat → Bool) (d s t n : Nat)
    (hd : arithmeticDelay c = d + 1)
    (hs : (origins c dv s).arithmetic = some n)
    (ht : (origins c dv t).arithmetic = some n) :
    serviceCount (enable c dv) s = serviceCount (enable c dv) t := by
  rw [origins_arithmetic, hd] at hs ht
  exact pipeOrigin_no_duplication d (enable c dv) s t n hs ht

theorem arithmetic_order (c : Config) (dv : Nat → Bool) (d s t n m : Nat)
    (hd : arithmeticDelay c = d + 1)
    (hs : (origins c dv s).arithmetic = some n)
    (ht : (origins c dv t).arithmetic = some m)
    (hc : serviceCount (enable c dv) s < serviceCount (enable c dv) t) : n < m := by
  rw [origins_arithmetic, hd] at hs ht
  exact pipeOrigin_order d (enable c dv) s t n m hs ht hc

theorem bypass_no_duplication (c : Config) (dv : Nat → Bool) (s t n : Nat)
    (hs : (origins c dv s).bypass = some n)
    (ht : (origins c dv t).bypass = some n) :
    serviceCount (enable c dv) s = serviceCount (enable c dv) t := by
  exact pipeOrigin_no_duplication 0 (enable c dv) s t n hs ht

theorem bypass_order (c : Config) (dv : Nat → Bool) (s t n m : Nat)
    (hs : (origins c dv s).bypass = some n)
    (ht : (origins c dv t).bypass = some m)
    (hc : serviceCount (enable c dv) s < serviceCount (enable c dv) t) : n < m := by
  exact pipeOrigin_order 0 (enable c dv) s t n m hs ht hc

theorem arithmetic_startup (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (d t : Nat) (hd : arithmeticDelay c = d + 1)
    (hc : serviceCount (enable c dv) t ≤ d) :
    (origins c dv t).arithmetic = none ∧
    (execute c initial dv input t).arithmetic =
      combinedInitial c initial (d - serviceCount (enable c dv) t) := by
  constructor
  · rw [origins_arithmetic, hd]
    exact (pipeOrigin_startup_iff d (enable c dv) t).2 hc
  · rw [execute_arithmetic_flatten, hd]
    exact pipeOut_startup d (combinedInitial c initial) (enable c dv) _ t hc

theorem arithmetic_zero_delay (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) (hd : arithmeticDelay c = 0) :
    (origins c dv t).arithmetic = some t ∧
    (execute c initial dv input t).arithmetic = mulPair c (foldedInput c (input t)) := by
  simp [origins_arithmetic, execute_arithmetic_flatten, hd, pipeOrigin, pipeOut]

theorem arithmetic_hold (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (d t : Nat) (hd : arithmeticDelay c = d + 1)
    (he : enable c dv t = false) :
    (execute c initial dv input (t + 1)).arithmetic =
      (execute c initial dv input t).arithmetic := by
  rw [execute_arithmetic_flatten, execute_arithmetic_flatten, hd]
  exact pipeOut_hold d (combinedInitial c initial) (enable c dv) _ t he

theorem bypass_hold (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) (he : enable c dv t = false) :
    (execute c initial dv input (t + 1)).bypass = (execute c initial dv input t).bypass := by
  exact pipeOut_hold 0 initial.bypass (enable c dv) input t he

theorem pipeOut_always_exact (depth : Nat) (initial : PipeState α) (input : Nat → α)
    (n : Nat) : pipeOut depth initial (fun _ => true) input (n + depth) = input n := by
  cases depth with
  | zero => rfl
  | succ d => simpa [Nat.add_assoc] using pipeOut_always_delivery d initial input n

theorem pipeOrigin_always_exact (depth n : Nat) :
    pipeOrigin depth (fun _ => true) (n + depth) = some n := by
  cases depth with
  | zero => rfl
  | succ d => simpa [Nat.add_assoc] using pipeOrigin_always_delivery d n

/-- Every configured latency is productive. Continuous service is an explicit,
satisfiable input-side witness, independent of all payloads and initial states. -/
theorem arithmetic_always_delivery (c : Config) (initial : Initial)
    (input : Nat → Frame) (n : Nat) :
    (origins c (fun _ => true) (n + arithmeticDelay c)).arithmetic = some n ∧
    (execute c initial (fun _ => true) input (n + arithmeticDelay c)).arithmetic =
      mulPair c (foldedInput c (input n)) := by
  constructor
  · rw [origins_arithmetic, enable_all_true]
    exact pipeOrigin_always_exact (arithmeticDelay c) n
  · rw [execute_arithmetic_flatten, enable_all_true]
    exact pipeOut_always_exact (arithmeticDelay c) (combinedInitial c initial) _ n

theorem bypass_always_delivery (c : Config) (initial : Initial)
    (input : Nat → Frame) (n : Nat) :
    (origins c (fun _ => true) (n + 1)).bypass = some n ∧
    (execute c initial (fun _ => true) input (n + 1)).bypass = input n := by
  constructor
  · change pipeOrigin 1 (enable c (fun _ => true)) (n + 1) = _
    rw [enable_all_true]
    exact pipeOrigin_always_exact 1 n
  · change pipeOut 1 initial.bypass (enable c (fun _ => true)) input (n + 1) = _
    rw [enable_all_true]
    exact pipeOut_always_exact 1 initial.bypass input n

theorem preAdder_prefix (c : Config) (initial : Initial) (dv dv' : Nat → Bool)
    (input input' : Nat → Frame) (t : Nat)
    (he : ∀ n, n < t → dv n = dv' n)
    (hx : ∀ n, n ≤ t → input n = input' n) :
    preAdder c initial dv input t = preAdder c initial dv' input' t := by
  cases hd : c.doubled with
  | false => simp [preAdder, hd, hx t (by omega)]
  | true =>
      simp only [preAdder, hd, ↓reduceIte]
      apply pipeOut_prefix
      · intro n hn
        simp [enable, he n hn]
      · intro n hn
        rw [hx n hn]

theorem Output.ext_fields (x y : Output) (hb : x.bypass = y.bypass)
    (ha : x.arithmetic = y.arithmetic) : x = y := by
  cases x
  cases y
  cases hb
  cases ha
  rfl

theorem execute_prefix (c : Config) (initial : Initial) (dv dv' : Nat → Bool)
    (input input' : Nat → Frame) (t : Nat)
    (he : ∀ n, n < t → dv n = dv' n)
    (hx : ∀ n, n ≤ t → input n = input' n) :
    execute c initial dv input t = execute c initial dv' input' t := by
  have he' : ∀ n, n < t → enable c dv n = enable c dv' n := by
    intro n hn
    simp [enable, he n hn]
  apply Output.ext_fields
  · exact pipeOut_prefix 1 initial.bypass (enable c dv) (enable c dv') input input' t he' hx
  · change pipeOut c.multLatency initial.multiplier (enable c dv)
        (fun n => mulPair c (preAdder c initial dv input n)) t =
      pipeOut c.multLatency initial.multiplier (enable c dv')
        (fun n => mulPair c (preAdder c initial dv' input' n)) t
    apply pipeOut_prefix _ _ _ _ _ _ _ he'
    intro n hn
    rw [preAdder_prefix c initial dv dv' input input' n
      (fun k hk => he k (by omega)) (fun k hk => hx k (by omega))]

/-- The record representation has spare `c`/`d` fields in single mode; they are
unobservable. Arbitrarily changing them over an unbounded history changes none
of the four actual public outputs. -/
theorem single_public_independent_of_extra_lanes (c : Config) (initial : Initial)
    (dv : Nat → Bool) (input input' : Nat → Frame) (t : Nat)
    (hd : c.doubled = false)
    (ha : ∀ n, (input n).a = (input' n).a)
    (hb : ∀ n, (input n).b = (input' n).b) :
    publicValues c (execute c initial dv input t) =
      publicValues c (execute c initial dv input' t) := by
  have hxa : (fun n => (input n).a) = (fun n => (input' n).a) := funext ha
  have hxb : (fun n => (input n).b) = (fun n => (input' n).b) := funext hb
  have left := execute_parallel_children c initial dv input t
  have right := execute_parallel_children c initial dv input' t
  have hba : (execute c initial dv input t).bypass.a =
      (execute c initial dv input' t).bypass.a := by
    rw [left.1, right.1, hxa]
  have hbb : (execute c initial dv input t).bypass.b =
      (execute c initial dv input' t).bypass.b := by
    rw [left.2.1, right.2.1, hxb]
  have hmul : (fun n => mulPair c (preAdder c initial dv input n)) =
      (fun n => mulPair c (preAdder c initial dv input' n)) := by
    funext n
    simp [preAdder, directPair, hd, ha n, hb n]
  have harith : (execute c initial dv input t).arithmetic =
      (execute c initial dv input' t).arithmetic := by
    change pipeOut c.multLatency initial.multiplier (enable c dv)
        (fun n => mulPair c (preAdder c initial dv input n)) t =
      pipeOut c.multLatency initial.multiplier (enable c dv)
        (fun n => mulPair c (preAdder c initial dv input' n)) t
    rw [hmul]
  simp [publicValues, hd, hba, hbb, harith]

theorem runFamily_prefix (resolved : Resolved) (initial : Initial) (dv dv' : Nat → Bool)
    (input input' : Nat → Frame) (t : Nat)
    (he : ∀ n, n < t → dv n = dv' n)
    (hx : ∀ n, n ≤ t → input n = input' n) :
    runFamily resolved initial dv input t = runFamily resolved initial dv' input' t := by
  cases resolved with
  | empty => rfl
  | active c => simp [runFamily, execute_prefix c initial dv dv' input input' t he hx]

theorem publicValues_shape (c : Config) (output : Output) :
    (publicValues c output).length = (outputPorts c).length := by
  cases hd : c.doubled <;> simp [publicValues, outputPorts, hd]

theorem public_port_counts (c : Config) :
    (inputPorts c).length = (if c.doubled then 4 else 2) + (if c.asyncOps then 1 else 0) ∧
    (outputPorts c).length = (if c.doubled then 6 else 4) := by
  cases hd : c.doubled <;> cases ha : c.asyncOps <;>
    simp [inputPorts, outputPorts, hd, ha]

theorem no_reset_ready_or_valid_ports (c : Config) :
    "reset" ∉ inputPorts c ∧ "rst" ∉ inputPorts c ∧
    "ready" ∉ inputPorts c ∧ "dv_out" ∉ outputPorts c ∧
    "valid" ∉ outputPorts c ∧ "ready" ∉ outputPorts c := by
  cases hd : c.doubled <;> cases ha : c.asyncOps <;>
    simp [inputPorts, outputPorts, hd, ha]

theorem empty_family_contract (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    runFamily .empty initial dv input t = [] ∧
    (resolvedGraph .empty).inputs = [] ∧ (resolvedGraph .empty).outputs = [] ∧
    (resolvedGraph .empty).children = [] ∧ (resolvedGraph .empty).wires = [] := by
  simp [runFamily, resolvedGraph]

theorem runFamily_shape (resolved : Resolved) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    (runFamily resolved initial dv input t).length = (resolvedGraph resolved).outputs.length := by
  cases resolved with
  | empty => rfl
  | active c => exact publicValues_shape c _

theorem graph_public_ports (c : Config) :
    (graph c).inputs = inputPorts c ∧ (graph c).outputs = outputPorts c := ⟨rfl, rfl⟩

theorem graph_child_and_wire_counts (c : Config) :
    let extra := match c.drive with | .words _ => 4 | _ => 0
    (graph c).children.length = extra + (if c.doubled then 9 else 5) ∧
    (graph c).wires.length = extra + (if c.doubled then 18 else 10) +
      (if c.asyncOps then (if c.doubled then 4 else 2) +
        (if 0 < c.multLatency then 2 else 0) +
        (if c.doubled && 0 < c.addLatency then 2 else 0) else 0) := by
  have cn : (coefficientNodes c).length = (match c.drive with | .words _ => 4 | _ => 0) + 1 := by
    cases h : c.drive <;> simp [coefficientNodes, h]
  have cw : (coefficientWires c).length = (match c.drive with | .words _ => 4 | _ => 0) := by
    cases h : c.drive <;> simp [coefficientWires, h]
  cases hd : c.doubled <;> cases ha : c.asyncOps <;>
    simp [graph, enableWires, singleWires, doubleWires, hd, ha, cn, cw, apply_ite List.length,
      Nat.add_assoc] <;> omega

theorem graph_single_wiring (c : Config) (h : c.doubled = false) :
    (graph c).wires = coefficientWires c ++ singleWires (coeffPort c) ++ enableWires c := by
  simp [graph, h]

theorem graph_double_wiring (c : Config) (h : c.doubled = true) :
    (graph c).wires = coefficientWires c ++ doubleWires (coeffPort c) ++ enableWires c := by
  simp [graph, h]

theorem all_children_common_enable (c : Config) (name : String) :
    (registerNode c name).parameters = [("en", if c.asyncOps then "on" else "off")] ∧
    ("en", if c.asyncOps = true ∧ c.multLatency ≠ 0 then "on" else "off") ∈
      (multiplierNode c name).parameters ∧
    ("en", if c.asyncOps = true ∧ c.addLatency ≠ 0 then "on" else "off") ∈
      (adderNode c name).parameters := by
  simp [registerNode, enSetting, multiplierNode, adderNode, arithmeticEn, Nat.pos_iff_ne_zero]

/-- Independent public interface and value order. -/
theorem public_order (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    let y := spec c initial dv input t
    (resolvedGraph (.active c)).inputs =
      (if c.doubled then ["a","b","c","d"] else ["a","b"]) ++
        (if c.asyncOps then ["dv_in"] else []) ∧
    (resolvedGraph (.active c)).outputs =
      (if c.doubled then ["a_out","b_out","c_out","d_out","real","imag"]
       else ["a_out","b_out","real","imag"]) ∧
    runFamily (.active c) initial dv input t =
      [y.bypass.a, y.bypass.b] ++ (if c.doubled then [y.bypass.c, y.bypass.d] else []) ++
        [y.arithmetic.real, y.arithmetic.imag] := by
  cases hd : c.doubled <;>
    simp [resolvedGraph, graph, inputPorts, outputPorts, runFamily, publicValues, execute_eq_spec, hd]

/-- All coefficient nodes and all internal edges, with the exact shared
    multiplier source. Parameters are stated independently of node builders. -/
theorem coefficient_inventory (c : Config) :
    (coefficientNodes c, coefficientWires c, coeffPort c) =
      match c.drive with
      | .words n =>
        ([⟨"coeff_high", "xbsIndex_r4/Constant",
          [("gui_display_data_type","Fixed-point"), ("const", toString (n / 4294967296 % 8589934592)),
           ("arith_type","Unsigned"), ("n_bits","33"), ("bin_pt","0"), ("explicit_period","on")]⟩,
          ⟨"coeff_low", "xbsIndex_r4/Constant",
          [("gui_display_data_type","Fixed-point"), ("const", toString (n % 4294967296)),
           ("arith_type","Unsigned"), ("n_bits","32"), ("bin_pt","0"), ("explicit_period","on")]⟩,
          ⟨"coeff_concat","xbsIndex_r4/Concat",[("num_inputs","2")]⟩,
          ⟨"coeff_signed","xbsIndex_r4/Reinterpret",
           [("force_arith_type","on"), ("arith_type","Signed  (2's comp)"),
            ("force_bin_pt","on"), ("bin_pt","0")]⟩,
          ⟨"coeff_format","xbsIndex_r4/Convert",
           [("arith_type","Signed  (2's comp)"), ("n_bits","coeff_bit_width"), ("bin_pt","coeff_bin_pt"),
            ("quantization","Round  (unbiased: +/- Inf)"), ("overflow","Saturate"), ("latency","0")]⟩],
         [("coeff_high/1","coeff_concat/1"), ("coeff_low/1","coeff_concat/2"),
          ("coeff_concat/1","coeff_signed/1"), ("coeff_signed/1","coeff_format/1")],
         "coeff_format/1")
      | _ =>
        ([⟨if c.doubled then "coefficient" else "Constant", "xbsIndex_r4/Constant",
          [("gui_display_data_type","Fixed-point"), ("arith_type","Signed (2's comp)"),
           ("const", if c.drive = .plain then "factor" else "double(factor)"),
           ("n_bits","coeff_bit_width"), ("bin_pt","coeff_bin_pt"), ("explicit_period","on")]⟩],
         [], if c.doubled then "coefficient/1" else "Constant/1") := by
  cases h : c.drive <;> simp only [coefficientNodes, constantNode, coefficientWires, coeffPort, h] <;> rfl

theorem active_children (c : Config) :
    let reg := fun name => Node.mk name "xbsIndex_r4/Register" [("en", if c.asyncOps then "on" else "off")]
    let mulNode := fun name => Node.mk name "xbsIndex_r4/Mult"
      [("n_bits","18"), ("bin_pt","17"), ("latency","mult_latency"), ("use_behavioral_HDL","on"),
       ("use_rpm","off"), ("placement_style","Rectangular shape"),
       ("en", if c.asyncOps = true ∧ c.multLatency ≠ 0 then "on" else "off")]
    let addNode := fun name => Node.mk name "xbsIndex_r4/AddSub"
      [("latency","add_latency"), ("arith_type","Signed  (2's comp)"), ("n_bits","18"),
       ("bin_pt","16"), ("use_behavioral_HDL","on"), ("use_rpm","on"),
       ("en", if c.asyncOps = true ∧ c.addLatency ≠ 0 then "on" else "off")]
    (resolvedGraph (.active c)).children = coefficientNodes c ++
      [mulNode "Mult0", mulNode "Mult1", reg "Register0", reg "Register1"] ++
      (if c.doubled then [reg "Register2", reg "Register3", addNode "AddSub0", addNode "AddSub1"]
       else []) := by
  simp only [resolvedGraph, graph, registerNode, multiplierNode, adderNode, enSetting,
    arithmeticEn, Bool.and_eq_true, decide_eq_true_eq, Nat.pos_iff_ne_zero]

theorem active_connections (c : Config) :
    let k := coeffPort c
    (resolvedGraph (.active c)).wires = coefficientWires c ++
      (if c.doubled then
        [("d/1","AddSub1/2"), ("d/1","Register3/1"), ("c/1","AddSub0/2"), ("c/1","Register2/1"),
         ("b/1","AddSub1/1"), ("b/1","Register1/1"), ("a/1","AddSub0/1"), ("a/1","Register0/1"),
         ("Register0/1","a_out/1"), ("Register1/1","b_out/1"), ("Register2/1","c_out/1"),
         (k,"Mult0/1"), (k,"Mult1/1"), ("Register3/1","d_out/1"), ("AddSub0/1","Mult0/2"),
         ("Mult0/1","real/1"), ("AddSub1/1","Mult1/2"), ("Mult1/1","imag/1")]
       else
        [("b/1","Mult1/2"), ("b/1","Register1/1"), ("a/1","Mult0/2"), ("a/1","Register0/1"),
         (k,"Mult1/1"), (k,"Mult0/1"), ("Mult0/1","real/1"), ("Mult1/1","imag/1"),
         ("Register0/1","a_out/1"), ("Register1/1","b_out/1")]) ++
      ((if c.asyncOps then [("dv_in/1","Register0/2"), ("dv_in/1","Register1/2")] else []) ++
       (if c.asyncOps = true ∧ c.doubled then [("dv_in/1","Register2/2"), ("dv_in/1","Register3/2")] else []) ++
       (if c.asyncOps = true ∧ c.multLatency ≠ 0 then [("dv_in/1","Mult0/3"), ("dv_in/1","Mult1/3")] else []) ++
       (if c.asyncOps = true ∧ c.doubled = true ∧ c.addLatency ≠ 0 then
          [("dv_in/1","AddSub0/3"), ("dv_in/1","AddSub1/3")] else [])) := by
  cases ha : c.asyncOps <;>
    simp [resolvedGraph, graph, singleWires, doubleWires, enableWires, ha, Nat.pos_iff_ne_zero]

def witnessFrame : Frame := ⟨⟨2, 0⟩, ⟨-1, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩⟩

def zeroInitial : Initial :=
  { bypass := fun _ => ⟨zeroAt 0, zeroAt 0, zeroAt 0, zeroAt 0⟩,
    adder := fun _ => ⟨zeroAt 0, zeroAt 0⟩,
    multiplier := fun _ => ⟨zeroAt 0, zeroAt 0⟩ }

def witnessParams (doubled asynchronous : Bool) (a m : Nat) : Params :=
  { factor := .numeric ⟨-3, 0⟩, addLatency := a, multLatency := m, coeffBitWidth := 8,
    coeffBinPt := 0, asyncSetting := if asynchronous then "on" else "off",
    dblSetting := if doubled then "on" else "off" }

def witnessConfig (doubled asynchronous : Bool) (a m : Nat) : Config :=
  { asyncOps := asynchronous, doubled := doubled,
    addLatency := if doubled then a else 0, multLatency := m,
    coeffFormat := ⟨8, 0, true⟩, coefficient := ⟨-3, 0⟩, policies := exactPolicies }

theorem witness_coefficient_exact :
    applyPrecision (.quantized ⟨8, 0, true⟩ .nearestEven .saturate) ⟨-3, 0⟩ = ⟨-3, 0⟩ := by
  decide

theorem makeConfig_witness (doubled asynchronous : Bool) (a m : Nat) :
    makeConfig (witnessParams doubled asynchronous a m) exactPolicies doubled =
      witnessConfig doubled asynchronous a m := by
  cases doubled <;> cases asynchronous <;>
    simp [makeConfig, witnessParams, witnessConfig, driveFor, needsWords, factorValue, exactPolicies, witness_coefficient_exact]

theorem witness_resolves (doubled asynchronous : Bool) (a m : Nat) :
    resolve (witnessParams doubled asynchronous a m) exactPolicies =
      .ok (.active (witnessConfig doubled asynchronous a m)) := by
  have hp := resolve_active (witnessParams doubled asynchronous a m) exactPolicies rfl
    (by simp [witnessParams]) (by simp [witnessParams])
    (by intro _; simp [witnessParams])
  cases hd : doubled <;> cases ha : asynchronous <;>
    simpa [witnessParams, makeConfig, witnessConfig, driveFor, needsWords, factorValue, exactPolicies,
      witness_coefficient_exact, hd, ha] using hp

theorem witness_single_product (asynchronous : Bool) (a m : Nat) :
    mulPair (witnessConfig false asynchronous a m)
      (foldedInput (witnessConfig false asynchronous a m) witnessFrame) =
      ⟨⟨-6, 0⟩, ⟨3, 0⟩⟩ := by
  rfl

theorem witness_double_product (asynchronous : Bool) (a m : Nat) :
    mulPair (witnessConfig true asynchronous a m)
      (foldedInput (witnessConfig true asynchronous a m) witnessFrame) =
      ⟨⟨-21, 0⟩, ⟨-9, 0⟩⟩ := by
  rfl

/-- Legal, nonzero productive witnesses for both mask modes, both enable modes,
all natural add/mult latencies, and arbitrarily late admitted input identities. -/
theorem productive_family_witness (doubled asynchronous : Bool) (a m n : Nat) :
    let c := witnessConfig doubled asynchronous a m
    resolve (witnessParams doubled asynchronous a m) exactPolicies = .ok (.active c) ∧
    (origins c (fun _ => true) (n + arithmeticDelay c)).arithmetic = some n ∧
    (execute c zeroInitial (fun _ => true) (fun _ => witnessFrame)
      (n + arithmeticDelay c)).arithmetic =
      (if doubled then ⟨⟨-21, 0⟩, ⟨-9, 0⟩⟩ else ⟨⟨-6, 0⟩, ⟨3, 0⟩⟩) := by
  dsimp only
  refine ⟨witness_resolves doubled asynchronous a m, ?_⟩
  have h := arithmetic_always_delivery (witnessConfig doubled asynchronous a m)
    zeroInitial (fun _ => witnessFrame) n
  refine ⟨h.1, ?_⟩
  rw [h.2]
  cases doubled
  · exact witness_single_product asynchronous a m
  · exact witness_double_product asynchronous a m

/-- The bypass and arithmetic paths are intentionally not aligned unless their
delays coincide. This preserves a real source-interface distinction. -/
theorem unequal_latency_identity_witness :
    let c := witnessConfig false false 0 2
    (origins c (fun _ => true) 2).bypass = some 1 ∧
    (origins c (fun _ => true) 2).arithmetic = some 0 := by
  decide

theorem equal_payload_distinct_origins_witness :
    let c := witnessConfig false false 0 2
    (execute c zeroInitial (fun _ => true) (fun _ => witnessFrame) 2).arithmetic =
      (execute c zeroInitial (fun _ => true) (fun _ => witnessFrame) 3).arithmetic ∧
    (origins c (fun _ => true) 2).arithmetic = some 0 ∧
    (origins c (fun _ => true) 3).arithmetic = some 1 := by
  decide

theorem stall_identity_witness :
    let c := witnessConfig false true 0 1
    let dv := fun n => n != 1
    (origins c dv 1).arithmetic = some 0 ∧
    (origins c dv 2).arithmetic = some 0 ∧
    (origins c dv 3).arithmetic = some 2 := by
  decide

theorem zero_latency_disabled_witness :
    let c := witnessConfig false true 0 0
    let input := fun n => { witnessFrame with a := ⟨(n : Int) + 2, 0⟩ }
    enable c (fun _ => false) 0 = false ∧
    (execute c zeroInitial (fun _ => false) input 0).arithmetic.real = ⟨-6, 0⟩ ∧
    (execute c zeroInitial (fun _ => false) input 1).arithmetic.real = ⟨-9, 0⟩ ∧
    (origins c (fun _ => false) 1).bypass = none ∧
    (origins c (fun _ => false) 1).arithmetic = some 1 := by
  decide

end CasperLean.FirTapAsync

namespace CasperLean.FirTapAsync
namespace Simulink
open Casper.Simulink

def pin (f : WordFormat) : Casper.HW.Ty :=
  { w := f.width, bp := f.point, arith := if f.signed then .signed else .unsigned }

def count (c : Config) : Nat := if c.doubled then 4 else 2

def inputs (c : Config) (f : WordFormat) : Ports :=
  join (bus (Fin (count c)) (pin f)) (bus (Fin c.asyncOps.toNat) flagTy)

def outputs (c : Config) (f result : WordFormat) : Ports :=
  ⟨Fin (count c + 2), fun i => pin (if i.val < count c then f else result), true⟩

variable {c : Config} {f : WordFormat}

def dv (x : Stream (inputs c f)) (t : Nat) : Bool :=
  if h : c.asyncOps then ((x t).data (.inr ⟨0, by simp [h]⟩)).getLsbD 0 else true

def encode (x : Stream (inputs c f)) (t : Nat) : Frame :=
  let read := fun i => if h : i < count c then
      let w := (x t).data (.inl ⟨i, h⟩)
      (⟨if f.signed then w.toInt else w.toNat, f.point⟩ : Fixed)
    else zeroAt f.point
  ⟨read 0, read 1, read 2, read 3⟩

/-- The first pins are the bypass path. The final pair uses the resolved
result format. Project exact coefficients to each pin's binary point. -/
def frame (c : Config) (f result : WordFormat) (y : List Fixed) (pulse : Bool) :
    PortFrame (outputs c f result) :=
  ⟨fun i => BitVec.ofInt _ (rescaleCode .truncate (y[i.val]?.getD (zeroAt 0))
    ((outputs c f result).ty i).bp), pulse⟩

def block (c : Config) (init : Initial) (f result : WordFormat) :
    SimulinkBlock (inputs c f) (outputs c f result) :=
  ⟨fun x t => frame c f result (runFamily (.active c) init (dv x) (encode x) t)
    (pipeOut (arithmeticDelay c) (fun _ => false) (enable c (dv x)) (pulses x) t)⟩

theorem spec (c : Config) (init : Initial) (f result : WordFormat) :
    Spec (block c init f result) (fun x t =>
      frame c f result (familySpec (.active c) init (dv x) (encode x) t)
        (pipeSpec (arithmeticDelay c) (fun _ => false) (enable c (dv x)) (pulses x) t)) := by
  intro x
  funext t
  simp only [block, runFamily_contract, pipeOut_contract]

theorem pipe_shift (d : Nat) (x : Nat → Bool) :
    pipeOut d (fun _ => false) (fun _ => true) x = shift d false x := by
  funext t
  unfold shift
  split
  · rename_i h
    exact (show pipeOut d (fun _ => false) (fun _ => true) x t = x (t - d) by
      simpa only [Nat.sub_add_cancel h] using pipeOut_always_exact d (fun _ => false) x (t - d))
  · cases d with
    | zero => omega
    | succ k => exact pipeOut_startup k _ _ _ t (by rw [serviceCount_always]; omega)

theorem sync (c : Config) (init : Initial) (f result : WordFormat) (h : c.asyncOps = false) :
    SyncContract (block c init f result) (arithmeticDelay c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  change pipeOut _ _ (enable c (dv x)) (pulses x) = _
  rw [show enable c (dv x) = fun _ => true by funext t; simp [enable, h]]
  exact pipe_shift _ _

end Simulink
end CasperLean.FirTapAsync
