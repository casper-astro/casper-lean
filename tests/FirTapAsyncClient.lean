import CasperLean.Candidates

/- Public API client: independent family contract, configuration coverage,
exact event delivery, and numerical bounds through the submitted-family API. -/
namespace CasperLean.FirTapAsync.Client

#check @roundDiv_error_bound
#check @overflowCode_range
#check @overflowCode_identity
#check @applyPrecision_range
#check @add_full_formula
#check @mul_full_formula
#check @resolve_configuration_coverage
#check @execute_eq_spec
#check @stateAt_contract
#check @graph_child_and_wire_counts
#check @arithmetic_identity
#check @arithmetic_progress
#check @arithmetic_order
#check @arithmetic_startup
#check @arithmetic_zero_delay
#check @execute_prefix
#check @productive_family_witness

example (f : WordFormat) (q : Quantization) (o : Overflow) (x : Fixed) :
    f.Contains (applyPrecision (.quantized f q o) x).code ∧
      (applyPrecision (.quantized f q o) x).point = f.point :=
  applyPrecision_range f q o x

example (resolved : Resolved) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) :
    runFamily resolved initial dv input t = familySpec resolved initial dv input t :=
  runFamily_contract resolved initial dv input t

example (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (d n t : Nat) (hd : arithmeticDelay c = d + 1)
    (hen : enable c dv n = true) (hnt : n < t)
    (hc : serviceCount (enable c dv) t = serviceCount (enable c dv) n + (d + 1)) :
    (origins c dv t).arithmetic = some n ∧
    (execute c initial dv input t).arithmetic = mulPair c (foldedInput c (input n)) :=
  arithmetic_progress c initial dv input d n t hd hen hnt hc

example (c : Config) (initial : Initial) (input : Nat → Frame) (n : Nat) :
    (origins c (fun _ => true) (n + arithmeticDelay c)).arithmetic = some n ∧
    (execute c initial (fun _ => true) input (n + arithmeticDelay c)).arithmetic =
      mulPair c (foldedInput c (input n)) :=
  arithmetic_always_delivery c initial input n

/- The configuration and state contracts are consumed through the public import. -/
#check @mask_defaults_exact
#check @lookup_first_key
#check @lookup_fallback
#check @scalar_key_lookup
#check @factor_classification
#check @coefficient_route
#check @coefficient_key_text
#check @ordered_drawing_key
#check @configuration_fields
#check @validation_order
#check @precision_selection
#check @rounding_modes
#check @quantized_formula
#check @cache_hit_iff
#check @invalidation_contract
#check @cache_lifecycle
#check @direct_child_contract
#check @direct_child_examples
#check @plan_contract
#check @entry_configuration_coverage
#check @frontend_rebuild
#check @direct_double_frontend_rejection
#check @public_order
#check @active_children
#check @active_connections
#check @coefficient_inventory

example (n : Int) (lo : -9223372036854775808 ≤ n) (hi : n < 18446744073709551616) :
    signedConcat (highWord n) (lowWord n) = n :=
  (signedConcat_exact n lo hi).2.2.2.2

example (p : Params) (q : Policies) (d : Bool) (w : p.coeffBitWidth ≠ 0)
    (wide : needsWords p.factor = true) :
    (makeConfig p q d).coefficient =
      applyPrecision (.quantized ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
        .nearestAway .saturate) (factorValue p.factor) := by
  simpa [w, wide] using coefficient_conversion p q d

example (p : Params) (q : Policies) (d : Bool) (exact : needsWords p.factor = false) :
    (makeConfig p q d).coefficient = applyPrecision
      (.quantized ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩ q.coeffRounding q.coeffOverflow)
      (factorValue p.factor) := by
  simpa [exact] using coefficient_conversion p q d

example (hash : TapHash) (old : TapCache) (p : Params) (q : Policies) (existing : Resolved)
    (w : p.coeffBitWidth > 4096) (wide : needsWords p.factor = true) :
    resolveDoubleFrontend "fir_tap_async" hash old existing p q = .error .invalidWideWidth := by
  apply (validation_precedes_cache hash old existing p q .invalidWideWidth ?_).2
  simp [validation_order, wide, w, show p.coeffBitWidth ≠ 0 by omega]

example (hash : TapHash) (old : TapCache) (p : Params) (mask : String)
    (hd : p.dblSetting = "on") : planPublic mask hash old p = planDouble mask hash old p := by
  simp [public_dispatch, hd]

example (hash : TapHash) (p : Params) (q : Policies) (existing : Resolved)
    (valid : wordError p = none) :
    resolveFrontend "fir_tap_async" hash (saveTap hash false p) existing p q = .ok existing :=
  (frontend_cache_preserves_existing hash _ existing p q valid (saved_state_contract hash false p).2).1

example (old : TapCache) (p : Params) (stale : old.snapshot ≠ some (stateArgs p)) :
    cacheHit (fun _ => 0) old p = false :=
  cache_collision_miss _ old p stale

example (hash : TapHash) (old : TapCache) (p next : Params) (d : Bool) :
    cacheHit hash (cacheTrace hash old p false false (.rebuild d)).2 next = false :=
  interrupted_redraw_misses hash old p next false d

example (c : Config) (h : c.multLatency = 0) :
    ("en", "off") ∈ (multiplierNode c "Mult1").parameters := by
  simpa [h] using (all_children_common_enable c "Mult1").2.1

example (c : Config) (ha : c.asyncOps = true) (hd : c.doubled = true)
    (add : c.addLatency = 0) (mul : c.multLatency > 0) (drive : c.drive = .words n) :
    (resolvedGraph (.active c)).children.length = 13 ∧
    (resolvedGraph (.active c)).wires.length = 28 := by
  simpa [resolvedGraph, ha, hd, add, mul, drive] using graph_child_and_wire_counts c

example (c : Config) (hd : c.doubled = true) (ha : c.asyncOps = true)
    (ad : c.addLatency = 0) (mu : c.multLatency = 0) (drv : c.drive = .words n) :
    ("coeff_format/1", "Mult0/1") ∈ (resolvedGraph (.active c)).wires ∧
    ("coeff_format/1", "Mult1/1") ∈ (resolvedGraph (.active c)).wires ∧
    ("dv_in/1", "Register3/2") ∈ (resolvedGraph (.active c)).wires ∧
    ("dv_in/1", "AddSub0/3") ∉ (resolvedGraph (.active c)).wires ∧
    ("dv_in/1", "Mult1/3") ∉ (resolvedGraph (.active c)).wires := by
  have inventory := coefficient_inventory c
  simp only [drv] at inventory
  obtain ⟨_, edges, port⟩ := Prod.mk.inj inventory |>.imp_right Prod.mk.inj
  simp [active_connections, hd, ha, ad, mu, edges, port]

example :
    needsWords (.uint64 9007199254740992) = false ∧
    needsWords (.uint64 9007199254740993) = true ∧
    needsWords (.int64 (-9007199254740993)) = true ∧
    needsWords (.uint64 18446744073709551615) = true ∧
    needsWords (.int64 9223372036854775807) = true := by decide

/- A pre-fix drawing must miss even if its hash matches. The coefficient
   expression stored outside the snapshot must also agree independently. -/
example (hash : TapHash) (p : Params) (key : TapKey)
    (bad : key.lookup "coeff_text" ≠ some (.expression (coeffText p))) :
    cacheHit hash { saveTap hash false p with parameters := some key } p = false := by
  simp [← Bool.not_eq_true, cache_hit_iff, bad]

example (hash : TapHash) (p : Params) :
    cacheHit hash { saveTap hash false p with version := some 2 } p = false := by
  simp [← Bool.not_eq_true, cache_hit_iff]

example (hash : TapHash) (p : Params) (newTag : String) (h : newTag ≠ p.tags.add) :
    cacheHit hash (saveTap hash false p) {p with tags := {p.tags with add := newTag}} = false := by
  apply cache_collision_miss
  simp [saveTap, stateArgs, Ne.symm h]

example (hash : TapHash) (p : Params) (existing : Resolved) (q : Policies)
    (wide : needsWords p.factor = true) (hw : p.coeffBitWidth = 4096)
    (valid : p.widthAttributes = true) (bad : p.pointAttributes = false) :
    resolveFrontend "fir_tap_async" hash (saveTap hash false p) existing p q =
      .error .invalidWidePoint := by
  apply (validation_precedes_cache hash _ existing p q .invalidWidePoint ?_).1
  simp [validation_order, wide, hw, valid, bad]

example (p : Params) (hash : TapHash) (library : Bool) (h : p.coeffBitWidth = 0) :
    coeffText p = .blank ∧ wordError p = none ∧
    cacheHit hash (saveTap hash library p) p = !library := by
  exact ⟨by simp [coefficient_key_text, h], by simp [validation_order, h],
         (saved_state_contract hash library p).2⟩

example (hash : TapHash) (old : TapCache) (mask : String) (p : Params)
    (wrong : mask ≠ "fir_tap_async") :
    cacheTrace hash old p false true (planPublic mask hash old p) = (old, old) := by
  have h := congrArg Prod.fst (plan_contract mask hash old p)
  simp [wrong] at h
  simp [h, cache_lifecycle]

example (args : TapKey) (v : MaskValue) :
    getVar "async" (("dbl", .text "async") :: ("async", v) :: args) [] = some v := by
  simp [lookup_first_key]

example (name : String) (kind : Nat → Bool) :
    reuseChild "tap" name [⟨true,"root",11⟩, ⟨true,"tap",12⟩, ⟨true,"tap",12⟩] kind true =
      .configure 12 := by
  rw [direct_child_contract]
  simp [List.eraseDups, List.eraseDupsBy]
  rfl

example :
    let p := { libraryDefaults with factor := .uint64 18446744073709551615, coeffBitWidth := 65, coeffBinPt := 0 }
    (makeConfig p exactPolicies true).coefficient = ⟨18446744073709551615, 0⟩ ∧
    (makeConfig {p with coeffBitWidth := 64} exactPolicies false).coefficient = ⟨9223372036854775807, 0⟩ ∧
    (makeConfig {p with factor := .int64 (-9007199254740993), coeffBinPt := -1}
      exactPolicies true).coefficient = ⟨-4503599627370497, -1⟩ := by decide

end CasperLean.FirTapAsync.Client
