import CasperLean.Candidates

namespace Casper.FirDblTapClient

open Casper.FirDblTap

#check Casper.FirDblTap.complete_contract
#check Casper.FirDblTap.resolve_partition
#check Casper.FirDblTap.productive_pair
#check Casper.FirDblTap.stageState_step
#check Casper.FirDblTap.arithmetic_origins

example (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) :
    execute cfg inputs port t = specification cfg inputs port t :=
  complete_contract cfg inputs port t

example (cfg : Config) (inputs : Inputs) (p : PairLane) (n : Nat) :
    eval inputs (pairExpr cfg p) (n + totalLatency cfg) = pairSpecAt cfg inputs p n :=
  arithmetic_delivery cfg inputs p n

example (raw : Raw) (r : Resolution) (h : raw.coeffWidth = 0) :
    resolve raw r = .empty := resolve_zero_priority raw r h

example (factor : Factor) :
    (maskDefaultRaw factor).factor = factor ∧
    (maskDefaultRaw factor).addLatency = 1 ∧ (maskDefaultRaw factor).multLatency = 2 ∧
    (maskDefaultRaw factor).coeffWidth = 0 ∧ (maskDefaultRaw factor).coeffBinPt = 17 := by
  rw [mask_default_raw]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Only the three coefficient fields are local reads. A suffix cannot
-- shadow a supplied mask value or create a fourth latency lookup.
example (m : TapMask) (xs : Arguments) :
    localReads = ["factor","coeff_bit_width","coeff_bin_pt"] ∧
    readLocals (maskArgs m ++ xs) = [.factor m.factor, .field m.width, .field m.bp] :=
  ⟨(mask_reads m xs).1, (mask_reads m xs).2.1⟩

example (v : Arg) (xs : Arguments) :
    getVar "factor" (("x",.text .blank)::("factor",v)::xs) = v := by
  rw [lookup_skip _ _ _ _ (by decide), lookup_first]

example : getVar "latency" [] = .nan := lookup_missing _
example : prepare [] = .malformed := malformed_arguments [] (by intros; simp [readLocals,localReads,lookup_missing])

example (m : TapMask) (hash : HashFn) (s : Saved) (h : cacheHit hash s m = true) :
    s.version = some 3 ∧ s.snapshot = some
      [("defaults", .defaults), ("factor", .factor m.factor),
       ("add_latency", .field m.addLatency), ("mult_latency", .field m.multLatency),
       ("coeff_bit_width", .field m.width), ("coeff_bin_pt", .field m.bp),
       ("coeff_text", .text (if m.width.number = some 0 then .blank else coeffText true m.factor))] := by
  obtain ⟨v,_,snap,_⟩ := (cache_iff hash s m).mp h
  exact ⟨v, by rw [snap, state_arguments]⟩

example (x y : TapMask) (ne : x ≠ y) :
    cacheHit (fun _ => 0) (saveTap (fun _ => 0) false x) y = false :=
  collision_misses _ x y ne

example (hash : HashFn) (m : TapMask) :
    cacheHit hash (saveTap hash false m) m = true ∧
    cacheHit hash (saveTap hash true m) m = false := (save_contract hash m).2.2

example (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution) (f : Feed) :
    (redraw hash s m r false .wiring (some f)).1 = .interrupted .wiring ∧
    cacheHit hash (redraw hash s m r false .wiring (some f)).2 m = false := by
  rw [redraw_contract]
  exact ⟨rfl,(expired_misses hash s m).1⟩

example (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution) (f : Option Feed) :
    afterValidation hash s m r ⟨"fir_dbl_tap",checkEmpty true true true none,false,.none⟩ f =
      (.evaluationFailed, s) := by
  rw [evaluation_contract, checked_reuse]
  rfl

example (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution) :
    runTap hash s m r ⟨"wrong",.ok,false,.none⟩ = (.maskMismatch,s) := by
  rw [run_priority]
  rfl

example (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (z : m.width.number = some 0) (miss : cacheHit hash s m = false) :
    runTap hash s m r ⟨"fir_dbl_tap",.ok,true,.none⟩ = (.cleared,saveTap hash true m) :=
  clear_on_miss hash s m r true z miss

example (m : TapMask) (hash : HashFn) (r : Resolution)
    (x : m.factor = .uint64 18446744073709551615) (bad : m.width.number = some 4097) :
    runTap hash (saveTap hash false m) m r ⟨"fir_dbl_tap",.ok,false,.none⟩ =
      (.invalidWidth, saveTap hash false m) := by
  rw [wide_before_hit hash m r 4294967295 4294967295 (by rw [x]; exact word_boundaries.2.2.1)
    (by rw [bad]; decide)]
  simp [bad]

example (f : Feed) :
    (generatedNodes f).length = (match f with | .split .. => 23 | _ => 19) ∧
    (generatedWires f).length = (match f with | .split .. => 22 | _ => 18) := by
  rw [placed_graph, wired_graph]
  cases f <;> exact ⟨rfl,rfl⟩

example (cfg : Config) :
    nodeExpr cfg .mult1 = .pipe cfg.multLatency (.mul (multPrecision cfg.resolution .imag)
      (.constant (coeff cfg)) (.pipe cfg.addLatency (.add (cfg.resolution.subtract .imag)
        (addPrecision cfg.resolution .imag) (.input .b) (.input .d)))) := by
  rw [(fixed_latency_stages cfg).2.2.2.2, (fixed_latency_stages cfg).2.2.1]

example (m : TapMask) (hash : HashFn) (s : Saved) (r : Resolution)
    (ha : m.addLatency.number = some 2) (hb : m.multLatency.number = some 5)
    (hw : m.width.number = some 65) (hp : m.bp.number = some 0)
    (hf : m.factor = .int64 (-9007199254740993)) (miss : cacheHit hash s m = false) :
    ∃ cfg : Config, cfg.addLatency = 2 ∧ cfg.multLatency = 5 ∧
      ∀ (x : Inputs) (n : Nat), execute cfg x .real (n+7) = pairSpecAt cfg x .real n ∧
        execute cfg x .imag (n+7) = pairSpecAt cfg x .imag n := by
  obtain ⟨cfg,_,_,_,a,b,delivery⟩ := fixed_draw_delivery hash s m r false 2 5 65 0
    ha hb hw hp (by decide) (by rw [hf]; decide) (by intros; rw [hf]; decide)
    (by intros; decide) miss
  exact ⟨cfg,a,b,delivery⟩

example : catalog.savedTap = false ∧ catalog.callbacks = ["","","","",""] ∧
    catalog.variables = "factor=@1;add_latency=@2;mult_latency=@3;coeff_bit_width=@4;coeff_bin_pt=@5;" := by
  rw [generated_mask_contract]
  exact ⟨rfl,rfl,rfl⟩

example (n : Int) (low : -9223372036854775808 ≤ n) (high : n < 18446744073709551616) :
    joinSigned ((n / 4294967296) % 8589934592) (n % 4294967296) = n :=
  split_exact n low high

example (id : Nat) :
    chooseChild (fun _ => false) true [id] = .force id :=
  (reuse_choices (fun _ => false) true id id []).2.1

-- Observe the wrapper on the original search results, including duplicates.
example (p : String) (hits : List (String × Nat)) (ok : Nat → Bool) (force : Bool)
    (absent : ∀ i, (p, i) ∉ hits) : reuseChild p hits ok force = .create :=
  (reuse_child_contract p hits ok force).1 absent

example (p : String) (id : Nat) (ok : Nat → Bool) (force : Bool) :
    reuseChild p [(p,id), (p,id)] ok force =
      if ok id then .reuse id else if force then .force id else .replace id :=
  (reuse_child_contract p _ ok force).2.1 id (by simp) (by simp)

example (p : String) (hits : List (String × Nat)) (ok : Nat → Bool)
    (i j : Nat) (hi : (p,i) ∈ hits) (hj : (p,j) ∈ hits) (ne : i ≠ j) :
    reuseChild p hits ok true = .multiple :=
  (reuse_child_contract p hits ok true).2.2 i j hi hj ne

-- Also require the general contracts through the public import.
#check Casper.FirDblTap.scaling_laws
#check Casper.FirDblTap.rounding_intervals
#check Casper.FirDblTap.word_ranges
#check Casper.FirDblTap.coefficient_text_contract
#check Casper.FirDblTap.integer_feed_contract
#check Casper.FirDblTap.feed_classes
#check Casper.FirDblTap.selected_split_exact
#check Casper.FirDblTap.preparation_contract
#check Casper.FirDblTap.source_plan_contract
#check Casper.FirDblTap.fixed_register_paths
#check Casper.FirDblTap.full_modes
#check Casper.FirDblTap.direct_child_filter
#check Casper.FirDblTap.build_on_miss
#check Casper.FirDblTap.fixed_mask_latencies
#check Casper.FirDblTap.wide_coefficient
#check Casper.FirDblTap.validation_boundaries

#check Casper.FirDblTap.adapter_redraw
#check Casper.FirDblTap.full_geometry
#check Casper.FirDblTap.coefficient_operand
#check Casper.FirDblTap.retry_after_interruption

end Casper.FirDblTapClient
