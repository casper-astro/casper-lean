import CasperLean.Candidates

/- A downstream client imports only the supported submitted-family API. -/
#check @Casper.Blocks.DelayTree.Resolved.initializeResolved
#check @Casper.Blocks.DelayTree.Resolved.family_contract
#check @Casper.Blocks.DelayTree.Resolved.initialization_exact
#check @Casper.Blocks.DelayTree.Resolved.execute_contract
#check @Casper.Blocks.DelayTree.Resolved.runRequests_first_failure
#check @Casper.Blocks.DelayTree.Resolved.from_empty_contract
#check @Casper.Blocks.DelayTree.Resolved.construction_history_contract
#check @Casper.Blocks.DelayTree.Resolved.outputPorts_complete_iff
#check @Casper.Blocks.DelayTree.Resolved.productive_iff_rooted
#check @Casper.Blocks.DelayTree.Resolved.near_alias_delivery
#check @Casper.Blocks.DelayTree.Resolved.transcribe_eval
#check @Casper.Blocks.DelayTree.Resolved.regular_resolved_contract
#check @Casper.Blocks.DelayTree.Resolved.regular_construct
#check @Casper.Blocks.DelayTree.Resolved.regular_initialize
#check @Casper.Blocks.DelayTree.Resolved.oneStage_initialize

/- The exact rational-name specialization remains available alongside the
complete resolved construction API. It does not classify raw name aliases. -/
#check @Casper.Blocks.DelayTree.generate
#check @Casper.Blocks.DelayTree.execute
#check @Casper.Blocks.DelayTree.resolve_iff
#check @Casper.Blocks.DelayTree.integer_partition
#check @Casper.Blocks.DelayTree.integral_depth
#check @Casper.Blocks.DelayTree.generate_complete
#check @Casper.Blocks.DelayTree.execute_contract
#check @Casper.Blocks.DelayTree.state_contract
#check @Casper.Blocks.DelayTree.delivery
#check @Casper.Blocks.DelayTree.tagged_refinement
#check @Casper.Blocks.DelayTree.tagged_origin
#check @Casper.Blocks.DelayTree.full_partition

namespace DelayTreeClient
open Casper.HW Casper.Blocks.DelayTree

/-- The lower-level adapter can resolve any legal rational fanout with integral branching,
obtain the generated graph, and use its whole-interface contract without
constructing geometric or child-correctness hypotheses. -/
example (f : ℚ) (b : ℕ) (hb : 2 ≤ b) (hf : (b : ℚ) ≤ f)
    (x : ℕ → Option TV) (T : ℕ) :
    ∃ s : Shape, generate ⟨f, b⟩ = .ok (drawing s true) ∧
      s.fanout = ⌊f⌋₊ ∧ execute s true x T = contract s x T := by
  let s : Shape := ⟨⌊f⌋₊, b, Nat.clog b ⌈f⌉₊⟩
  have h := generate_complete ⟨f, b⟩ s (integral_resolution f b hb hf)
  exact ⟨s, h.2.1, rfl, h.2.2.2 x T⟩

/-- A downstream user asks about a particular delivered event, allowing every
other sample outside its required service interval to be arbitrary or absent. -/
example (f b : ℕ) (hb : 2 ≤ b) (hf : b ≤ f)
    (x : ℕ → Option TV) (T r k : ℕ) (hr : r < f)
    (ht : k + (Nat.clog b f + 1) ≤ T)
    (service : ∀ j, k ≤ j → j ≤ k + (Nat.clog b f + 1) → (x j).isSome = true) :
    generate ⟨f, b⟩ = .ok (drawing ⟨f, b, Nat.clog b f⟩ true) ∧
      sample ⟨f, b, Nat.clog b f⟩ true x T r (k + (Nat.clog b f + 1)) = x k := by
  have h := generate_complete ⟨f, b⟩ ⟨f, b, Nat.clog b f⟩
    (natural_resolution f b hb hf)
  exact ⟨h.2.1, delivery _ true h.1 x T r k hr ht service⟩

/-- The exact-name adapter's fractional equal-parameter class is accessible
without an integer-only client interface. Other resolved alias classes use Plan. -/
example (b : ℚ) (hb : 2 ≤ b) (hi : b ≠ (⌊b⌋₊ : ℚ))
    (x : ℕ → Option TV) (T : ℕ) :
    execute ⟨⌊b⌋₊, ⌊b⌋₊, 1⟩ true x T = contract ⟨⌊b⌋₊, ⌊b⌋₊, 1⟩ x T := by
  exact (generate_complete ⟨b, b⟩ ⟨⌊b⌋₊, ⌊b⌋₊, 1⟩
    (fractional_single_resolution b hb hi)).2.2.2 x T

/-- The mask default has a canonical eight-bit productive input. A caller can
observe startup on one lane and a nonzero delivered event on the other lane. -/
example : ∃ x : ℕ → TV,
    (∀ k, (x k).bits < 2^(x k).ty.w) ∧
    sample ⟨2, 2, 1⟩ true (fun k => some (x k)) 2 0 0 = some ⟨{w := 8}, 0⟩ ∧
    sample ⟨2, 2, 1⟩ true (fun k => some (x k)) 2 1 2 = some ⟨{w := 8}, 1⟩ := by
  obtain ⟨x, hfit, hfill, hdeliver⟩ :=
    useful_operation maskDefaults ⟨2, 2, 1⟩ mask_defaults_resolve true 8 (by decide)
  refine ⟨x, hfit, hfill 0 (by decide), ?_⟩
  exact hdeliver 0 1 (by decide)

end DelayTreeClient

namespace DelayTreeResolvedClient
open Casper.HW Casper.Blocks.DelayTree.Resolved

/-- The separate synthetic plan API accepts resolved construction data. No tree,
reachability, child behavior or constructor-result hypothesis is required. -/
example (cacheHit : Bool) (params : Casper.Blocks.DelayTree.Params) (plan : Plan)
    (x : ℕ → Option TV) (T : ℕ) :
    Initialization cacheHit params empty plan (initializeResolved cacheHit params empty plan) ∧
      execute (initializeResolved cacheHit params empty plan).graph x T =
        contract (initializeResolved cacheHit params empty plan).graph x T := by
  have h := from_empty_contract cacheHit params plan
  exact ⟨h.1,h.2.2 x T⟩

/-- Every successful exact-name resolution has an actual general-constructor
result, with its proved output delay and execution contract. No constructor
equality, child behavior or assumed geometry is required from the caller. -/
example (params : Casper.Blocks.DelayTree.Params) (s : Casper.Blocks.DelayTree.Shape)
    (hresolve : Casper.Blocks.DelayTree.resolve params = .ok s)
    (x : ℕ → Option TV) (T : ℕ) :
    initializeResolved false params empty (regularPlan s) =
      .constructed (regularDrawing s true) ∧
      (∀ r, r < s.fanout →
        origin (initializeResolved false params empty (regularPlan s)).graph
          (embedVertex (.output r)) = some s.latency) ∧
      execute (initializeResolved false params empty (regularPlan s)).graph x T =
        contract (initializeResolved false params empty (regularPlan s)).graph x T := by
  refine ⟨regular_initialize params s hresolve,?_,
    (from_empty_contract false params (regularPlan s)).2.2 x T⟩
  simpa only [regular_initialize params s hresolve,Outcome.graph] using
    (regular_resolved_contract params s hresolve true).2.1

/-- Arbitrarily many cached, rejected, successful and partially failed callbacks
retain the theorem for every finite data prefix of the resulting graph. -/
example (is : List Invocation) (x : ℕ → Option TV) (T : ℕ) :
    execute (redraws empty is) x T = contract (redraws empty is) x T :=
  construction_history_contract is x T

/-- Metadata is available through the public API after arbitrary construction
histories. The caller need not supply a unique-name proof. -/
example (is : List Invocation) (r : Fin (outputPorts (redraws empty is)).size) :
    (redraws empty is).prim (outputNode (redraws empty is) r) =
      some (.outport (outputPortNumber (redraws empty is) r)) :=
  output_primitive _ (construction_history_unique is) r

/-- Useful operation is characterized structurally, rather than assumed by a
client that only asks about already-present outputs. -/
example (is : List Invocation) (r : ℕ) (hr : r < (outputPorts (redraws empty is)).size) :
    (∃ x T t, t ≤ T ∧ (sample (redraws empty is) x T r t).isSome = true) ↔
      ∃ d, origin (redraws empty is) (outputNode (redraws empty is) ⟨r,hr⟩) = some d :=
  productive_iff_rooted _ (redraws_wellFormed empty empty_wellFormed is) r hr

/-- The near-integer name-alias plan goes through the actual initializer and
delivers on every public row after three clocks. Raw MATLAB-to-plan evaluation
remains the documented external boundary; no such evaluation is assumed here. -/
example (x : ℕ → Option TV) (T r k : ℕ) (hr : r < 3) (ht : k+3 ≤ T)
    (service : ∀ j, k ≤ j → j ≤ k+3 → (x j).isSome = true) :
    initializeResolved false nearAliasParams empty nearAliasPlan = .constructed nearAliasGraph ∧
      sample (initializeResolved false nearAliasParams empty nearAliasPlan).graph x T r (k+3) = x k := by
  refine ⟨near_alias_construction,?_⟩
  simpa only [near_alias_construction,Outcome.graph] using near_alias_delivery x T r k hr ht service

/-- An unrooted cyclic result is an explicit obstruction at every clock/fuel,
not an execution silently omitted from the supported resolved-plan domain. -/
example (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    cycleGraph.eval inp fuel t (.output "2") 1 = none :=
  cycle_never_produces inp fuel t

end DelayTreeResolvedClient

#check @Casper.Blocks.DelayTree.Resolved.regular_end_to_end

/- Fixed mask API. Every contract below elaborates through the public import. -/
#check @Casper.Blocks.DelayTree.Fixed.callback_key
#check @Casper.Blocks.DelayTree.Fixed.version_iff
#check @Casper.Blocks.DelayTree.Fixed.typed_hit_iff
#check @Casper.Blocks.DelayTree.Fixed.collision_miss
#check @Casper.Blocks.DelayTree.Fixed.save_contract
#check @Casper.Blocks.DelayTree.Fixed.exact_fields_iff
#check @Casper.Blocks.DelayTree.Fixed.version_cases
#check @Casper.Blocks.DelayTree.Fixed.nested_classes
#check @Casper.Blocks.DelayTree.Fixed.cache_distinctions
#check @Casper.Blocks.DelayTree.Fixed.loop_correct
#check @Casper.Blocks.DelayTree.Fixed.columns_exact
#check @Casper.Blocks.DelayTree.Fixed.columns_minimal
#check @Casper.Blocks.DelayTree.Fixed.attribute_iff
#check @Casper.Blocks.DelayTree.Fixed.geometry_contract
#check @Casper.Blocks.DelayTree.Fixed.validate_mask
#check @Casper.Blocks.DelayTree.Fixed.valid_tree
#check @Casper.Blocks.DelayTree.Fixed.validation_examples
#check @Casper.Blocks.DelayTree.Fixed.warning_iff
#check @Casper.Blocks.DelayTree.Fixed.saved_depth_cases
#check @Casper.Blocks.DelayTree.Fixed.check_contract
#check @Casper.Blocks.DelayTree.Fixed.empty_priority
#check @Casper.Blocks.DelayTree.Fixed.munge_contract
#check @Casper.Blocks.DelayTree.Fixed.failure_clears
#check @Casper.Blocks.DelayTree.Fixed.success_saves
#check @Casper.Blocks.DelayTree.Fixed.callback_contract
#check @Casper.Blocks.DelayTree.Fixed.graph_inventory
#check @Casper.Blocks.DelayTree.Fixed.plan_inventory
#check @Casper.Blocks.DelayTree.Fixed.names_and_ports
#check @Casper.Blocks.DelayTree.Fixed.reuse_existing
#check @Casper.Blocks.DelayTree.Fixed.reuse_branches
#check @Casper.Blocks.DelayTree.Fixed.default_pairs
#check @Casper.Blocks.DelayTree.Fixed.stale_hash_redraw
#check @Casper.Blocks.DelayTree.Fixed.start_fresh
#check @Casper.Blocks.DelayTree.Fixed.fresh_contract
#check @Casper.Blocks.DelayTree.Fixed.fixed_power_243
#check @Casper.Blocks.DelayTree.Fixed.key_layout
#check @Casper.Blocks.DelayTree.Fixed.parameter_cells
#check @Casper.Blocks.DelayTree.Fixed.parameter_arrays
#check @Casper.Blocks.DelayTree.Fixed.untyped_cell_elements
#check @Casper.Blocks.DelayTree.Fixed.argument_fields
#check @Casper.Blocks.DelayTree.Fixed.check_saved
#check @Casper.Blocks.DelayTree.Fixed.mask_and_fallback
#check @Casper.Blocks.DelayTree.Fixed.binary_and_boundaries

#check @Casper.Blocks.DelayTree.Fixed.encoding_rows
#check @Casper.Blocks.DelayTree.Fixed.encoding_keys
#check @Casper.Blocks.DelayTree.Fixed.encoding_examples
#check @Casper.Blocks.DelayTree.Fixed.complex_version
#check @Casper.Blocks.DelayTree.Fixed.complex_leaf
#check @Casper.Blocks.DelayTree.Fixed.complex_equality
#check @Casper.Blocks.DelayTree.Fixed.forwarded_outer
#check @Casper.Blocks.DelayTree.Fixed.recursive_defaults
#check @Casper.Blocks.DelayTree.Fixed.munge_nested
#check @Casper.Blocks.DelayTree.Fixed.munge_override
#check @Casper.Blocks.DelayTree.Fixed.munge_callback

namespace FixedDelayTreeClient
open Casper.Blocks.DelayTree Casper.Blocks.DelayTree.Fixed Casper.HW

example (h : Hash) (a : Args) (c : Cache) (e : Context)
    (old : Netlist Resolved.Node) (wf : Resolved.WellFormed old) (x : ℕ → Option TV) (T : ℕ) :
    let nl := (callback h e old c a).outcome.graph
    Resolved.execute nl x T = Resolved.contract nl x T :=
  (callback_contract h e old c a wf).2.2 x T

example (h : Hash) (c : Cache) (f b : Value)
    (bad : c.snapshot.map typed ≠ some (typed (key (arguments (maskArgs f b))))) :
    sameState h c (arguments (maskArgs f b)) = false := collision_miss _ _ _ bad

example (h : Hash) (f b : Value) :
    let a := arguments (maskArgs f b)
    let other := row [chars "fanout",scalar 4 (.numeric "single"),chars "bfac",
      scalar 2,chars "block_version",scalar 2]
    let changed := ("defaults",other) :: maskArgs f b
    let c := saveState h false a
    sameState h {c with snapshot := some (key changed)} a = false ∧
    sameStateExact h {c with parameters := some changed} a = true :=
  (nested_classes h f b (.numeric "single") (by decide)).2

example (h : Hash) (a : Args) (s : Shape) (hv : validate a = .ok s) :
    let nl := (callback h {} Resolved.empty {} a).outcome.graph
    nl.blocks = children s ∧ nl.wires = routing s := by
  have fresh := fresh_contract h {} a s hv
  exact ⟨fresh.2.1,fresh.2.2.1⟩

example (h : Hash) (i : ℕ) (hi : i < 243) :
    let r := callback h {ports := ⟨243,[.driver "delay_c7_r1"]⟩}
      Resolved.empty {} (maskArgs (scalar 243) (scalar 3))
    r.notice = some ("casper:delayTreeLatency",6,7) ∧
      Resolved.origin r.outcome.graph (.output (Nat.repr (i+1))) = some 6 :=
  ⟨(fixed_power_243 h).2.2.2.1,(fixed_power_243 h).2.2.2.2.2 i hi⟩

example (f b : ℕ) (hb : 2 ≤ b) : ∀ j < columns f b, b^j < f :=
  (columns_minimal f b hb).2

example (a : Args) :
    key a = row (a.flatMap fun p =>
      [Value.array .char [1,p.1.length] (p.1.toList.map fun c => .real c.toNat),p.2]) :=
  encoding_keys a

example (x : Value) : row [x] = .cell [1,1] (.cons x .nil) :=
  (encoding_rows "A" [x]).2

example :
    chars "A" = .array .char [1,1] [.real 65] ∧
    chars "\x03" = .array .char [1,1] [.real 3] ∧
    chars "defaults" = .array .char [1,8]
      [.real 100,.real 101,.real 102,.real 97,.real 117,.real 108,.real 116,.real 115] :=
  ⟨encoding_examples.1,encoding_examples.2.1,encoding_examples.2.2.1⟩

example (h : Hash) (a : Args) :
    let saved := saveState h false a
    sameState h {saved with version := some (.array (.numeric "double") [1,1]
      [.complex 3 0])} a = true ∧
    sameState h {saved with version := some (.array (.numeric "double") [1,1]
      [.complex 3 1])} a = false :=
  complex_version h a

example (k j : Kind) (r i s : ℚ) :
    typed (.array k [1,1] [.complex r i]) = typed (.array j [1,1] [.real s]) ↔
      k = j ∧ i = 0 ∧ r = s := by
  simpa using (complex_leaf k j [1,1] [1,1] r i s).1

example :
    let z := Value.array (.numeric "double") [1,1] [.complex 3 0]
    let h : Hash := fun _ => 7
    sameStateExact h (saveState h false [("defaults",row [chars "x",scalar 3])])
      [("defaults",row [chars "x",z])] = true ∧ readInteger z = none :=
  ⟨complex_equality.1,complex_equality.2.2.2.2.2.2.2⟩

example (a : Args) (v : Value) (h : a.lookup "munge" = some v) :
    forwardedVar a "munge" = some v := forwarded_outer _ _ _ h

example (v : Value) :
    forwardedVar [("defaults",row [chars "defaults",v])] "munge" =
      forwardedVar [("defaults",v)] "munge" := recursive_defaults v

example :
    let d := row [chars "munge",chars "unmask"]
    munge false [("defaults",d)] = [.disableLink,.unmask] ∧
    munge false [("defaults",d),("munge",chars "dumbdown")] = [.disableLink,.dumbdown] :=
  ⟨munge_nested.1,munge_override.1⟩

example (h : Hash) :
    (callback h {} Resolved.empty {} [("defaults",row [chars "munge",chars "unmask"])]).actions =
      [.clearUserData,.disableLink,.unmask,.invalidate,.deleteLines,.reuse,.wire,
        .clean,.resize 50 60,.annotate "delay=3",.save] := munge_callback h

end FixedDelayTreeClient
