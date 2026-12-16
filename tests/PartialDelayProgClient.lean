import CasperLean.Candidates

open CasperLean.PartialDelayProg

section
variable {α β : Type} (c : Config) (hc : Supported c)
  (xs : Nat → Input α c.lanes) (t : Nat) (i : Fin c.lanes)

#check (run_eq_contract c xs t i : run c xs t i = contract c xs t i)
#check (complete_contract c hc xs)
#check (latency_exact c xs t i : run c xs (t + c.latency) i = routedHistory xs t i)
#check (pipeline_history c xs t)
#check (generated_structure c i)
#check (runList_from_state c xs t)
#check (payload_preservation c (fun x : α => x) xs t i)
#check (productive c xs)

variable (p : RawParams) (cache mask : Bool)
#check (initialize_exhaustive cache mask p)
#check (resolve_partition p)
#check (resolve_complete c hc : resolve ⟨c.lanes, c.latency⟩ = some c)
end

section PartialDelayProgClientEvents
variable {α β : Type} (c : Config) (hc : Supported c)
  (s j j' i i' : Fin c.lanes) (q q' t t' bound : Nat)
  (payload : Nat → Frame α c.lanes)
  (selectors : Nat → Option (Fin c.lanes))
  (xs : Nat → Input α c.lanes) (f : α → β)

-- The event identity API keeps arbitrary control history and startup explicit.
#check (tagged_identity c selectors t i :
  run c (tagged selectors) t i =
    if c.latency ≤ t then
      match selectors (t - c.latency) with
      | none => none
      | some selected =>
        if i.val + selected.val < c.lanes then
          if t - c.latency = 0 then none
          else some (t - c.latency - 1, i.val + selected.val)
        else some (t - c.latency, i.val + selected.val - c.lanes)
    else none)

-- Delivery is polymorphic in the data, while uniqueness is about event identity.
#check (fixed_delivery c s payload q j :
  run c (fixedInputs s payload) (occurrenceClock c s j q) (occurrenceLane s j) =
    payload q j)
#check (fixed_occurrence_iff c s j i q t :
  run c (tagged (fun _ => some s)) t i = some (q, j.val) ↔
    t = occurrenceClock c s j q ∧ i = occurrenceLane s j)
#check (fixed_unique_delivery c s j q :
  ∃ out : Nat × Fin c.lanes,
    run c (tagged (fun _ => some s)) out.1 out.2 = some (q, j.val) ∧
    ∀ clock lane, run c (tagged (fun _ => some s)) clock lane = some (q, j.val) →
      clock = out.1 ∧ lane = out.2)
#check (fixed_event_unique c s j i i' q t t' :
  run c (tagged (fun _ => some s)) t i = some (q, j.val) →
  run c (tagged (fun _ => some s)) t' i' = some (q, j.val) →
    t = t' ∧ i = i')

-- The serial delay, preserved order, and finite drain retain all parameters.
#check (documented_delivery c s j q :
  run c (tagged (fun _ => some s)) (occurrenceClock c s j q) (occurrenceLane s j) =
    some (q, j.val) ∧
  occurrenceClock c s j q * c.lanes + (occurrenceLane s j).val =
    q * c.lanes + j.val + (c.lanes * (c.latency + 1) - s.val))
#check (observed_delay c s j i q t)
#check (documented_range c t : (∃ r : Fin c.lanes, displacement c r = t) ↔
  c.lanes * c.latency + 1 ≤ t ∧ t ≤ c.lanes * (c.latency + 1))
#check (selector_advance c s j :
  j.val = s.val + 1 → displacement c j + 1 = displacement c s)
#check (delay_endpoints c hc :
  displacement c ⟨0, by unfold Supported at hc; omega⟩ = c.lanes * (c.latency + 1) ∧
  displacement c ⟨c.lanes - 1, by unfold Supported at hc; omega⟩ = c.lanes * c.latency + 1)
#check (four_lane_example :
  (List.finRange 4).map (displacement ⟨4, 0⟩) = [4, 3, 2, 1] ∧
  (List.finRange 4).map (displacement ⟨4, 2⟩) = [12, 11, 10, 9])
#check (fixed_order c s j j' q q' :
  q * c.lanes + j.val < q' * c.lanes + j'.val →
    occurrenceClock c s j q * c.lanes + (occurrenceLane s j).val <
      occurrenceClock c s j' q' * c.lanes + (occurrenceLane s j').val)
#check (fixed_finite_drain c s j q bound :
  q < bound →
    occurrenceClock c s j q < bound + c.latency + 1 ∧
    run c (tagged (fun _ => some s)) (occurrenceClock c s j q)
      (occurrenceLane s j) = some (q, j.val))

-- A useful environment exists for every supported configuration.
#check (productive_witness c hc :
  ∃ history : Nat → Input Event c.lanes,
    PresentHistory history ∧
    ∀ clock lane, c.latency + 1 ≤ clock → ∃ value, run c history clock lane = some value)
#check (payload_preservation c f xs t i :
  run c (fun clock => mapInput f (xs clock)) t i = (run c xs t i).map f)
end PartialDelayProgClientEvents

section PartialDelayProgClientStructure
variable (c : Config) (i s : Fin c.lanes) (node : Node c.lanes)

-- This checks the enumerated circuit, its data incidence, and child attributes.
#check (complete_structure c i s :
  (allNodes c).length = 1 + 4 * c.lanes ∧
  (allEdges c).length = c.lanes * (c.lanes + 3) ∧
  muxEdge c i s ∈ allEdges c ∧
  WireContract i s ((generate c).muxData i s) ∧
  primitive c (.delay i) = .delay 1 false false ∧
  primitive c (.mux i) = .fullPrecisionMux c.lanes c.latency false)
#check (previous_pin c i s :
  ∀ h : i.val + s.val < c.lanes,
    muxEdge c i s = ⟨⟨.delay ⟨i.val + s.val, h⟩, 1⟩, ⟨.mux i, s.val + 2⟩⟩)
#check (current_pin c i s :
  ∀ _h : c.lanes ≤ i.val + s.val,
    muxEdge c i s = ⟨⟨.din ⟨i.val + s.val - c.lanes, by omega⟩, 1⟩, ⟨.mux i, s.val + 2⟩⟩)
#check (exact_topology c)
#check (exact_primitives c i :
  primitive c .selector = .input 1 ∧
  primitive c (.din i) = .input (i.val + 2) ∧
  primitive c (.delay i) = .delay 1 false false ∧
  primitive c (.mux i) = .fullPrecisionMux c.lanes c.latency false ∧
  primitive c (.dout i) = .output (i.val + 1))
#check (every_node_generated c node : node ∈ allNodes c)
#check (mask_defaults_resolve : resolve maskDefaults = some ⟨4, 2⟩)
end PartialDelayProgClientStructure

section PartialDelayProgClientBoundaries
variable {α : Type} (c : Config) (hn : 2 ≤ c.lanes)
  (payload : Nat → Frame α c.lanes) (t : Nat) (i : Fin 2)

-- A single startup clock can contain both an absent and a present lane.
#check (maximum_selector_partial_startup c hn payload :
  run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) c.latency
      ⟨0, by omega⟩ = none ∧
  run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) c.latency
      ⟨1, by omega⟩ = payload 0 ⟨0, by omega⟩)

-- Loss is quantified over every observation; other controls retain counterexamples.
#check (changing_selector_loses_event t i :
  run ⟨2, 0⟩ (tagged skipSelectors) t i ≠ some (1, 0))
#check changing_selector_duplicates
#check changing_selector_reorders
#check selector_pipeline_alignment
end PartialDelayProgClientBoundaries

section CacheClient
variable (ud : UserData) (key : MatValue) (args : Arguments) (hash : Nat)
  (p q : RawParams) (a b : String) (v : MatValue) (items : CellItems) (ch : Char)
  (d e : List Nat) (u w : List (Option Int)) (other : CellItems)
  (ctx : DrawContext) (x y : String) (library : Bool) (hits : List (String × Nat)) (force : Bool)
  (before after : Arguments)

#check (archived_callback :
  maskDefaults = ⟨4, 2⟩ ∧ callback maskDefaults "double" "double" =
    [("n_inputs", .numeric "double" [1, 1] [some 4]),
     ("mux_latency", .numeric "double" [1, 1] [some 2])])
#check (callback_arguments p a b)
#check (first_name_wins a v args [])
#check (lookup_direct a args v : args.lookup a = some v → getVar a args = some v)
#check (cell_args_roundtrip args)
#check (first_defaults_cell a args)
#check (lookup_fallback a args (callback p x y) :
  args.lookup a = none → args.lookup "defaults" = some (parameterCell (callback p x y)) →
    getVar a args = getVar a (callback p x y))
#check (lookup_missing a args)
#check (optional_fallback a args before :
  getVar a args before =
    getVar a (args ++ (if before = [] then [] else [("defaults", parameterCell before)])))
#check (fallback_first_match a args before after v :
  a ≠ "defaults" → args.lookup a = none → args.lookup "defaults" = none →
    before.lookup a = none → getVar a args (before ++ (a, v) :: after) = some v)
#check (fallback_order_examples :
  let pairs := [("a", scalar "double" 1), ("x", scalar "double" 4),
    ("x", scalar "double" 9), ("z", scalar "double" 7)]
  getVar "x" [] pairs = some (scalar "double" 4) ∧
  getVar "z" [] pairs = some (scalar "double" 7))
#check (nested_defaults :
  getVar "x" [("defaults", parameterCell [("defaults",
    parameterCell [("x", scalar "double" 4)])])] = some (scalar "double" 4))
#check (outer_overrides_defaults v :
  getVar "x" [("defaults", parameterCell [("defaults",
    parameterCell [("x", scalar "double" 4)])]), ("x", v)] = some v)
#check first_defaults_only
#check (numeric_field a b d e u w :
  fieldMatches (.numeric a d u) (.numeric b e w) = true ↔ a = b ∧ d = e ∧ u = w)
#check (text_field a b : fieldMatches (.text a) (.text b) = true ↔ a = b)
#check (cell_field d e items other :
  fieldMatches (.cell d items) (.cell e other) = true ↔
    d = e ∧ untypedItems items = untypedItems other)
#check (cell_comparison key v items items)
#check (erased_values a [1, 1] [none] b items)
#check (utf16_units_exact ch :
  utf16Units ch = if ch.toNat < 65536 then [ch.toNat] else
    [55296 + (ch.toNat - 65536) / 1024, 56320 + (ch.toNat - 65536) % 1024])
#check (utf16_surrogate_pair '😎' (by decide))
#check (utf16_prefix ch '😎' d e)
#check (utf16_injective a.toList b.toList)
#check (char_values_injective a b)
#check (singleton_shape ch :
  untyped (.text (String.singleton ch)) =
    .numeric "" (if ch.toNat < 65536 then [1, 1] else [1, 2])
      ((utf16Units ch).map (fun unit => some (Int.ofNat unit))))
#check (nested_character_code ch a d u :
  fieldMatches (parameterCell [("x", .text (String.singleton ch))])
    (parameterCell [("x", .numeric a d u)]) = true ↔
      d = (if ch.toNat < 65536 then [1, 1] else [1, 2]) ∧
      u = (utf16Units ch).map (fun unit => some (Int.ofNat unit)))
#check (nested_sunglasses_pair :
  fieldMatches (parameterCell [("x", .text "😎")])
    (parameterCell [("x", .numeric "double" [1, 2] [some 55357, some 56846])]) = true)
#check (nested_sunglasses_not_scalar :
  fieldMatches (parameterCell [("x", .text "😎")])
    (parameterCell [("x", scalar "double" 128526)]) = false)
#check (mixed_utf16_row :
  untyped (.text "A😎b") = .numeric "" [1, 4] [some 65, some 55357, some 56846, some 98])
#check (nested_uppercase_code :
  fieldMatches (parameterCell [("x", .text "A")])
    (parameterCell [("x", scalar "double" 65)]) = true)
#check (nested_control_three :
  fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 3)))])
    (parameterCell [("x", scalar "double" 3)]) = true)
#check (nested_logical_true :
  fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 1)))])
    (parameterCell [("x", scalar "logical" 1)]) = true)
#check (nested_case_sensitive :
  fieldMatches (parameterCell [("x", .text "A")])
    (parameterCell [("x", .text "a")]) = false)
#check (nested_control_two :
  fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 2)))])
    (parameterCell [("x", scalar "double" 2)]) = true)
#check (exact_character_snapshot ch a hash)
#check (snapshot_hit_iff ud key hash : sameState ud key hash = true ↔
  ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key)
#check (legacy_miss ud key hash :
  ud.version ≠ some 3 ∨ ud.state ≠ some hash → sameState ud key hash = false)
#check (collision_miss ud key hash :
  ud.snapshot ≠ some key → sameState ud key hash = false)
#check (exact_hit_iff ud args hash :
  sameStateExact ud args hash = true ↔
    ud.version = some 3 ∧ ud.state = some hash ∧
    ud.snapshot = some (.cell [1, 2 * args.length] (argumentItems args)) ∧
    ∃ pairs, ud.parameters = .fields pairs ∧ pairs.length = args.length ∧
      ∀ arg ∈ args, ∃ old, pairs.lookup arg.1 = some old ∧
        outerClass old = outerClass arg.2 ∧ untyped old = untyped arg.2)
#check (defaults_class_distinction "double" "single" (by decide) none hash)
#check (callback_ignores_fields p a b hash)
#check (save_modes key hash args :
  saveState false key hash args = ⟨some 3, some hash, some key, .fields args⟩ ∧
  saveState true key hash args = ⟨none, none, none, .fields args⟩)
#check (saved_fields p a b hash)
#check (saved_callback_hit_iff p q a b "double" "double" hash hash false)
#check (invalidate_contract ud)
#check (validation_paths ⟨true, true, true, some false⟩)
#check (validation_priority ctx.reads ud key hash)
#check (direct_filter a hits)
#check (reuse_paths a hits (fun _ => force) force)
#check (request_identity ctx p a b)
#check (redraw_priority ctx p a b)
#check (redraw_miss ctx p a b)
#check (ordered_key_iff args (callback q a b) :
  parameterCell args = parameterCell (callback q a b) ↔ args = callback q a b)
#check (field_class_partition a [1, 1] [none] b items)
#check (argument_order a v args)
#check (resolved_request ctx p a b)
#check (redraw_cached_iff ctx p q a b x y hash library :
  ctx.saved = saveCallback library p a b hash →
    ((redraw ctx q x y).1 = .cached ↔ ctx.reads.findSome? validateRead = none ∧
      library = false ∧ hash = ctx.hash ∧ a = x ∧ b = y ∧ p = q))
#check (failed_redraw_expires ctx p a b :
  request ctx p a b = .ok false → ctx.mask = "partial_delay" →
  ctx.library = true ∨ ctx.mungeFailed = false → 2 ≤ p.lanes → ctx.editorFailed = true →
  ctx.saved.parameters ≠ .missing →
    (redraw ctx p a b).1 = .redrawError ∧
    (redraw ctx p a b).2 = {ctx.saved with state := none} ∧
    ∀ k h, sameState (redraw ctx p a b).2 k h = false)
end CacheClient

#check generatedWire_correct
#check previous_history
#check run_prefix
#check startup_pipeline
#check initial_previous_absent
#check previous_delivery
#check current_delivery
#check fixed_observed_order
