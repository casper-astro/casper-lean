import CasperLean.Blocks.SnapAdcModel

/-!
# SNAP ADC component and repaired source simulation contracts

The public specification selects a signed fixed-point format and applies the
independently defined arithmetic specification to each input event. It never
calls the graph interpreter or executable gateway conversion. All histories,
all twelve lanes, and all resolved per-lane Gateway settings are quantified.
-/

namespace Casper.Blocks.SnapAdc

def specificationWord (g : GatewaySetting) (s : Sample) : Word :=
  ⟨gatewaySpecCode g s,
   (gatewaySpecCode g s % (2 ^ g.width.bits : Int)).toNat,
   g.width.bits, g.width.binPt⟩

def specificationAt (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Tagged Word) :=
  match i t l with
  | none => none
  | some s => some ⟨t, l, specificationWord (setting p m l) s⟩

theorem gateway_refines_specification (g : GatewaySetting) (s : Sample) :
    gatewayWord g s = specificationWord g s := by
  simp [gatewayWord, specificationWord, convertBits, convertCode_eq_spec]

/-- The complete output equation for the represented graph. No premise assumes
any output, child correctness, useful input, or equivalence of implementations. -/
theorem simulation_contract (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t : Nat) (l : Lane) :
    outputAt p m i t l = specificationAt p m i t l ∧ stateAt i t = () := by
  constructor
  · rw [outputAt_direct]
    cases h : i t l <;>
      simp [specificationAt, h, gateway_refines_specification]
  · exact no_circuit_state i t

theorem exact_numerical_delivery (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t : Nat) (l : Lane) (s : Sample) (h : i t l = some s) :
    outputAt p m i t l = some
      ⟨t, l, ⟨gatewaySpecCode (setting p m l) s,
        (gatewaySpecCode (setting p m l) s %
          (2 ^ (selectedWidth p.resolution).bits : Int)).toNat,
        (selectedWidth p.resolution).bits, (selectedWidth p.resolution).binPt⟩⟩ := by
  rw [(simulation_contract p m i t l).1]
  simp [specificationAt, specificationWord, setting, h]

theorem presence_exact (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    (outputAt p m i t l).isSome = (i t l).isSome := by
  rw [outputAt_direct]
  cases i t l <;> rfl

theorem absent_exact (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : outputAt p m i t l = none ↔ i t l = none := by
  rw [outputAt_direct]
  cases i t l <;> simp

theorem event_origin (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word) (h : outputAt p m i t l = some w) :
    w.clock = t ∧ w.lane = l ∧
      ∃ s, i t l = some s ∧ w.value = specificationWord (setting p m l) s := by
  rw [(simulation_contract p m i t l).1] at h
  cases hi : i t l with
  | none => simp [specificationAt, hi] at h
  | some s =>
      have hw : (⟨t, l, specificationWord (setting p m l) s⟩ : Tagged Word) = w := by
        simpa [specificationAt, hi] using h
      subst w
      exact ⟨rfl, rfl, s, rfl, rfl⟩

theorem zero_latency_delivery (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (s : Sample) (h : i t l = some s) :
    outputAt p m i t l = some ⟨t, l, specificationWord (setting p m l) s⟩ := by
  rw [(simulation_contract p m i t l).1]
  simp [specificationAt, h]

theorem productive_every_present_event (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t : Nat) (l : Lane) (h : (i t l).isSome = true) :
    ∃ w, outputAt p m i t l = some w ∧ w.clock = t ∧ w.lane = l := by
  cases hi : i t l with
  | none => simp [hi] at h
  | some s =>
      exact ⟨⟨t, l, specificationWord (setting p m l) s⟩,
        zero_latency_delivery p m i t l s hi, rfl, rfl⟩

theorem no_duplicate_event_identity (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t u : Nat) (l k : Lane) (a b : Tagged Word)
    (ha : outputAt p m i t l = some a) (hb : outputAt p m i u k = some b)
    (hid : (a.clock, a.lane) = (b.clock, b.lane)) : t = u ∧ l = k := by
  have ea := event_origin p m i t l a ha
  have eb := event_origin p m i u k b hb
  simpa [ea.1, ea.2.1, eb.1, eb.2.1] using hid

theorem clock_order_preserved (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t u : Nat) (l k : Lane) (a b : Tagged Word)
    (ha : outputAt p m i t l = some a) (hb : outputAt p m i u k = some b)
    (htu : t < u) : a.clock < b.clock := by
  rw [(event_origin p m i t l a ha).1, (event_origin p m i u k b hb).1]
  exact htu

theorem lane_isolation (p : Parameters) (m : GatewayModes) (i j : InputHistory)
    (t : Nat) (l : Lane) (h : i t l = j t l) :
    outputAt p m i t l = outputAt p m j t l := by
  rw [outputAt_direct, outputAt_direct, h]

theorem configuration_independence (p q : Parameters) (m : GatewayModes)
    (i : InputHistory) (h : selectedWidth p.resolution = selectedWidth q.resolution)
    (t : Nat) (l : Lane) : outputAt p m i t l = outputAt q m i t l := by
  rw [outputAt_direct, outputAt_direct]
  simp [setting, h]

theorem output_metadata (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word) (h : outputAt p m i t l = some w) :
    w.value.nBits = (selectedWidth p.resolution).bits ∧
    w.value.binPt = (selectedWidth p.resolution).binPt := by
  obtain ⟨_, _, s, _, hw⟩ := event_origin p m i t l w h
  rw [hw]
  exact ⟨rfl, rfl⟩

theorem run_length (p : Parameters) (m : GatewayModes) (i : InputHistory) (n : Nat) :
    (run p m i n).length = n := by simp [run]

theorem run_zero (p : Parameters) (m : GatewayModes) (i : InputHistory) :
    run p m i 0 = [] := rfl

theorem unbounded_history_contract (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (n : Nat) :
    run p m i n = (List.range n).map (fun t l => specificationAt p m i t l) := by
  unfold run
  apply congrArg (List.map · (List.range n))
  funext t l
  exact (simulation_contract p m i t l).1

theorem finite_prefix_consistency (p : Parameters) (m : GatewayModes)
    (i j : InputHistory) (n : Nat) (h : ∀ t, t < n → i t = j t) :
    run p m i n = run p m j n := by
  unfold run
  apply List.map_congr_left
  intro t ht
  funext l
  apply lane_isolation
  exact congrFun (h t (List.mem_range.mp ht)) l

theorem horizon_extension (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (n : Nat) : run p m i (n + 1) = run p m i n ++ [outputAt p m i n] := by
  simp [run, List.range_succ]

def constantInput (s : Sample) : InputHistory := fun _ _ => some s

theorem useful_operation_all_configurations (p : Parameters) (m : GatewayModes)
    (s : Sample) (t : Nat) (l : Lane) :
    outputAt p m (constantInput s) t l =
      some ⟨t, l, specificationWord (setting p m l) s⟩ :=
  zero_latency_delivery p m (constantInput s) t l s rfl

theorem equal_payloads_preserve_distinct_origins (p : Parameters) (m : GatewayModes)
    (s : Sample) (t u : Nat) (l k : Lane) (h : t ≠ u ∨ l ≠ k) :
    (t, l) ≠ (u, k) ∧
    outputAt p m (constantInput s) t l =
      some ⟨t, l, specificationWord (setting p m l) s⟩ ∧
    outputAt p m (constantInput s) u k =
      some ⟨u, k, specificationWord (setting p m k) s⟩ := by
  refine ⟨?_, useful_operation_all_configurations p m s t l,
    useful_operation_all_configurations p m s u k⟩
  intro e
  have es := Prod.mk.inj e
  rcases h with h | h
  · exact h es.1
  · exact h es.2

theorem absent_lane_does_not_stall_others (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t : Nat) (missing present : Lane) (s : Sample)
    (hm : i t missing = none) (hp : i t present = some s) :
    outputAt p m i t missing = none ∧
    outputAt p m i t present =
      some ⟨t, present, specificationWord (setting p m present) s⟩ :=
  ⟨(absent_exact p m i t missing).mpr hm, zero_latency_delivery p m i t present s hp⟩

/-! ## Source-facing repaired numerical contract -/

/-- Independent repaired word specification: explicit piecewise clipping and
Q1.11 rounding followed by the exact Q1.15 code. -/
def fixedSpecificationWord (p : Parameters) (g : GatewaySetting) (s : Sample) : Word :=
  if p.resolution = .finite 12 then
    ⟨twelveOutputSpec g.quantization s,
      (twelveOutputSpec g.quantization s % (65536 : Int)).toNat, 16, 15⟩
  else specificationWord g s

def fixedSpecificationAt (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Tagged Word) :=
  match i t l with
  | none => none
  | some s => some ⟨t, l, fixedSpecificationWord p (setting p m l) s⟩

theorem fixed_word_refines_specification (p : Parameters) (g : GatewaySetting) (s : Sample) :
    fixedWord p g s = fixedSpecificationWord p g s := by
  by_cases h : p.resolution = .finite 12 <;>
    simp [fixedWord, fixedSpecificationWord, isTwelveResolution, h,
      twelve_output_refines_spec, encodeBits, Width.modulus, Width.bits, powerTwo,
      gateway_refines_specification]

/-- Complete fixed graph refinement for arbitrary histories and twelve lanes.
Both source branches and all resolved numerical policies are quantified. -/
theorem fixed_simulation_contract (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t : Nat) (l : Lane) :
    fixedOutputAt p m i t l = fixedSpecificationAt p m i t l ∧ stateAt i t = () := by
  constructor
  · rw [fixed_output_direct]
    cases h : i t l <;> simp [fixedSpecificationAt, h, fixed_word_refines_specification]
  · exact no_circuit_state i t

theorem fixed_presence_exact (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    (fixedOutputAt p m i t l).isSome = (i t l).isSome := by
  rw [fixed_output_direct]
  cases i t l <;> rfl

theorem fixed_absent_exact (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : fixedOutputAt p m i t l = none ↔ i t l = none := by
  rw [fixed_output_direct]
  cases i t l <;> simp

theorem fixed_event_origin (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word) (h : fixedOutputAt p m i t l = some w) :
    w.clock = t ∧ w.lane = l ∧
      ∃ s, i t l = some s ∧ w.value = fixedSpecificationWord p (setting p m l) s := by
  rw [(fixed_simulation_contract p m i t l).1] at h
  cases hi : i t l with
  | none => simp [fixedSpecificationAt, hi] at h
  | some s =>
      have hw : (⟨t, l, fixedSpecificationWord p (setting p m l) s⟩ : Tagged Word) = w := by
        simpa [fixedSpecificationAt, hi] using h
      subst w
      exact ⟨rfl, rfl, s, rfl, rfl⟩

theorem fixed_zero_latency_delivery (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (s : Sample) (h : i t l = some s) :
    fixedOutputAt p m i t l = some ⟨t, l, fixedSpecificationWord p (setting p m l) s⟩ := by
  rw [(fixed_simulation_contract p m i t l).1]
  simp [fixedSpecificationAt, h]

theorem fixed_lane_isolation (p : Parameters) (m : GatewayModes) (i j : InputHistory)
    (t : Nat) (l : Lane) (h : i t l = j t l) :
    fixedOutputAt p m i t l = fixedOutputAt p m j t l := by
  rw [fixed_output_direct, fixed_output_direct, h]

theorem fixed_no_duplicate_event_identity (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (t u : Nat) (l k : Lane) (a b : Tagged Word)
    (ha : fixedOutputAt p m i t l = some a) (hb : fixedOutputAt p m i u k = some b)
    (hid : (a.clock, a.lane) = (b.clock, b.lane)) : t = u ∧ l = k := by
  have ea := fixed_event_origin p m i t l a ha
  have eb := fixed_event_origin p m i u k b hb
  simpa [ea.1, ea.2.1, eb.1, eb.2.1] using hid

theorem fixed_output_metadata (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word) (h : fixedOutputAt p m i t l = some w) :
    w.value.nBits = (selectedWidth p.resolution).bits ∧
    w.value.binPt = (selectedWidth p.resolution).binPt := by
  obtain ⟨_, _, s, _, hw⟩ := fixed_event_origin p m i t l w h
  rw [hw]
  by_cases hr : p.resolution = .finite 12 <;>
    simp [fixedSpecificationWord, specificationWord, setting, hr, selectedWidth,
      Width.bits, Width.binPt] <;> decide

theorem fixed_unbounded_history_contract (p : Parameters) (m : GatewayModes)
    (i : InputHistory) (n : Nat) :
    fixedRun p m i n = (List.range n).map (fun t l => fixedSpecificationAt p m i t l) := by
  unfold fixedRun
  apply congrArg (List.map · (List.range n))
  funext t l
  exact (fixed_simulation_contract p m i t l).1

theorem fixed_finite_prefix_consistency (p : Parameters) (m : GatewayModes)
    (i j : InputHistory) (n : Nat) (h : ∀ t, t < n → i t = j t) :
    fixedRun p m i n = fixedRun p m j n := by
  unfold fixedRun
  apply List.map_congr_left
  intro t ht
  funext l
  apply fixed_lane_isolation
  exact congrFun (h t (List.mem_range.mp ht)) l

/-- A physical hardware code is delivered at the same event with correct
Q1.15 scaling, metadata, and raw output bits under every numerical policy. -/
theorem fixed_twelve_delivery (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) (z : Int) (hr : p.resolution = .finite 12)
    (hl : -2048 ≤ z) (hu : z ≤ 2047) (hi : i t l = some ⟨z, 11⟩) :
    fixedOutputAt p m i t l =
      some ⟨t, l, ⟨16 * z, encodeBits .w16 (16 * z), 16, 15⟩⟩ := by
  rw [fixed_output_direct]
  simp [hi, fixedWord, isTwelveResolution, hr,
    (fixed_twelve_grid_contract (m l).quantization z hl hu).2, setting]

/-- All six public mask combinations inherit the complete repaired graph and
runtime, with arbitrary rate, naming context, and input history. -/
theorem fixed_all_mask_modes_contract (inputs : Int) (w : Width) (rate : Rat)
    (name : String) (hm : MaskInputs inputs) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    MaskSelectable (maskMode inputs w rate name) ∧
    fixedNodes (maskMode inputs w rate name) = fixedNodesSpec (maskMode inputs w rate name) ∧
    fixedWires (maskMode inputs w rate name) = fixedWiresSpec (maskMode inputs w rate name) ∧
    fixedOutputAt (maskMode inputs w rate name) m i t l =
      fixedSpecificationAt (maskMode inputs w rate name) m i t l :=
  ⟨mask_mode_selectable inputs w rate name hm,
    (fixed_graph_contract _).1, (fixed_graph_contract _).2,
    (fixed_simulation_contract _ m i t l).1⟩

end Casper.Blocks.SnapAdc
