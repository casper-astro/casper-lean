import CasperLean.Blocks.SpeadUnpackContract

/-! Productive source traces and preserved source defects. All finite witnesses
are reduced by Lean's checked decision procedure. No vendor execution is claimed. -/
namespace Casper.Blocks.SpeadUnpack

/-- Default fixture under the repaired exact unsigned header-ID parser. -/
def fixtureConfig : Config := resolvedConfig RawConfig.default

/-- Literal anchor: the seven default item IDs, independent of the model's construction. -/
theorem fixture_expected_ids_literal :
    fixtureConfig.expectedIds =
      [0x800001, 0x800002, 0x800003, 0x800004, 0x801600, 0x801234, 0x1800] := by
  decide

/-- Literal anchor: the default SPEAD first header `53|04|03|05|0000|0007`. -/
theorem fixture_expected_header_literal :
    fixtureConfig.expectedHeader = 0x5304030500000007 := by
  decide

def fixtureSplitConfig : Config :=
  resolvedConfig { RawConfig.default with combineErrors := false }

/-- Distinct field values expose header order; item four carries the declared byte length. -/
def fixtureItemValue (declaredLength index : Nat) : Nat :=
  if index = 3 then declaredLength else 100 + index

def fixtureItemWord (c : Config) (declaredLength index : Nat) : Word :=
  BitVec.ofNat 64
    (c.expectedIds[index]! * 2 ^ (64 - c.idBits) + fixtureItemValue declaredLength index)

def fixtureWord (c : Config) (declaredLength t : Nat) : Word :=
  if t = 1 then BitVec.ofNat 64 c.expectedHeader
  else if t ≤ c.itemCount + 1 then fixtureItemWord c declaredLength (t - 2)
  else if t = c.itemCount + 2 then 17 else 34

/-- EOF delimiter, SPEAD first header, ordered item headers, and two payload words.
The last payload has EOF. Other clocks are invalid zero words. -/
def packetFixture (c : Config) (declaredLength t : Nat) : Input :=
  if t = 0 then ⟨0, false, true⟩
  else if t ≤ c.itemCount + 3 then
    ⟨fixtureWord c declaredLength t, true, decide (t = c.itemCount + 3)⟩
  else default

/-- For every configuration, a delimiter followed by unbounded valid service.
The finite header prefix is followed by ordinary data without further EOF edges. -/
def serviceFixture (c : Config) (t : Nat) : Input :=
  if t = 0 then ⟨0, false, true⟩ else ⟨fixtureWord c 2 t, true, false⟩

theorem service_valid_positive (c : Config) (t : Nat) (h : 0 < t) :
    (serviceFixture c t).valid = true := by
  have h0 : t ≠ 0 := by omega
  simp [serviceFixture, h0]

theorem service_eof_positive (c : Config) (t : Nat) (h : 0 < t) :
    (serviceFixture c t).eof = false := by
  have h0 : t ≠ 0 := by omega
  simp [serviceFixture, h0]

/-- Every configured header count is actually attainable from input-side service;
no hypothesis assumes a desired output or internal step contract. -/
theorem parameterized_header_service (c : Config) (n : Nat) (h : n ≤ c.headerLimit) :
    (run c (serviceFixture c) (n + 2)).control.armed = true ∧
    (run c (serviceFixture c) (n + 2)).control.count = n := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hn : n ≤ c.headerLimit := by omega
    obtain ⟨ha, hc⟩ := ih hn
    have hb : busy c (run c (serviceFixture c) (n + 2)).control = true := by
      simp [busy, ha, hc]
      omega
    have hv : (run c (serviceFixture c) (n + 2)).raw1.sample.valid = true := by
      change (serviceFixture c (n + 1)).valid = true
      exact service_valid_positive c (n + 1) (by omega)
    have hs : start (run c (serviceFixture c) (n + 2)) (serviceFixture c (n + 2)) = false := by
      change ((serviceFixture c (n + 1)).eof && !((serviceFixture c (n + 2)).eof)) = false
      rw [service_eof_positive c (n + 1) (by omega)]
      rfl
    have hd : finished c (run c (serviceFixture c) (n + 2)).control = false := by
      simp [finished, hb]
    change
      (step c (n + 2) (run c (serviceFixture c) (n + 2))
        (serviceFixture c (n + 2))).control.armed = true ∧
      (step c (n + 2) (run c (serviceFixture c) (n + 2))
        (serviceFixture c (n + 2))).control.count = n + 1
    simp [step, updateController, hd, hs, ha, hc, hb, hv]

/-- Parameterized useful operation: every header count has a legal service witness
that delivers the first payload with its exact source-event identity. -/
theorem parameterized_payload_progress (c : Config) :
    (observe c (run c (serviceFixture c) (c.headerLimit + 4))).valid64 = true ∧
    (observe c (run c (serviceFixture c) (c.headerLimit + 4))).dataOrigin =
      some (c.headerLimit + 1) := by
  obtain ⟨ha, hc⟩ := parameterized_header_service c c.headerLimit (by omega)
  have hb : busy c (run c (serviceFixture c) (c.headerLimit + 2)).control = false := by
    simp [busy, ha, hc]
  have hv : (run c (serviceFixture c) (c.headerLimit + 2)).raw1.sample.valid = true := by
    change (serviceFixture c (c.headerLimit + 1)).valid = true
    exact service_valid_positive c (c.headerLimit + 1) (by omega)
  constructor
  · change (run c (serviceFixture c) (c.headerLimit + 2)).raw1.sample.valid &&
      !(busy c (run c (serviceFixture c) (c.headerLimit + 2)).control) = true
    simp [hv, hb]
  · exact (data_delivery c (serviceFixture c) (c.headerLimit + 1)).2

theorem default_packet_delivers :
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).valid64 = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).data64 = 17 ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 13)).valid64 = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 13)).data64 = 34 ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 13)).eof64 = true := by
  decide

theorem split_packet_delivers :
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 2) 13)).valid64 = true ∧
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 2) 13)).data64 = 34 ∧
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 2) 13)).eof64 = true := by
  decide

theorem start_precedes_valid_witness :
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 11)).pktStart = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 11)).valid64 = false ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).pktStart = false ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).valid64 = true := by
  decide

theorem header_values_ordered_witness :
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).fields
      ⟨0, by decide⟩ = ⟨100, some 2⟩ ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).fields
      ⟨1, by decide⟩ = ⟨101, some 3⟩ ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).fields
      ⟨3, by decide⟩ = ⟨2, some 5⟩ ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).fields
      ⟨6, by decide⟩ = ⟨106, some 8⟩ := by
  decide

/-- Hand-written default SPEAD packet: an EOF delimiter, the literal first header, seven
literal item words (24-bit ID above a 40-bit value; item four declares 16 payload bytes),
then payload words 17 and 34, the last with EOF. Nothing is computed from `Config`. -/
def literalDefaultPacket : Nat → Input
  | 0 => ⟨0, false, true⟩
  | 1 => ⟨0x5304030500000007, true, false⟩
  | 2 => ⟨0x8000010000000064, true, false⟩
  | 3 => ⟨0x8000020000000065, true, false⟩
  | 4 => ⟨0x8000030000000066, true, false⟩
  | 5 => ⟨0x8000040000000010, true, false⟩
  | 6 => ⟨0x8016000000000068, true, false⟩
  | 7 => ⟨0x8012340000000069, true, false⟩
  | 8 => ⟨0x001800000000006a, true, false⟩
  | 9 => ⟨17, true, false⟩
  | 10 => ⟨34, true, true⟩
  | _ => default

/-- The literal packet is accepted cleanly by the default configuration: both payload words
are delivered, the declared length matches, and no first-header, item-ID or combined error
is raised at EOF. Wrong default constants would make this witness fail. -/
theorem literal_default_packet_clean :
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 12)).valid64 = true ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 12)).data64 = 17 ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 12)).lengthError = false ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 12)).fields
      ⟨3, by decide⟩ = ⟨16, some 5⟩ ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).valid64 = true ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).data64 = 34 ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).eof64 = true ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).headerError = false ∧
    anyItemError fixtureConfig
      (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).itemErrors = false ∧
    (observe fixtureConfig (run fixtureConfig literalDefaultPacket 13)).combinedError = false := by
  decide

/-- A 24-byte declaration with only two supplied words raises the combined error
at the actual EOF output, even when all IDs and the first header are correct. -/
theorem combined_pure_byte_length_mismatch_detected :
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 24) 12)).lengthError = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 24) 13)).eof64 = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 24) 13)).headerError = false ∧
    anyItemError fixtureConfig
      (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 24) 13)).itemErrors = false ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 24) 13)).combinedError = true := by
  decide

/-- Split mode preserves its earlier raw mismatch port; combined mode adds alignment. -/
theorem split_byte_length_mismatch_visible_before_eof :
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 24) 12)).lengthError = true ∧
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 24) 12)).eof64 = false ∧
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 24) 13)).lengthError = false ∧
    (observe fixtureSplitConfig
      (run fixtureSplitConfig (packetFixture fixtureSplitConfig 24) 13)).eof64 = true := by
  decide

/-- The old two-word numeric declaration is not a valid two-word byte length. -/
theorem word_unit_length_is_rejected :
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 12)).lengthError = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 13)).combinedError = true ∧
    (observe fixtureConfig (run fixtureConfig (packetFixture fixtureConfig 2) 13)).eof64 = true := by
  decide

def noDelimiterFixture (c : Config) (t : Nat) : Input :=
  ⟨fixtureWord c 2 (t + 1), true, false⟩

theorem startup_without_delimiter_passes_header_as_payload :
    (observe fixtureConfig
      (run fixtureConfig (noDelimiterFixture fixtureConfig) 3)).valid64 = true ∧
    (observe fixtureConfig
      (run fixtureConfig (noDelimiterFixture fixtureConfig) 3)).data64 =
        BitVec.ofNat 64 fixtureConfig.expectedHeader ∧
    (observe fixtureConfig
      (run fixtureConfig (noDelimiterFixture fixtureConfig) 3)).dataOrigin = some 0 ∧
    (run fixtureConfig (noDelimiterFixture fixtureConfig) 3).control.armed = false := by
  decide

/-- Inserting an invalid raw cycle holds the header capture count but does not stall
physical data registers. All later source timestamps are shifted by one. -/
def gapFixture (c : Config) (t : Nat) : Input :=
  if t < 4 then packetFixture c 2 t
  else if t = 4 then ⟨999, false, false⟩
  else packetFixture c 2 (t - 1)

theorem invalid_gap_holds_header_capture :
    (run fixtureConfig (gapFixture fixtureConfig) 5).control.count = 3 ∧
    (run fixtureConfig (gapFixture fixtureConfig) 6).control.count = 3 ∧
    (run fixtureConfig (gapFixture fixtureConfig) 7).control.count = 4 := by
  decide

theorem invalid_gap_still_moves_raw_data :
    (observe fixtureConfig (run fixtureConfig (gapFixture fixtureConfig) 7)).data64 = 999 ∧
    (observe fixtureConfig (run fixtureConfig (gapFixture fixtureConfig) 7)).dataOrigin = some 4 ∧
    (observe fixtureConfig (run fixtureConfig (gapFixture fixtureConfig) 7)).valid64 = false ∧
    (observe fixtureConfig (run fixtureConfig (gapFixture fixtureConfig) 13)).valid64 = true ∧
    (observe fixtureConfig (run fixtureConfig (gapFixture fixtureConfig) 13)).dataOrigin = some 10 := by
  decide

/-- An early EOF falling edge resets the header counter even while valid capture
is enabled. The bank nevertheless shifts that same source word. -/
def resetFixture (c : Config) (t : Nat) : Input :=
  if t = 3 then { packetFixture c 2 t with eof := true }
  else packetFixture c 2 t

theorem reset_and_valid_counter_priority_witness :
    (run fixtureConfig (resetFixture fixtureConfig) 4).control.count = 2 ∧
    (run fixtureConfig (resetFixture fixtureConfig) 5).control.count = 0 ∧
    (run fixtureConfig (resetFixture fixtureConfig) 5).bank
      ⟨0, by decide⟩ =
      ⟨(packetFixture fixtureConfig 2 3).data, some 3⟩ := by
  decide

/-- The reset input of the armed register wins over a simultaneous rearm. -/
theorem armed_reset_priority_witness :
    (updateController fixtureConfig
      ⟨true, fixtureConfig.headerLimit, true⟩ true true).armed = false ∧
    (updateController fixtureConfig
      ⟨true, fixtureConfig.headerLimit, true⟩ true true).count = 0 := by
  decide

def repeatedPayloadFixture (c : Config) (t : Nat) : Input :=
  if c.itemCount + 2 ≤ t ∧ t ≤ c.itemCount + 3 then
    { packetFixture c 2 t with data := 77 }
  else packetFixture c 2 t

theorem identical_payloads_preserve_distinct_events :
    (observe fixtureConfig
      (run fixtureConfig (repeatedPayloadFixture fixtureConfig) 12)).data64 = 77 ∧
    (observe fixtureConfig
      (run fixtureConfig (repeatedPayloadFixture fixtureConfig) 13)).data64 = 77 ∧
    (observe fixtureConfig
      (run fixtureConfig (repeatedPayloadFixture fixtureConfig) 12)).dataOrigin = some 9 ∧
    (observe fixtureConfig
      (run fixtureConfig (repeatedPayloadFixture fixtureConfig) 13)).dataOrigin = some 10 := by
  decide

def zeroMaxConfig : Config := resolvedConfig { RawConfig.default with maxPktLenBits := 0 }

theorem zero_max_bits_wraps_after_two_words :
    zeroMaxConfig.dataBits = 1 ∧
    (run zeroMaxConfig (packetFixture zeroMaxConfig 16) 11).dataCount = 1 ∧
    (run zeroMaxConfig (packetFixture zeroMaxConfig 16) 12).dataCount = 0 ∧
    (observe zeroMaxConfig (run zeroMaxConfig (packetFixture zeroMaxConfig 16) 12)).lengthError = true := by
  decide

def directOnlyConfig : Config :=
  resolvedConfig { RawConfig.default with directIds := [42], indirectIds := [] }

def indirectOnlyConfig : Config :=
  resolvedConfig { RawConfig.default with directIds := [], indirectIds := [42], combineErrors := false }

theorem singleton_direct_packet_productive :
    directOnlyConfig.itemCount = 5 ∧
    (observe directOnlyConfig (run directOnlyConfig (packetFixture directOnlyConfig 16) 10)).valid64 = true ∧
    (observe directOnlyConfig (run directOnlyConfig (packetFixture directOnlyConfig 16) 10)).dataOrigin = some 7 ∧
    (observe directOnlyConfig (run directOnlyConfig (packetFixture directOnlyConfig 16) 11)).combinedError = false := by
  decide

theorem singleton_indirect_packet_productive :
    indirectOnlyConfig.itemCount = 5 ∧
    (observe indirectOnlyConfig
      (run indirectOnlyConfig (packetFixture indirectOnlyConfig 2) 10)).valid64 = true ∧
    (observe indirectOnlyConfig
      (run indirectOnlyConfig (packetFixture indirectOnlyConfig 2) 11)).headerError = false ∧
    anyItemError indirectOnlyConfig
      (observe indirectOnlyConfig (run indirectOnlyConfig (packetFixture indirectOnlyConfig 2) 11)).itemErrors = false := by
  decide

def badIdFixture (c : Config) (t : Nat) : Input :=
  if t = 2 then { packetFixture c 16 t with data := 100 }
  else packetFixture c 16 t

theorem altered_identifier_is_detected :
    (observe fixtureConfig (run fixtureConfig (badIdFixture fixtureConfig) 13)).itemErrors
      ⟨0, by decide⟩ = true ∧
    (observe fixtureConfig (run fixtureConfig (badIdFixture fixtureConfig) 13)).combinedError = true := by
  decide

/-- Control depends only on input valid/EOF histories, not on any data word or ID.
The joint invariant includes the raw Boolean histories and control pipeline stages,
so the result is proved from transitions rather than assuming an internal contract. -/
theorem control_signals_ignore_data (c : Config) (u v : Nat → Input)
    (h : ∀ t, (u t).valid = (v t).valid ∧ (u t).eof = (v t).eof) (t : Nat) :
    (run c u t).control = (run c v t).control ∧
    (run c u t).raw1.sample.valid = (run c v t).raw1.sample.valid ∧
    (run c u t).raw1.sample.eof = (run c v t).raw1.sample.eof ∧
    (run c u t).raw2.sample.eof = (run c v t).raw2.sample.eof ∧
    (run c u t).valid1 = (run c v t).valid1 ∧
    (run c u t).valid2 = (run c v t).valid2 ∧
    (run c u t).eof1 = (run c v t).eof1 ∧
    (run c u t).eof2 = (run c v t).eof2 ∧
    (run c u t).done1 = (run c v t).done1 ∧
    (run c u t).dataCount = (run c v t).dataCount := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rcases ih with ⟨hc, hv, he, he2, hv1, _, he1, _, _, hd⟩
    rcases h t with ⟨hiV, hiE⟩
    simp [run, step, start, eofPulse, hc, hv, he, he2, hv1, he1, hd, hiV, hiE]

theorem public_control_ignores_data (c : Config) (u v : Nat → Input)
    (h : ∀ t, (u t).valid = (v t).valid ∧ (u t).eof = (v t).eof) (t : Nat) :
    (observe c (run c u t)).pktStart = (observe c (run c v t)).pktStart ∧
    (observe c (run c u t)).valid64 = (observe c (run c v t)).valid64 ∧
    (observe c (run c u t)).eof64 = (observe c (run c v t)).eof64 ∧
    (run c u t).dataCount = (run c v t).dataCount := by
  rcases control_signals_ignore_data c u v h t with
    ⟨_, _, _, _, _, hv2, _, he2, hDone, hCount⟩
  exact ⟨hDone, hv2, he2, hCount⟩

/-- Arbitrary header and payload values share the same successful service schedule. -/
theorem header_service_for_arbitrary_values (c : Config) (u : Nat → Input)
    (h : ∀ t, (u t).valid = (serviceFixture c t).valid ∧
      (u t).eof = (serviceFixture c t).eof) (n : Nat) (hn : n ≤ c.headerLimit) :
    (run c u (n + 2)).control.armed = true ∧
    (run c u (n + 2)).control.count = n := by
  have hc := (control_signals_ignore_data c u (serviceFixture c) h (n + 2)).1
  rw [hc]
  exact parameterized_header_service c n hn

/-- Input-side service suffices for useful operation for every configuration and
arbitrary word values; source tags identify the contributing event even for repeats. -/
theorem payload_progress_for_arbitrary_values (c : Config) (u : Nat → Input)
    (h : ∀ t, (u t).valid = (serviceFixture c t).valid ∧
      (u t).eof = (serviceFixture c t).eof) :
    (observe c (run c u (c.headerLimit + 4))).valid64 = true ∧
    (observe c (run c u (c.headerLimit + 4))).data64 = (u (c.headerLimit + 1)).data ∧
    (observe c (run c u (c.headerLimit + 4))).dataOrigin = some (c.headerLimit + 1) := by
  have hc := public_control_ignores_data c u (serviceFixture c) h (c.headerLimit + 4)
  exact ⟨hc.2.1.trans (parameterized_payload_progress c).1,
    (data_delivery c u (c.headerLimit + 1)).1,
    (data_delivery c u (c.headerLimit + 1)).2⟩

/-- Uniform port groups preserve their expected arity when serialized. -/
theorem uniform_flatten_length {α : Type} (rows : List (List α)) (width : Nat)
    (h : ∀ row ∈ rows, row.length = width) :
    rows.flatten.length = width * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hr : row.length = width := h row (by simp)
    have ht : ∀ r ∈ rows, r.length = width := by
      intro r hm
      exact h r (by simp [hm])
    simp [List.flatten_cons, hr, ih ht, Nat.mul_add] <;> omega

theorem serialized_public_port_count (c : Config) (o : Output c) :
    (publicPorts c o).length = c.outputCount := by
  have hi : (itemPorts c o).length =
      (if c.combineErrors then 1 else 2) * c.itemCount := by
    unfold itemPorts
    rw [uniform_flatten_length _ (if c.combineErrors then 1 else 2)]
    · simp
    · intro row hm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      cases hC : c.combineErrors <;> simp
  cases hC : c.combineErrors <;>
    simp [publicPorts, Config.outputCount, hi, hC] <;> omega

theorem serialized_control_port_prefix (c : Config) (o : Output c) :
    (publicPorts c o).take 4 =
      [.bit o.pktStart, .unsigned 64 o.data64.toNat, .bit o.valid64, .bit o.eof64] := by
  simp [publicPorts]

theorem serialized_combined_error_port (c : Config) (o : Output c)
    (h : c.combineErrors = true) :
    (publicPorts c o)[4]? = some (.bit o.combinedError) := by
  simp [publicPorts, h]

/-- In combined mode a length mismatch reaches the physical error port at EOF. -/
theorem serialized_length_error_reaches_combined (c : Config) (u : Nat → Input) (t : Nat)
    (hc : c.combineErrors = true)
    (hl : (observe c (run c u t)).lengthError = true) :
    (publicPorts c (observe c (run c u (t + 1))))[4]? = some (.bit true) := by
  rw [serialized_combined_error_port c _ hc, combined_includes_length_error c u t hl]

theorem serialized_split_error_ports (c : Config) (o : Output c)
    (h : c.combineErrors = false) :
    (publicPorts c o)[4]? = some (.bit o.headerError) ∧
    (publicPorts c o)[5]? = some (.bit o.lengthError) := by
  simp [publicPorts, h]

/-- Index transport through a known prefix, independent of the serialized values. -/
theorem append_past_prefix {α : Type} (xs ys : List α) (index : Nat) :
    (xs ++ ys)[xs.length + index]? = ys[index]? := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (x :: (xs ++ ys))[(xs.length + 1) + index]? = ys[index]?
    rw [show (xs.length + 1) + index = (xs.length + index) + 1 by omega]
    exact ih

theorem append_inside_prefix {α : Type} (xs ys : List α) (index : Nat)
    (h : index < xs.length) : (xs ++ ys)[index]? = xs[index]? := by
  induction xs generalizing index with
  | nil => simp at h
  | cons x xs ih =>
    cases index with
    | zero => rfl
    | succ index =>
      change (xs ++ ys)[index]? = xs[index]?
      apply ih
      simpa using h

/-- Each item group occupies exactly width consecutive positions after flattening. -/
theorem uniform_flatten_index {α : Type} (rows : List (List α)) (width index offset : Nat)
    (hOffset : offset < width) (hRows : ∀ row ∈ rows, row.length = width) :
    rows.flatten[width * index + offset]? =
      (rows[index]?).bind (fun row => row[offset]?) := by
  induction rows generalizing index with
  | nil => simp
  | cons row rows ih =>
    have hr : row.length = width := hRows row (by simp)
    have ht : ∀ r ∈ rows, r.length = width := by
      intro r hm
      exact hRows r (by simp [hm])
    cases index with
    | zero =>
      simpa [List.flatten_cons] using
        (append_inside_prefix row rows.flatten offset (by omega))
    | succ index =>
      change (row ++ rows.flatten)[width * (index + 1) + offset]? =
        (rows[index]?).bind (fun r => r[offset]?)
      have hi : width * (index + 1) + offset =
          row.length + (width * index + offset) := by
        rw [hr, Nat.mul_add]
        omega
      rw [hi, append_past_prefix]
      exact ih index ht

theorem combined_item_serialization (c : Config) (o : Output c)
    (h : c.combineErrors = true) (j : Fin c.itemCount) :
    (itemPorts c o)[j.val]? = some (.unsigned c.lowBits (o.fields j).value) := by
  unfold itemPorts
  have hu : ∀ row ∈ List.ofFn (fun k : Fin c.itemCount =>
      if c.combineErrors then [PortValue.unsigned c.lowBits (o.fields k).value]
      else [PortValue.unsigned c.lowBits (o.fields k).value, .bit (o.itemErrors k)]),
      row.length = 1 := by
    intro row hm
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
    simp [h]
  have hi := uniform_flatten_index _ 1 j.val 0 (by decide) hu
  simpa [h, j.isLt] using hi

theorem split_item_value_serialization (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (itemPorts c o)[2 * j.val]? = some (.unsigned c.lowBits (o.fields j).value) := by
  unfold itemPorts
  have hu : ∀ row ∈ List.ofFn (fun k : Fin c.itemCount =>
      if c.combineErrors then [PortValue.unsigned c.lowBits (o.fields k).value]
      else [PortValue.unsigned c.lowBits (o.fields k).value, .bit (o.itemErrors k)]),
      row.length = 2 := by
    intro row hm
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
    simp [h]
  have hi := uniform_flatten_index _ 2 j.val 0 (by decide) hu
  simpa [h, j.isLt] using hi

theorem split_item_error_serialization (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (itemPorts c o)[2 * j.val + 1]? = some (.bit (o.itemErrors j)) := by
  unfold itemPorts
  have hu : ∀ row ∈ List.ofFn (fun k : Fin c.itemCount =>
      if c.combineErrors then [PortValue.unsigned c.lowBits (o.fields k).value]
      else [PortValue.unsigned c.lowBits (o.fields k).value, .bit (o.itemErrors k)]),
      row.length = 2 := by
    intro row hm
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
    simp [h]
  have hi := uniform_flatten_index _ 2 j.val 1 (by decide) hu
  simpa [h, j.isLt] using hi

theorem serialized_combined_item_value_port (c : Config) (o : Output c)
    (h : c.combineErrors = true) (j : Fin c.itemCount) :
    (publicPorts c o)[c.valuePort j.val - 1]? =
      some (.unsigned c.lowBits (o.fields j).value) := by
  have hp : publicPorts c o =
      [.bit o.pktStart, .unsigned 64 o.data64.toNat, .bit o.valid64,
       .bit o.eof64, .bit o.combinedError] ++ itemPorts c o := by
    simp [publicPorts, h]
  have hi : c.valuePort j.val - 1 = 5 + j.val := by
    simp [Config.valuePort, h] <;> omega
  rw [hp, hi]
  exact (append_past_prefix _ (itemPorts c o) j.val).trans
    (combined_item_serialization c o h j)

theorem serialized_split_item_value_port (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (publicPorts c o)[c.valuePort j.val - 1]? =
      some (.unsigned c.lowBits (o.fields j).value) := by
  have hp : publicPorts c o =
      [.bit o.pktStart, .unsigned 64 o.data64.toNat, .bit o.valid64,
       .bit o.eof64, .bit o.headerError, .bit o.lengthError] ++ itemPorts c o := by
    simp [publicPorts, h]
  have hi : c.valuePort j.val - 1 = 6 + 2 * j.val := by
    simp [Config.valuePort, h] <;> omega
  rw [hp, hi]
  exact (append_past_prefix _ (itemPorts c o) (2 * j.val)).trans
    (split_item_value_serialization c o h j)

theorem serialized_split_item_error_port (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (publicPorts c o)[(c.itemErrorPort j.val).getD 0 - 1]? =
      some (.bit (o.itemErrors j)) := by
  have hp : publicPorts c o =
      [.bit o.pktStart, .unsigned 64 o.data64.toNat, .bit o.valid64,
       .bit o.eof64, .bit o.headerError, .bit o.lengthError] ++ itemPorts c o := by
    simp [publicPorts, h]
  have hi : (c.itemErrorPort j.val).getD 0 - 1 = 6 + (2 * j.val + 1) := by
    simp [Config.itemErrorPort, h] <;> omega
  rw [hp, hi]
  exact (append_past_prefix _ (itemPorts c o) (2 * j.val + 1)).trans
    (split_item_error_serialization c o h j)

end Casper.Blocks.SpeadUnpack
