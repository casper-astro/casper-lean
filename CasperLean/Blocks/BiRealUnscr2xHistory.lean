import CasperLean.Blocks.BiRealUnscr2xContract

/-! Prefix causality and preservation of the packed-bus source domain. All
memory/lag preservation obligations are proved from the accepted executable
child machine; no child output behavior is an environmental hypothesis. -/
namespace Casper.BiRealUnscr2x

theorem count_prefix_consistency (c : Config) (evenA evenB : Nat → ReorderFamily.Output)
    (t : Nat) (he : ∀ s, s < t → evenA s = evenB s) :
    count c evenA t = count c evenB t := by
  apply counter_prefix_consistency
  · intro s hs
    simp only [counterReset, he s hs]
  · intro s hs
    simp only [counterEnable, he s hs]

theorem oddDelay_prefix_consistency (c : Config) (oddA oddB : Nat → ReorderFamily.Output)
    (t : Nat) (ho : ∀ s, s < t → oddA s = oddB s) :
    oddDelay c oddA t = oddDelay c oddB t := by
  apply enabledCell_prefix_consistency
  · intro s hs
    simp only [oddEnable, ho s hs]
  · intro s hs
    simp only [ho s hs]

theorem pairSpec_prefix_consistency (c : Config)
    (evenA evenB oddA oddB : Nat → ReorderFamily.Output) (t : Nat)
    (he : ∀ s, s ≤ t → evenA s = evenB s)
    (ho : ∀ s, s ≤ t → oddA s = oddB s) :
    pairSpec c evenA oddA t = pairSpec c evenB oddB t := by
  have hcount : counterSpec c evenA t = counterSpec c evenB t := by
    rw [← count_refines, ← count_refines]
    exact count_prefix_consistency c evenA evenB t (fun s hs => he s (by omega))
  have hodd : oddSpec c oddA t = oddSpec c oddB t := by
    rw [← odd_delay_refines, ← odd_delay_refines]
    exact oddDelay_prefix_consistency c oddA oddB t (fun s hs => ho s (by omega))
  simp only [pairSpec, selectedSpec, hcount, hodd, he t (Nat.le_refl t)]

theorem clockOptionDelay_prefix_consistency (d t : Nat) (a b : Nat → Option α)
    (h : ∀ s, s ≤ t → a s = b s) :
    clockOptionDelay d a t = clockOptionDelay d b t := by
  unfold clockOptionDelay
  split
  · exact h (t-d) (by omega)
  · rfl

theorem parent_prefix_consistency (c : Config) (hn : c.lanes ≠ 0)
    (evenA evenB oddA oddB : Nat → ReorderFamily.Output) (t : Nat)
    (he : ∀ s, s ≤ t → evenA s = evenB s)
    (ho : ∀ s, s ≤ t → oddA s = oddB s) :
    parentRun c evenA oddA t = parentRun c evenB oddB t := by
  rw [parent_refines c hn, parent_refines c hn]
  have hp : clockOptionDelay (latency c) (pairSpec c evenA oddA) t =
      clockOptionDelay (latency c) (pairSpec c evenB oddB) t := by
    apply clockOptionDelay_prefix_consistency
    intro s hs
    exact pairSpec_prefix_consistency c evenA evenB oddA oddB s
      (fun u hu => he u (by omega)) (fun u hu => ho u (by omega))
  have hr : clockOptionDelay (latency c) (fun s => some (counterReset c evenA s)) t =
      clockOptionDelay (latency c) (fun s => some (counterReset c evenB s)) t := by
    apply clockOptionDelay_prefix_consistency
    intro s hs
    simp only [counterReset, he s hs]
  have hv : clockOptionDelay (latency c) (fun s => some (evenA s).valid) t =
      clockOptionDelay (latency c) (fun s => some (evenB s).valid) t := by
    apply clockOptionDelay_prefix_consistency
    intro s hs
    rw [he s hs]
  simp only [parentSpec, dataSpec, hp, hr, hv]

/-- Every finite parent input prefix has the same public outputs under every
unbounded continuation. Initial RAM contents are the same explicit environment. -/
theorem run_prefix_consistency (c : Config) (hn : c.lanes ≠ 0)
    (x y : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (inputs : ∀ s, s ≤ t → x s = y s) :
    run c x ei oi t = run c y ei oi t := by
  apply parent_prefix_consistency c hn
  · intro s hs
    apply ReorderFamily.circuit_prefix_consistency
    intro u hu
    simp only [childInput, inputEnable, inputs u (by omega)]
  · intro s hs
    apply ReorderFamily.circuit_prefix_consistency
    intro u hu
    simp only [childInput, inputEnable, inputs u (by omega)]

theorem resolved_run_prefix_consistency (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x y : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (inputs : ∀ s, s ≤ t → x s = y s) :
    run c x ei oi t = run c y ei oi t :=
  run_prefix_consistency c (Nat.ne_of_gt (positive_dimensions p c hc).2.2.2.1)
    x y ei oi t inputs

theorem history_lookup_property (property : α → Prop) (items : List α)
    (index : Nat) (value : α) (found : items[index]? = some value)
    (all : ∀ item ∈ items, property item) : property value := by
  induction items generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have hv : head = value := by simpa using found
      subst value
      exact all head (by simp)
    | succ index =>
      apply ih index (by simpa using found)
      intro item hm
      exact all item (List.mem_cons_of_mem head hm)

theorem reorder_lag_property (property : α → Prop) (fill current : α)
    (delay : Nat) (history : List ReorderFamily.Snapshot)
    (extract : ReorderFamily.Snapshot → α)
    (hf : property fill) (hc : property current)
    (hh : ∀ item ∈ history, property (extract item)) :
    property (ReorderFamily.lag fill delay current history extract) := by
  unfold ReorderFamily.lag
  split
  · exact hc
  · cases h : history[delay-1]? with
    | none => simpa [h] using hf
    | some item =>
      have hi := history_lookup_property (fun item => property (extract item))
        history (delay-1) item h hh
      simpa [h] using hi

def LaneProperty (property : ReorderFamily.Word → Prop) (data : ReorderFamily.LaneData) : Prop :=
  ∀ lane, property (data lane)

def SnapshotProperty (property : ReorderFamily.Word → Prop)
    (sample : ReorderFamily.Snapshot) : Prop :=
  LaneProperty property sample.encodedData ∧
  LaneProperty property sample.request.data ∧
  LaneProperty property sample.physical.data ∧
  LaneProperty property sample.rawData.value

def StateProperty (property : ReorderFamily.Word → Prop) (state : ReorderFamily.State) : Prop :=
  (∀ address, LaneProperty property (state.dataMemory address).value) ∧
  ∀ sample ∈ state.history, SnapshotProperty property sample

theorem reorder_encode_property (c : ReorderFamily.Resolved)
    (hn : ReorderFamily.isWide c = false) (property : ReorderFamily.Word → Prop)
    (input : ReorderFamily.LaneData) (hi : LaneProperty property input) :
    LaneProperty property (ReorderFamily.encodeLanes c input) := by
  intro lane
  simpa [ReorderFamily.encodeLanes, ReorderFamily.encodeData, hn] using hi lane

theorem reorder_sample_property (c : ReorderFamily.Resolved)
    (hn : ReorderFamily.isWide c = false) (property : ReorderFamily.Word → Prop)
    (fill : ReorderFamily.LaneData) (time : Nat) (input : ReorderFamily.Input)
    (state : ReorderFamily.State) (hf : LaneProperty property fill)
    (hi : LaneProperty property input.data) (hs : StateProperty property state) :
    SnapshotProperty property (ReorderFamily.sampleAt c fill time input state) := by
  have encoded := reorder_encode_property c hn property input.data hi
  have request : LaneProperty property
      (ReorderFamily.requestAt c fill input state (ReorderFamily.addressesAt c time input state)).data := by
    apply reorder_lag_property (LaneProperty property) fill (ReorderFamily.encodeLanes c input.data)
      (ReorderFamily.inputDelay c) state.history (fun item => item.encodedData) hf encoded
    intro item hm
    exact (hs.2 item hm).1
  have physical : LaneProperty property
      (ReorderFamily.physicalRequest c fill state
        (ReorderFamily.requestAt c fill input state (ReorderFamily.addressesAt c time input state))).data := by
    apply reorder_lag_property (fun req : ReorderFamily.Request => LaneProperty property req.data)
      (ReorderFamily.emptyRequest fill)
      (ReorderFamily.requestAt c fill input state (ReorderFamily.addressesAt c time input state))
      (ReorderFamily.memoryInputStage c) state.history (fun item => item.request) hf request
    intro item hm
    exact (hs.2 item hm).2.1
  exact ⟨encoded, request, physical, hs.1 _⟩

theorem reorder_memoryTick_property (property : α → Prop)
    (memory : ReorderFamily.Memory κ α) [DecidableEq κ]
    (write : Option (ReorderFamily.Write κ α))
    (hm : ∀ address, property (memory address).value)
    (hw : ∀ event, write = some event → property event.value) :
    ∀ address, property (ReorderFamily.memoryTick memory write address).value := by
  cases write with
  | none => exact hm
  | some event =>
    intro address
    unfold ReorderFamily.memoryTick ReorderFamily.memoryStep
    dsimp only
    split
    · exact hw event rfl
    · exact hm address

theorem reorder_tick_property (c : ReorderFamily.Resolved)
    (hn : ReorderFamily.isWide c = false) (property : ReorderFamily.Word → Prop)
    (fill : ReorderFamily.LaneData) (time : Nat) (input : ReorderFamily.Input)
    (state : ReorderFamily.State) (hf : LaneProperty property fill)
    (hi : LaneProperty property input.data) (hs : StateProperty property state) :
    StateProperty property (ReorderFamily.tick c fill time input state) := by
  have sample := reorder_sample_property c hn property fill time input state hf hi hs
  constructor
  · apply reorder_memoryTick_property (LaneProperty property) _ _ hs.1
    intro event he
    change ReorderFamily.dataWriteAt c time
      (ReorderFamily.sampleAt c fill time input state).physical = some event at he
    unfold ReorderFamily.dataWriteAt at he
    split at he
    · cases he
      exact sample.2.2.1
    · contradiction
  · intro item hm
    change item ∈ ReorderFamily.sampleAt c fill time input state :: state.history at hm
    rcases List.mem_cons.mp hm with same | old
    · subst item
      exact sample
    · exact hs.2 item old

theorem reorder_state_property (c : ReorderFamily.Resolved)
    (hn : ReorderFamily.isWide c = false) (property : ReorderFamily.Word → Prop)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (hi : ∀ t, LaneProperty property (trace t).data)
    (hm : ∀ address, LaneProperty property (initial address))
    (hz : ∀ word, property word → property (ReorderFamily.zeroWord word))
    (t : Nat) : StateProperty property (ReorderFamily.stateAt c trace initial t) := by
  have fill : LaneProperty property (ReorderFamily.zeroData c (trace 0)) := by
    intro lane
    apply hz
    exact reorder_encode_property c hn property (trace 0).data (hi 0) lane
  induction t with
  | zero =>
    constructor
    · intro address
      change LaneProperty property
        (if ReorderFamily.genericMemory c then initial address.2 else
          ReorderFamily.zeroData c (trace 0))
      split
      · exact hm address.2
      · exact fill
    · intro item member
      simp [ReorderFamily.stateAt, ReorderFamily.initialState] at member
  | succ t ih =>
    exact reorder_tick_property c hn property _ t (trace t) _ fill (hi t) ih

/-- Every public child word satisfies any input/initial-word property preserved
by zero fill. This includes all metadata and the full unsigned packed range. -/
theorem reorder_output_property (c : ReorderFamily.Resolved)
    (hn : ReorderFamily.isWide c = false) (property : ReorderFamily.Word → Prop)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (hi : ∀ t, LaneProperty property (trace t).data)
    (hm : ∀ address, LaneProperty property (initial address))
    (hz : ∀ word, property word → property (ReorderFamily.zeroWord word))
    (t : Nat) : ∀ word ∈ (ReorderFamily.circuitAt c trace initial t).data, property word := by
  have state := reorder_state_property c hn property trace initial hi hm hz t
  have fill : LaneProperty property (ReorderFamily.zeroData c (trace 0)) := by
    intro lane
    apply hz
    exact reorder_encode_property c hn property (trace 0).data (hi 0) lane
  have sample := reorder_sample_property c hn property _ t (trace t) _ fill (hi t) state
  have output : LaneProperty property
      (ReorderFamily.outputCell c (ReorderFamily.zeroData c (trace 0))
        (ReorderFamily.stateAt c trace initial t)
        (ReorderFamily.sampleAt c (ReorderFamily.zeroData c (trace 0)) t (trace t)
          (ReorderFamily.stateAt c trace initial t))).value := by
    apply reorder_lag_property (fun cell : ReorderFamily.Cell ReorderFamily.LaneData =>
      LaneProperty property cell.value) _ _ _ _ _ fill sample.2.2.2
    intro item member
    exact (state.2 item member).2.2.2
  intro word member
  change word ∈ (List.range c.lanes).map _ at member
  obtain ⟨lane, _, rfl⟩ := List.mem_map.mp member
  exact output lane

theorem canonical_zeroWord (c : Config) (word : ReorderFamily.Word)
    (hw : CanonicalWord c word) : CanonicalWord c (ReorderFamily.zeroWord word) := by
  exact ⟨hw.1, hw.2.1, hw.2.2.1, Nat.pow_pos (by decide)⟩

theorem successful_children_nonwide (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) :
    ReorderFamily.isWide c.even = false ∧ ReorderFamily.isWide c.odd = false := by
  obtain ⟨_, f⟩ := successful_conditions p c hc
  obtain ⟨hb0, hbc⟩ := resolved_bram_ceiling p c hc
  have he : c.even = resolvedReorder p false :=
    ReorderFamily.Resolution.ready.inj (f.evenReady.symm.trans (reorder_children_ready p false hb0 hbc))
  have ho : c.odd = resolvedReorder p true :=
    ReorderFamily.Resolution.ready.inj (f.oddReady.symm.trans (reorder_children_ready p true hb0 hbc))
  rw [he, ho]
  simp [resolvedReorder, ReorderFamily.isWide, ReorderFamily.resolveEmission,
    ReorderFamily.makeRawPlan, reorderParameters]

theorem canonical_child_words (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (legal : CanonicalInputs c x ei oi) (t : Nat) :
    (∀ word ∈ (evenOutput c x ei t).data, CanonicalWord c word) ∧
    (∀ word ∈ (oddOutput c x oi t).data, CanonicalWord c word) := by
  obtain ⟨he, ho⟩ := successful_children_nonwide p c hc
  constructor
  · apply reorder_output_property c.even he (CanonicalWord c)
      (childInput c x false) (childInitial ei)
    · intro s lane
      exact (legal.1 s).1
    · intro address lane
      exact (legal.2 address).1
    · exact canonical_zeroWord c
  · apply reorder_output_property c.odd ho (CanonicalWord c)
      (childInput c x true) (childInitial oi)
    · intro s lane
      exact (legal.1 s).2
    · intro address lane
      exact (legal.2 address).2
    · exact canonical_zeroWord c

theorem canonical_outputEvent (c : Config) (odd : Bool) (output : ReorderFamily.Output)
    (hw : ∀ word ∈ output.data, CanonicalWord c word) :
    CanonicalWord c (outputEvent c odd output).word := by
  cases hd : output.data with
  | nil => simpa [outputEvent, hd] using canonical_zero c
  | cons head tail =>
    have hh : CanonicalWord c head := hw head (by simp [hd])
    simpa [outputEvent, hd] using hh

theorem canonical_child_events (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (legal : CanonicalInputs c x ei oi) (t : Nat) :
    CanonicalWord c (outputEvent c false (evenOutput c x ei t)).word ∧
    CanonicalWord c (outputEvent c true (oddOutput c x oi t)).word := by
  obtain ⟨he, ho⟩ := canonical_child_words p c hc x ei oi legal t
  exact ⟨canonical_outputEvent c false _ he, canonical_outputEvent c true _ ho⟩


/-- The total decoder is only fed canonical packed buses on the represented
source domain, including the held odd event across arbitrary stalls. -/
theorem canonical_pairSpec (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (legal : CanonicalInputs c x ei oi)
    (t : Nat) (pair : BusEvent × BusEvent)
    (hp : pairSpec c (evenOutput c x ei) (oddOutput c x oi) t = some pair) :
    CanonicalWord c pair.1.word ∧ CanonicalWord c pair.2.word := by
  have every := canonical_child_events p c hc x ei oi legal
  unfold pairSpec selectedSpec at hp
  split at hp
  · simp only [Option.map_some, Option.some.injEq] at hp
    cases hp
    exact ⟨(every t).1, (every t).1⟩
  · unfold oddSpec at hp
    cases hs : latestEnabled (oddEnable c (oddOutput c x oi)) t with
    | none => simp [hs] at hp
    | some index =>
      simp only [hs, Option.map_some, Option.some.injEq] at hp
      cases hp
      exact ⟨(every t).1, (every index).2⟩

theorem canonical_joined (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (legal : CanonicalInputs c x ei oi)
    (t : Nat) (pair : BusEvent × BusEvent)
    (hp : joined c (evenOutput c x ei) (oddOutput c x oi) t = some pair) :
    CanonicalWord c pair.1.word ∧ CanonicalWord c pair.2.word := by
  rw [joined_refines, Blocks.HilbertFamily.pipeline_formula] at hp
  split at hp
  · exact canonical_pairSpec p c hc x ei oi legal (t-1) pair hp
  · contradiction

end Casper.BiRealUnscr2x
