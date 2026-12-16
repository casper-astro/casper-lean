import CasperLean.Blocks.TwiddleStageTwoCompleteCircuit

/-!
# Arbitrary-history causality and source controls

The represented counter is sampled before the current clock transition.
Consequently source sync/valid at event `k` cannot change that event's data
phase, although those current controls are themselves delivered on the public
sideband ports. All results quantify over arbitrary histories and all resolved
configurations; a finite-prefix execution is compatible with every extension.
-/

namespace Casper.TwiddleStage2

theorem delayedControl_startup (d : Nat) (s : Nat → Bool) (t : Nat)
    (ht : t < d) : delayedControl d s t = false := by
  simp [delayedControl, delay, Nat.not_le.mpr ht]

theorem delayedControl_delivery (d : Nat) (s : Nat → Bool) (k : Nat) :
    delayedControl d s (k + d) = s k := by
  simp [delayedControl]

/-- Counter-pin histories preceding the arrival of event `k` depend only on
the source controls strictly preceding `k`, including the BRAM fill interval. -/
theorem delayedControl_prefix (d k : Nat) (s₁ s₂ : Nat → Bool)
    (hs : ∀ i, i < k → s₁ i = s₂ i) (t : Nat) (ht : t < k + d) :
    delayedControl d s₁ t = delayedControl d s₂ t := by
  by_cases hd : d ≤ t
  · have hi : t - d < k := by omega
    simp [delayedControl, delay, hd, hs (t - d) hi]
  · simp [delayedControl, delay, hd]

theorem resetPin_delivery (c : Config) (h : History c) (k : Nat) :
    resetPin c h (k + c.bram) = h.sync k := by
  exact delayedControl_delivery c.bram h.sync k

theorem enablePin_delivery (c : Config) (h : History c) (k : Nat) :
    enablePin c h (k + c.bram) = if c.raw.async then h.valid k else true := by
  cases ha : c.raw.async <;> simp [enablePin, ha, delayedControl_delivery]

/-- The phase used for event `k` is independent of its current sync/valid and
every future control. In synchronous mode the unused valid history is free. -/
theorem phase_causality (c : Config) (h₁ h₂ : History c) (k : Nat)
    (hs : ∀ i, i < k → h₁.sync i = h₂.sync i)
    (hv : c.raw.async = true → ∀ i, i < k → h₁.valid i = h₂.valid i) :
    phase c h₁ (k + c.bram) = phase c h₂ (k + c.bram) := by
  unfold phase
  apply congrArg (selector c.counterWidth)
  apply counter_prefix_consistency
  · intro t ht
    exact delayedControl_prefix c.bram k h₁.sync h₂.sync hs t ht
  · intro t ht
    cases ha : c.raw.async with
    | false => simp [enablePin, ha]
    | true =>
        simpa [enablePin, ha] using
          delayedControl_prefix c.bram k h₁.valid h₂.valid (hv ha) t ht

theorem specificationPhase_causality (c : Config) (h₁ h₂ : History c) (k : Nat)
    (hs : ∀ i, i < k → h₁.sync i = h₂.sync i)
    (hv : c.raw.async = true → ∀ i, i < k → h₁.valid i = h₂.valid i) :
    specificationPhase c h₁ k = specificationPhase c h₂ k := by
  rw [← phase_contract, ← phase_contract]
  exact phase_causality c h₁ h₂ k hs hv

/-- Data needs only the current input payloads and earlier controls. Histories
may differ in every other data sample and in current/future controls. -/
theorem execute_data_causality (c : Config) (h₁ h₂ : History c) (k : Nat)
    (ha : h₁.ai k = h₂.ai k) (hb : h₁.bi k = h₂.bi k)
    (hs : ∀ i, i < k → h₁.sync i = h₂.sync i)
    (hv : c.raw.async = true → ∀ i, i < k → h₁.valid i = h₂.valid i) :
    (execute c h₁ (k + c.total)).ao = (execute c h₂ (k + c.total)).ao ∧
    (execute c h₁ (k + c.total)).bwo = (execute c h₂ (k + c.total)).bwo := by
  have hp := specificationPhase_causality c h₁ h₂ k hs hv
  simp [execute_delivery, deliveredCycle, ha, hb, hp]

/-- For equality of the entire public cycle, current sidebands must also
agree: they are payloads of syncOut and optional dvo, not phase inputs yet. -/
theorem execute_event_causality (c : Config) (h₁ h₂ : History c) (k : Nat)
    (ha : h₁.ai k = h₂.ai k) (hb : h₁.bi k = h₂.bi k)
    (hs : ∀ i, i < k → h₁.sync i = h₂.sync i)
    (hv : c.raw.async = true → ∀ i, i < k → h₁.valid i = h₂.valid i)
    (hsk : h₁.sync k = h₂.sync k)
    (hvk : c.raw.async = true → h₁.valid k = h₂.valid k) :
    execute c h₁ (k + c.total) = execute c h₂ (k + c.total) := by
  have hp := specificationPhase_causality c h₁ h₂ k hs hv
  cases hasync : c.raw.async with
  | false => simp [execute_delivery, deliveredCycle, ha, hb, hsk, hp, hasync]
  | true => simp [execute_delivery, deliveredCycle, ha, hb, hsk, hp, hasync, hvk hasync]

/-- Finite executable prefix, including absent startup cycles. -/
def runPrefix (c : Config) (h : History c) (count : Nat) : List (Cycle c) :=
  (List.range count).map (execute c h)

theorem runPrefix_length (c : Config) (h : History c) (count : Nat) :
    (runPrefix c h count).length = count := by simp [runPrefix]

theorem runPrefix_extension (c : Config) (h : History c) (count extra : Nat) :
    (runPrefix c h (count + extra)).take count = runPrefix c h count := by
  simp only [runPrefix, List.range_add, List.map_append]
  exact List.take_left' (by simp)

/-- All outputs through delivery of events below `count` are invariant under
arbitrary continuation of the input history. This includes fill and count=0. -/
theorem runPrefix_causality (c : Config) (h₁ h₂ : History c) (count : Nat)
    (ha : ∀ i, i < count → h₁.ai i = h₂.ai i)
    (hb : ∀ i, i < count → h₁.bi i = h₂.bi i)
    (hs : ∀ i, i < count → h₁.sync i = h₂.sync i)
    (hv : c.raw.async = true → ∀ i, i < count → h₁.valid i = h₂.valid i) :
    runPrefix c h₁ (count + c.total) = runPrefix c h₂ (count + c.total) := by
  apply List.map_congr_left
  intro t ht
  have ht' : t < count + c.total := List.mem_range.mp ht
  by_cases hfill : t < c.total
  · rw [execute_startup c h₁ t hfill, execute_startup c h₂ t hfill]
  · have hk : t - c.total < count := by omega
    have heq : t = (t - c.total) + c.total := by omega
    rw [heq]
    apply execute_event_causality
    · exact ha (t - c.total) hk
    · exact hb (t - c.total) hk
    · intro i hi
      exact hs i (by omega)
    · intro hasync i hi
      exact hv hasync i (by omega)
    · exact hs (t - c.total) hk
    · intro hasync
      exact hv hasync (t - c.total) hk

/-- Full source-input transition law at event `k`'s delayed counter pins.
Reset wins over invalid data, and only the counter is held by async invalid. -/
theorem source_counter_transition (c : Config) (h : History c) (k : Nat) :
    counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram + 1) =
      if h.sync k then 0 else
      if c.raw.async && !h.valid k then
        counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram)
      else
        (counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram) + 1) %
          (2 ^ c.counterWidth) := by
  rw [counter]
  unfold counterStep
  rw [resetPin_delivery, enablePin_delivery]
  cases h.sync k <;> cases h.valid k <;> cases c.raw.async <;> simp

theorem source_reset_priority (c : Config) (h : History c) (k : Nat)
    (hs : h.sync k = true) :
    counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram + 1) = 0 := by
  simp [source_counter_transition, hs]

theorem source_invalid_hold (c : Config) (h : History c) (k : Nat)
    (ha : c.raw.async = true) (hs : h.sync k = false) (hv : h.valid k = false) :
    counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram + 1) =
      counter c.counterWidth (resetPin c h) (enablePin c h) (k + c.bram) := by
  simp [source_counter_transition, ha, hs, hv]

/-- Simultaneous source sync and invalid reset the next phase, while the
current data and both sidebands are still delivered at their ordinary time. -/
theorem source_sync_invalid (c : Config) (h : History c) (k : Nat)
    (ha : c.raw.async = true) (hs : h.sync k = true) (hv : h.valid k = false) :
    phase c h (k + c.bram + 1) = false ∧
    (execute c h (k + c.total)).ao = some ⟨k, h.ai k⟩ ∧
    (execute c h (k + c.total)).bwo.isSome = true ∧
    (execute c h (k + c.total)).syncOut = some ⟨k, true⟩ ∧
    (execute c h (k + c.total)).dvo = some ⟨k, false⟩ := by
  constructor
  · unfold phase
    rw [source_reset_priority c h k hs]
    exact (selector_false_iff c.counterWidth 0).mpr
      (counter_modulus_pos (c.counterWidth - 1))
  · simp [execute_delivery, deliveredCycle, ha, hs, hv]

/-- Before the first source event reaches the counter, async mode remains
zero; synchronous mode has already counted the BRAM fill clocks. -/
theorem counter_at_first_input (c : Config) (h : History c) :
    counter c.counterWidth (resetPin c h) (enablePin c h) c.bram =
      if c.raw.async then 0 else c.bram % (2 ^ c.counterWidth) := by
  have hs : ∀ t, t < c.bram → resetPin c h t = false := by
    intro t ht
    exact delayedControl_startup c.bram h.sync t ht
  cases ha : c.raw.async with
  | false =>
      have he : ∀ t, t < c.bram → enablePin c h t = true := by
        intro t _
        simp [enablePin, ha]
      have hc := counter_prefix_consistency c.counterWidth (resetPin c h) (enablePin c h)
        (fun _ => false) (fun _ => true) c.bram hs he
      simpa [ha, counter_free_running] using hc
  | true =>
      have he : ∀ t, t < c.bram → enablePin c h t = false := by
        intro t ht
        simpa [enablePin, ha] using delayedControl_startup c.bram h.valid t ht
      have hc := counter_prefix_consistency c.counterWidth (resetPin c h) (enablePin c h)
        (fun _ => false) (fun _ => false) c.bram hs he
      simpa [ha, counter_always_stalled] using hc

/-- A concrete legal input history exists at every resolved configuration;
floating negative zero is retained rather than asserted equal to positive zero. -/
def zeroHistory (c : Config) : History c :=
  { ai := fun _ _ => zeroWord c.widthTail
    bi := fun _ _ => zeroWord c.widthTail
    sync := fun _ => false
    valid := fun _ => true }

theorem productive_history_exists (c : Config) :
    ∃ h : History c,
      (∀ k, h.sync k = false ∧ h.valid k = true) ∧
      ∀ k, (execute c h (k + c.total)).ao =
          some ⟨k, fun _ => zeroWord c.widthTail⟩ ∧
        ∃ b, (execute c h (k + c.total)).bwo = some b ∧
          b.realEvent = k ∧ b.imagEvent = k := by
  refine ⟨zeroHistory c, ?_, ?_⟩
  · intro k
    exact ⟨rfl, rfl⟩
  · intro k
    constructor
    · simp [execute_delivery, deliveredCycle, zeroHistory]
    · exact delivery_identity c (zeroHistory c) k

end Casper.TwiddleStage2
