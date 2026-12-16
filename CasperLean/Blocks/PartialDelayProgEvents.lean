import CasperLean.Blocks.PartialDelayProgProofs

namespace CasperLean.PartialDelayProg

universe u

/-- Identity is carried independently of payload equality: clock and lane. -/
abbrev Event := Nat × Nat

def tagged (selectors : Nat → Option (Fin n)) (t : Nat) : Input Event n :=
  ⟨selectors t, fun i => some (t, i.val)⟩

def fixedInputs (s : Fin n) (payload : Nat → Frame α n) (t : Nat) : Input α n :=
  ⟨some s, payload t⟩

/-- Closed event identity for arbitrary control histories, including startup and
    absent selectors.  The history specification contains no circuit evaluation. -/
theorem tagged_identity (c : Config) (selectors : Nat → Option (Fin c.lanes))
    (t : Nat) (i : Fin c.lanes) :
    run c (tagged selectors) t i =
      if c.latency ≤ t then
        match selectors (t - c.latency) with
        | none => none
        | some s =>
          if i.val + s.val < c.lanes then
            if t - c.latency = 0 then none
            else some (t - c.latency - 1, i.val + s.val)
          else some (t - c.latency, i.val + s.val - c.lanes)
      else none := by
  rw [run_eq_contract]
  by_cases hl : c.latency ≤ t
  · simp only [contract, hl, ite_true]
    cases hs : selectors (t - c.latency) with
    | none => simp [routedHistory, tagged, hs]
    | some s =>
      by_cases hw : i.val + s.val < c.lanes
      · by_cases hz : t - c.latency = 0
        · have hs0 : selectors 0 = some s := by simpa only [hz] using hs
          simp [routedHistory, tagged, hs0, hw, hz]
        · simp [routedHistory, tagged, hs, hw, hz]
      · simp [routedHistory, tagged, hs, hw]
  · simp [contract, hl]

/-- The inverse occurrence is not obtained by running the circuit. -/
def occurrenceClock (c : Config) (s j : Fin c.lanes) (q : Nat) : Nat :=
  q + c.latency + if s.val ≤ j.val then 1 else 0

def occurrenceLane (s j : Fin n) : Fin n :=
  if h : s.val ≤ j.val then ⟨j.val - s.val, by omega⟩
  else ⟨j.val + n - s.val, by omega⟩

/-- Every input event is delivered, including the first frame and every latency. -/
theorem fixed_delivery (c : Config) (s : Fin c.lanes) (payload : Nat → Frame α c.lanes)
    (q : Nat) (j : Fin c.lanes) :
    run c (fixedInputs s payload) (occurrenceClock c s j q) (occurrenceLane s j) =
      payload q j := by
  by_cases hj : s.val ≤ j.val
  · have ht : occurrenceClock c s j q = q + 1 + c.latency := by
      simp only [occurrenceClock, hj, ite_true]
      omega
    rw [ht]
    simp only [occurrenceLane, hj, dite_true]
    rw [previous_delivery c (fixedInputs s payload) q
      ⟨j.val - s.val, by omega⟩ s rfl (by dsimp; omega)]
    change payload q ⟨j.val - s.val + s.val, _⟩ = payload q j
    congr 1
    apply Fin.ext
    dsimp
    omega
  · have ht : occurrenceClock c s j q = q + c.latency := by
      simp [occurrenceClock, hj]
    rw [ht]
    simp only [occurrenceLane, hj, dite_false]
    rw [current_delivery c (fixedInputs s payload) q
      ⟨j.val + c.lanes - s.val, by omega⟩ s rfl (by dsimp; omega)]
    change payload q ⟨j.val + c.lanes - s.val + s.val - c.lanes, _⟩ = payload q j
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem fixed_tag_delivery (c : Config) (s j : Fin c.lanes) (q : Nat) :
    run c (tagged (fun _ => some s)) (occurrenceClock c s j q) (occurrenceLane s j) =
      some (q, j.val) := by
  exact fixed_delivery c s (fun t i => some (t, i.val)) q j

/-- Exact characterization of every occurrence rules out duplicate events and
    loss without assuming distinct payload values. -/
theorem fixed_occurrence_iff (c : Config) (s j i : Fin c.lanes) (q t : Nat) :
    run c (tagged (fun _ => some s)) t i = some (q, j.val) ↔
      t = occurrenceClock c s j q ∧ i = occurrenceLane s j := by
  constructor
  · intro h
    rw [tagged_identity] at h
    split at h
    · rename_i hl
      simp only at h
      by_cases hw : i.val + s.val < c.lanes
      · simp only [hw, ite_true] at h
        by_cases hz : t - c.latency = 0
        · simp [hz] at h
        · simp only [hz, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          have hj : s.val ≤ j.val := by omega
          constructor
          · simp only [occurrenceClock, hj, ite_true]
            omega
          · simp only [occurrenceLane, hj, dite_true]
            apply Fin.ext
            dsimp
            omega
      · simp only [hw, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        have hj : ¬s.val ≤ j.val := by omega
        constructor
        · simp only [occurrenceClock, hj, ite_false]
          omega
        · simp only [occurrenceLane, hj, dite_false]
          apply Fin.ext
          dsimp
          omega
    · simp at h
  · rintro ⟨rfl, rfl⟩
    exact fixed_tag_delivery c s j q

theorem fixed_unique_delivery (c : Config) (s j : Fin c.lanes) (q : Nat) :
    ∃ out : Nat × Fin c.lanes,
      run c (tagged (fun _ => some s)) out.1 out.2 = some (q, j.val) ∧
      ∀ t i, run c (tagged (fun _ => some s)) t i = some (q, j.val) →
        t = out.1 ∧ i = out.2 := by
  exact ⟨(occurrenceClock c s j q, occurrenceLane s j), fixed_tag_delivery c s j q,
    fun t i h => (fixed_occurrence_iff c s j i q t).mp h⟩

theorem fixed_event_unique (c : Config) (s j i₁ i₂ : Fin c.lanes) (q t₁ t₂ : Nat)
    (h₁ : run c (tagged (fun _ => some s)) t₁ i₁ = some (q, j.val))
    (h₂ : run c (tagged (fun _ => some s)) t₂ i₂ = some (q, j.val)) :
    t₁ = t₂ ∧ i₁ = i₂ := by
  obtain ⟨ht₁, hi₁⟩ := (fixed_occurrence_iff c s j i₁ q t₁).mp h₁
  obtain ⟨ht₂, hi₂⟩ := (fixed_occurrence_iff c s j i₂ q t₂).mp h₂
  exact ⟨ht₁.trans ht₂.symm, hi₁.trans hi₂.symm⟩

/-- Serial sample displacement, including mux-register latency. -/
def displacement (c : Config) (s : Fin c.lanes) : Nat :=
  (c.latency + 1) * c.lanes - s.val

theorem displacement_positive (c : Config) (s : Fin c.lanes) :
    0 < displacement c s := by
  simp only [displacement, Nat.add_mul, Nat.one_mul]
  omega

/-- Delivery and its absolute serial index, measured at the observed output. -/
theorem documented_delivery (c : Config) (s j : Fin c.lanes) (q : Nat) :
    run c (tagged (fun _ => some s)) (occurrenceClock c s j q) (occurrenceLane s j) =
      some (q, j.val) ∧
    occurrenceClock c s j q * c.lanes + (occurrenceLane s j).val =
      q * c.lanes + j.val + (c.lanes * (c.latency + 1) - s.val) := by
  refine ⟨fixed_tag_delivery c s j q, ?_⟩
  rw [Nat.mul_comm c.lanes]
  by_cases hj : s.val ≤ j.val
  · simp only [occurrenceClock, occurrenceLane, hj, ite_true, dite_true,
      Fin.val_mk, Nat.add_mul, Nat.one_mul]
    omega
  · simp only [occurrenceClock, occurrenceLane, hj, ite_false, dite_false,
      Fin.val_mk, Nat.add_mul, Nat.one_mul, Nat.add_zero]
    omega

theorem fixed_order (c : Config) (s j₁ j₂ : Fin c.lanes) (q₁ q₂ : Nat)
    (h : q₁ * c.lanes + j₁.val < q₂ * c.lanes + j₂.val) :
    occurrenceClock c s j₁ q₁ * c.lanes + (occurrenceLane s j₁).val <
      occurrenceClock c s j₂ q₂ * c.lanes + (occurrenceLane s j₂).val := by
  rw [(documented_delivery c s j₁ q₁).2, (documented_delivery c s j₂ q₂).2]
  omega

theorem fixed_observed_order (c : Config) (s j₁ j₂ i₁ i₂ : Fin c.lanes)
    (q₁ q₂ t₁ t₂ : Nat)
    (h₁ : run c (tagged (fun _ => some s)) t₁ i₁ = some (q₁, j₁.val))
    (h₂ : run c (tagged (fun _ => some s)) t₂ i₂ = some (q₂, j₂.val))
    (ho : t₁ * c.lanes + i₁.val < t₂ * c.lanes + i₂.val) :
    q₁ * c.lanes + j₁.val < q₂ * c.lanes + j₂.val := by
  obtain ⟨ht₁, hi₁⟩ := (fixed_occurrence_iff c s j₁ i₁ q₁ t₁).mp h₁
  obtain ⟨ht₂, hi₂⟩ := (fixed_occurrence_iff c s j₂ i₂ q₂ t₂).mp h₂
  rw [ht₁, hi₁, ht₂, hi₂, (documented_delivery c s j₁ q₁).2, (documented_delivery c s j₂ q₂).2] at ho
  omega

/-- A prefix of B input frames is fully delivered after at most L+1 clocks of drain. -/
theorem fixed_finite_drain (c : Config) (s j : Fin c.lanes) (q bound : Nat)
    (hq : q < bound) :
    occurrenceClock c s j q < bound + c.latency + 1 ∧
      run c (tagged (fun _ => some s)) (occurrenceClock c s j q)
        (occurrenceLane s j) = some (q, j.val) := by
  constructor
  · unfold occurrenceClock
    split <;> omega
  · exact fixed_tag_delivery c s j q

theorem tagged_present (selectors : Nat → Option (Fin n))
    (hs : ∀ t, ∃ s, selectors t = some s) : PresentHistory (tagged selectors) := by
  exact ⟨hs, fun t i => ⟨(t, i.val), rfl⟩⟩

/-- Useful operation is satisfiable for every supported size and every latency. -/
theorem productive_witness (c : Config) (hc : Supported c) :
    ∃ xs : Nat → Input Event c.lanes,
      PresentHistory xs ∧ ∀ t i, c.latency + 1 ≤ t → ∃ a, run c xs t i = some a := by
  let s : Fin c.lanes := ⟨0, by unfold Supported at hc; omega⟩
  let xs := tagged (fun _ => some s)
  have hp : PresentHistory xs := tagged_present _ (fun _ => ⟨s, rfl⟩)
  exact ⟨xs, hp, fun t i ht => productive c xs hp t i ht⟩

theorem selector_zero_previous (c : Config) (hn : 0 < c.lanes)
    (payload : Nat → Frame α c.lanes) (q : Nat) (i : Fin c.lanes) :
    run c (fixedInputs ⟨0, hn⟩ payload) (q + 1 + c.latency) i = payload q i := by
  have h := previous_delivery c (fixedInputs ⟨0, hn⟩ payload) q i ⟨0, hn⟩ rfl
    (by simp)
  simpa [fixedInputs] using h

theorem maximum_selector_first_lane (c : Config) (hn : 0 < c.lanes)
    (payload : Nat → Frame α c.lanes) (q : Nat) :
    run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) (q + 1 + c.latency)
      ⟨0, hn⟩ = payload q ⟨c.lanes - 1, by omega⟩ := by
  have h := previous_delivery c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload)
    q ⟨0, hn⟩ ⟨c.lanes - 1, by omega⟩ rfl (by dsimp; omega)
  simpa [fixedInputs] using h

theorem maximum_selector_later_lane (c : Config) (hn : 0 < c.lanes)
    (payload : Nat → Frame α c.lanes) (q : Nat) (i : Fin c.lanes) (hi : 0 < i.val) :
    run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) (q + c.latency) i =
      payload q ⟨i.val - 1, by omega⟩ := by
  rw [current_delivery c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload)
    q i ⟨c.lanes - 1, by omega⟩ rfl (by dsimp; omega)]
  change payload q ⟨i.val + (c.lanes - 1) - c.lanes, _⟩ = _
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Startup is lane-dependent: maximum select already forwards the current
    frame in lane 1, while lane 0 still waits for the previous-frame register. -/
theorem maximum_selector_partial_startup (c : Config) (hn : 2 ≤ c.lanes)
    (payload : Nat → Frame α c.lanes) :
    run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) c.latency
        ⟨0, by omega⟩ = none ∧
    run c (fixedInputs ⟨c.lanes - 1, by omega⟩ payload) c.latency
        ⟨1, by omega⟩ = payload 0 ⟨0, by omega⟩ := by
  constructor
  · exact initial_previous_absent c _ ⟨0, by omega⟩ ⟨c.lanes - 1, by omega⟩
      rfl (by dsimp; omega)
  · simpa using maximum_selector_later_lane c (by omega) payload 0
      ⟨1, by omega⟩ (by dsimp; omega)

def duplicateSelectors (t : Nat) : Option (Fin 2) :=
  some (if t = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)

def reorderSelectors (t : Nat) : Option (Fin 3) :=
  some (if t = 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩)

def skipSelectors (t : Nat) : Option (Fin 2) :=
  some (if t < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩)

theorem changing_selector_duplicates :
    run ⟨2, 0⟩ (tagged duplicateSelectors) 1 ⟨1, by decide⟩ = some (1, 0) ∧
    run ⟨2, 0⟩ (tagged duplicateSelectors) 2 ⟨0, by decide⟩ = some (1, 0) := by
  decide

theorem changing_selector_reorders :
    run ⟨3, 0⟩ (tagged reorderSelectors) 1 ⟨2, by decide⟩ = some (1, 1) ∧
    run ⟨3, 0⟩ (tagged reorderSelectors) 2 ⟨0, by decide⟩ = some (1, 0) := by
  decide

theorem changing_selector_skips_boundary :
    run ⟨2, 0⟩ (tagged skipSelectors) 1 ⟨1, by decide⟩ = some (0, 1) ∧
    run ⟨2, 0⟩ (tagged skipSelectors) 2 ⟨0, by decide⟩ = some (1, 1) := by
  decide

/-- A legal, permanently increased selector omits input event (1,0) for all
    clocks and both lanes; the adjacent-output gap is actual global loss. -/
theorem changing_selector_loses_event (t : Nat) (i : Fin 2) :
    run ⟨2, 0⟩ (tagged skipSelectors) t i ≠ some (1, 0) := by
  intro h
  rw [tagged_identity] at h
  simp only [Nat.zero_le, Nat.sub_zero, ite_true, skipSelectors] at h
  by_cases ht : t < 2
  · simp only [ht, ite_true, Fin.val_mk, Nat.add_zero, i.isLt] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
  · simp only [ht, ite_false, Fin.val_mk] at h
    split at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

/-- Selector, selected value and identity pass through the same mux latency. -/
theorem selector_pipeline_alignment :
    run ⟨2, 1⟩ (tagged duplicateSelectors) 2 ⟨1, by decide⟩ = some (1, 0) ∧
    routedHistory (tagged duplicateSelectors) 2 ⟨1, by decide⟩ = some (1, 1) := by
  decide

theorem minimum_configuration_productive :
    run ⟨2, 0⟩ (tagged (fun _ => some ⟨0, by decide⟩)) 1 ⟨0, by decide⟩ = some (0, 0) ∧
    run ⟨2, 0⟩ (tagged (fun _ => some ⟨0, by decide⟩)) 1 ⟨1, by decide⟩ = some (0, 1) := by
  decide

theorem observed_delay (c : Config) (s j i : Fin c.lanes) (q t : Nat)
    (h : run c (tagged (fun _ => some s)) t i = some (q, j.val)) :
    t * c.lanes + i.val = q * c.lanes + j.val + displacement c s ∧
    displacement c s = c.lanes * (c.latency + 1) - s.val := by
  obtain ⟨rfl, rfl⟩ := (fixed_occurrence_iff c s j i q t).mp h
  simp only [displacement, Nat.mul_comm (c.latency + 1)]
  exact ⟨(documented_delivery c s j q).2, True.intro⟩

/-- Every integer in the advertised closed interval is attained. -/
theorem documented_range (c : Config) (d : Nat) :
    (∃ s : Fin c.lanes, displacement c s = d) ↔
      c.lanes * c.latency + 1 ≤ d ∧ d ≤ c.lanes * (c.latency + 1) := by
  simp only [displacement, Nat.mul_comm (c.latency + 1), Nat.mul_add, Nat.mul_one]
  constructor
  · rintro ⟨s, rfl⟩
    omega
  · intro h
    exact ⟨⟨c.lanes * c.latency + c.lanes - d, by omega⟩, by dsimp; omega⟩

theorem selector_advance (c : Config) (s next : Fin c.lanes)
    (h : next.val = s.val + 1) :
    displacement c next + 1 = displacement c s := by
  simp only [displacement, Nat.add_mul, Nat.one_mul]
  omega

theorem delay_endpoints (c : Config) (hn : 2 ≤ c.lanes) :
    displacement c ⟨0, by omega⟩ = c.lanes * (c.latency + 1) ∧
    displacement c ⟨c.lanes - 1, by omega⟩ = c.lanes * c.latency + 1 := by
  simp only [displacement, Nat.mul_comm (c.latency + 1), Nat.mul_add, Nat.mul_one]
  omega

theorem four_lane_example :
    (List.finRange 4).map (displacement ⟨4, 0⟩) = [4, 3, 2, 1] ∧
    (List.finRange 4).map (displacement ⟨4, 2⟩) = [12, 11, 10, 9] := by decide

end CasperLean.PartialDelayProg
