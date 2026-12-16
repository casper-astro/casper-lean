import CasperLean.Blocks.FreezeCounter

namespace Casper.Blocks.FreezeCounter
open Casper.HW

theorem capacity_positive (w : Nat) : 0 < capacity w := by
  exact Nat.pow_pos (by decide)

theorem history_low_bit (b : Bool) : low (bit b) = b := by
  cases b <;> decide

/-- Exact clock identities requested since the most recent reset, before t.
The list is not capped and is independent of counter state and output values. -/
theorem requests_membership (en rst : Nat → Bool) (t k : Nat) :
    k ∈ requests en rst t ↔
      k < t ∧ en k = true ∧ ∀ j, k ≤ j → j < t → rst j = false := by
  induction t with
  | zero => simp [requests]
  | succ t ih =>
    by_cases hr : rst t = true
    · simp only [requests, hr, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨hk, he, hn⟩
      have h := hn t (by omega) (by omega)
      simp [hr] at h
    · have hr' : rst t = false := by cases h : rst t <;> simp_all
      by_cases he : en t = true
      · simp only [requests, hr', Bool.false_eq_true, ↓reduceIte, he,
          List.mem_append, List.mem_singleton, ih]
        constructor
        · rintro (⟨hk, hek, hn⟩ | hkEq)
          · refine ⟨by omega, hek, ?_⟩
            intro j hj hjt
            by_cases h : j = t
            · simpa [h] using hr'
            · exact hn j hj (by omega)
          · subst k
            exact ⟨by omega, he, fun j hj hjt => by
              have : j = t := by omega
              simpa [this] using hr'⟩
        · rintro ⟨hk, hek, hn⟩
          by_cases h : k = t
          · exact Or.inr h
          · exact Or.inl ⟨by omega, hek, fun j hj hjt => hn j hj (by omega)⟩
      · have he' : en t = false := by cases h : en t <;> simp_all
        simp only [requests, hr', he', Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨hk, hek, hn⟩
          refine ⟨by omega, hek, ?_⟩
          intro j hj hjt
          by_cases h : j = t
          · simpa [h] using hr'
          · exact hn j hj (by omega)
        · rintro ⟨hk, hek, hn⟩
          have hne : k ≠ t := by intro h; subst k; simp [he'] at hek
          exact ⟨by omega, hek, fun j hj hjt => hn j hj (by omega)⟩

theorem requests_before (en rst : Nat → Bool) (t k : Nat)
    (h : k ∈ requests en rst t) : k < t :=
  ((requests_membership en rst t k).mp h).1

theorem requests_ordered (en rst : Nat → Bool) (t : Nat) :
    (requests en rst t).Pairwise (fun a b => a < b) := by
  induction t with
  | zero => simp [requests]
  | succ t ih =>
    cases hr : rst t <;> cases he : en t <;>
      simp only [requests, hr, he, Bool.false_eq_true, ↓reduceIte]
    · exact ih
    · simpa only [List.pairwise_append, List.pairwise_singleton, true_and, and_true,
        List.mem_singleton, forall_eq] using
        And.intro ih (fun a ha => requests_before en rst t a ha)
    · exact List.Pairwise.nil
    · exact List.Pairwise.nil

theorem requests_nodup (en rst : Nat → Bool) (t : Nat) :
    (requests en rst t).Nodup :=
  (requests_ordered en rst t).imp (fun h => Nat.ne_of_lt h)

/-- Select from the full clock range, without a recurrence, capacity or
output test. An enable is discarded if reset occurs then or later before t. -/
def epochClocks (en rst : Nat → Bool) (t : Nat) : List Nat :=
  (List.range t).filter fun k =>
    en k && (List.range t).all fun j => decide (j < k) || !rst j

theorem requests_eq_epochClocks (en rst : Nat → Bool) (t : Nat) :
    requests en rst t = epochClocks en rst t := by
  apply (requests_ordered en rst t).eq_of_mem_iff
    (List.Pairwise.filter _ List.pairwise_lt_range)
  intro k
  simp only [requests_membership, List.mem_filter, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hk, he, hr⟩
    refine ⟨hk, he, fun j hj => ?_⟩
    exact or_iff_not_imp_left.mpr fun h => hr j (by omega) hj
  · rintro ⟨hk, he, hr⟩
    exact ⟨hk, he, fun j hkj hj => (hr j hj).resolve_left (by omega)⟩

/-- A requested clock's rank is the number of earlier requests in its epoch. -/
theorem requests_index (en rst : Nat → Bool) (t k : Nat)
    (hk : k ∈ requests en rst t) :
    (requests en rst t).idxOf k = (requests en rst k).length := by
  induction t with
  | zero => simp [requests] at hk
  | succ t ih =>
    cases hr : rst t <;> cases he : en t
    · simp only [requests, hr, he, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact ih hk
    · simp only [requests, hr, he, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rcases List.mem_append.mp hk with hold | hnew
      · rw [List.idxOf_append_of_mem hold]
        exact ih hold
      · have : k = t := by simpa using hnew
        subst k
        have hn : t ∉ requests en rst t := by
          intro h
          exact (Nat.lt_irrefl t) (requests_before en rst t t h)
        simp [List.idxOf_append_of_notMem hn]
    · simp [requests, hr] at hk
    · simp [requests, hr] at hk

theorem count_le_capacity (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    count w en rst t ≤ capacity w := Nat.min_le_right _ _

theorem count_lt_capacity (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    count w en rst t < capacity w ↔ (requests en rst t).length < capacity w := by
  unfold count
  omega

theorem count_done (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    capacity w ≤ count w en rst t ↔ capacity w ≤ (requests en rst t).length := by
  unfold count
  omega

theorem count_step (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    count w en rst (t + 1) =
      if rst t then 0 else if en t && decide (count w en rst t < capacity w)
      then count w en rst t + 1 else count w en rst t := by
  cases hr : rst t with
  | true => simp [count, requests, hr]
  | false =>
    cases he : en t with
    | false => simp [count, requests, hr, he]
    | true =>
      by_cases hn : (requests en rst t).length < capacity w
      · have hm := Nat.min_eq_left (Nat.le_of_lt hn)
        simp [count, requests, hr, he, hm, hn]
      · have hm := Nat.min_eq_right (Nat.le_of_not_gt hn)
        have hm' := Nat.min_eq_right
          (show capacity w ≤ (requests en rst t).length + 1 by omega)
        simp [count, requests, hr, he, hm, hm']

/-- The optional word recurrence specializes to the independent event history
on every Boolean input history, without a reset/enable/fairness assumption. -/
theorem state_boolean (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    state w (fun k => some (bit (en k))) (fun k => some (bit (rst k))) t =
      some (count w en rst t) := by
  induction t with
  | zero => simp [state, count, requests]
  | succ t ih =>
    rw [state, ih, count_step]
    cases he : en t <;> cases hr : rst t <;> simp_all [next, bit, low]

theorem writes_iff (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    writes w en rst t = true ↔
      rst t = false ∧ en t = true ∧ (requests en rst t).length < capacity w := by
  simp [writes, and_assoc]

/-- Every public port, including port numbers outside the three-port interface. -/
theorem contract_boolean (w : Nat) (en rst : Nat → Bool) (port t : Nat) :
    Contract w (fun k => some (bit (en k))) (fun k => some (bit (rst k))) port t =
      BooleanContract w en rst port t := by
  cases port with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => simp [Contract, BooleanContract, state_boolean, address]
    | succ p =>
      cases p with
      | zero =>
        simp only [Contract, BooleanContract, state_boolean, write,
          Option.bind_eq_bind, Option.bind_some, history_low_bit,
          show (bit (en t)).ty = boolTy by rfl,
          show (bit (rst t)).ty = boolTy by rfl,
          and_self, ↓reduceIte, count_lt_capacity]
        cases he : en t <;> cases hr : rst t <;> simp [writes, bit, he, hr]
      | succ p =>
        cases p with
        | zero => simp [Contract, BooleanContract, state_boolean, finished, count_done]
        | succ p => rfl

/-- Independently selected accepted input identities: the first capacity many
requests in the current reset epoch. This does not observe an output. -/
def acceptedRequests (w : Nat) (en rst : Nat → Bool) (t : Nat) : List Nat :=
  (requests en rst t).take (capacity w)

theorem accepted_length (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    (acceptedRequests w en rst t).length = count w en rst t := by
  simp [acceptedRequests, count, Nat.min_comm]

theorem accepted_ordered (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    (acceptedRequests w en rst t).Pairwise (fun a b => a < b) :=
  (requests_ordered en rst t).sublist (List.take_sublist _ _)

theorem accepted_nodup (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    (acceptedRequests w en rst t).Nodup :=
  (accepted_ordered w en rst t).imp (fun h => Nat.ne_of_lt h)

/-- Exact event membership: no loss, no invented event, and no dependence on
payload equality. A later reset starts a new epoch. -/
theorem accepted_membership (w : Nat) (en rst : Nat → Bool) (t k : Nat) :
    k ∈ acceptedRequests w en rst t ↔
      k < t ∧ writes w en rst k = true ∧
        ∀ j, k < j → j < t → rst j = false := by
  constructor
  · intro h
    have hm := List.mem_of_mem_take h
    obtain ⟨hkt, he, hr⟩ := (requests_membership en rst t k).mp hm
    have hi := (List.mem_take_iff_idxOf_lt hm).mp h
    rw [requests_index en rst t k hm] at hi
    exact ⟨hkt, (writes_iff w en rst k).mpr
      ⟨hr k (by omega) hkt, he, hi⟩, fun j hj hjt => hr j (by omega) hjt⟩
  · rintro ⟨hkt, hw, hr⟩
    obtain ⟨hrk, he, hlen⟩ := (writes_iff w en rst k).mp hw
    have hm : k ∈ requests en rst t := (requests_membership en rst t k).mpr
      ⟨hkt, he, fun j hj hjt => by
        by_cases h : k = j
        · simpa [← h] using hrk
        · exact hr j (by omega) hjt⟩
    apply (List.mem_take_iff_idxOf_lt hm).mpr
    rwa [requests_index en rst t k hm]

theorem writes_current_event (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    writes w en rst t = true ↔ t ∈ acceptedRequests w en rst (t+1) := by
  rw [accepted_membership]
  constructor
  · intro hw
    exact ⟨by omega, hw, fun j hj hjt => by omega⟩
  · exact fun h => h.2.1

/-- Each accepted event's public address is its unique zero-based event rank. -/
theorem accepted_address_rank (w : Nat) (en rst : Nat → Bool) (t k : Nat)
    (hk : k ∈ acceptedRequests w en rst t) :
    count w en rst k % capacity w = (acceptedRequests w en rst t).idxOf k := by
  have hm := List.mem_of_mem_take hk
  have hi := (List.mem_take_iff_idxOf_lt hm).mp hk
  rw [requests_index en rst t k hm] at hi
  have hprefix := (List.take_prefix (capacity w) (requests en rst t)).idxOf_eq_of_mem hk
  rw [requests_index en rst t k hm] at hprefix
  unfold acceptedRequests
  rw [hprefix]
  simp [count, Nat.min_eq_left (Nat.le_of_lt hi), Nat.mod_eq_of_lt hi]

theorem accepted_address_injective (w : Nat) (en rst : Nat → Bool) (t u v : Nat)
    (hu : u ∈ acceptedRequests w en rst t) (hv : v ∈ acceptedRequests w en rst t)
    (heq : count w en rst u % capacity w = count w en rst v % capacity w) : u = v := by
  rw [accepted_address_rank w en rst t u hu, accepted_address_rank w en rst t v hv] at heq
  exact (List.idxOf_inj hu).mp heq

theorem accepted_addresses (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    (acceptedRequests w en rst t).map (fun k => count w en rst k % capacity w) =
      List.range (count w en rst t) := by
  apply List.ext_getElem
  · simp [accepted_length]
  · intro i hi hj
    simp only [List.length_map] at hi
    rw [List.getElem_map, List.getElem_range hj]
    rw [accepted_address_rank w en rst t _ (List.getElem_mem hi)]
    exact (accepted_nodup w en rst t).idxOf_getElem i hi

theorem reset_count (w : Nat) (en rst : Nat → Bool) (t : Nat) (hr : rst t = true) :
    count w en rst (t + 1) = 0 := by simp [count, requests, hr]

theorem reset_masks_write (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = true) : writes w en rst t = false := by simp [writes, hr]

theorem reset_controls (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = true) :
    BooleanContract w en rst 2 t = some (bit false) ∧
    BooleanContract w en rst 1 (t + 1) = some (word w 0) ∧
    BooleanContract w en rst 3 (t + 1) = some (bit false) := by
  have hc := capacity_positive w
  simp [BooleanContract, reset_masks_write w en rst t hr, count, requests, hr,
    Nat.not_le_of_gt hc]

theorem reset_rearms (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = true) (hrn : rst (t+1) = false) (hen : en (t+1) = true) :
    BooleanContract w en rst 1 (t+1) = some (word w 0) ∧
    BooleanContract w en rst 2 (t+1) = some (bit true) := by
  have hc := capacity_positive w
  simp [BooleanContract, count, requests, hr, writes, hrn, hen, hc]

theorem stall_count (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = false) (he : en t = false) :
    count w en rst (t + 1) = count w en rst t ∧ writes w en rst t = false := by
  simp [count, requests, writes, hr, he]

theorem done_blocks_writes (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hd : capacity w ≤ (requests en rst t).length) :
    writes w en rst t = false := by
  simp [writes, Nat.not_lt_of_ge hd]

theorem frozen_step (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = false) (hd : count w en rst t = capacity w) :
    count w en rst (t + 1) = capacity w := by simp [count_step, hr, hd]

theorem write_advances (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hw : writes w en rst t = true) :
    count w en rst (t+1) = count w en rst t + 1 := by
  obtain ⟨hr, he, hn⟩ := (writes_iff w en rst t).mp hw
  have hc := (count_lt_capacity w en rst t).mpr hn
  simp [count_step, hr, he, hc]

/-- Completion persists across any finite reset-free suffix, independently of enables. -/
theorem frozen_suffix (w : Nat) (en rst : Nat → Bool) (t n : Nat)
    (hd : count w en rst t = capacity w)
    (nr : ∀ k, t ≤ k → k < t + n → rst k = false) :
    count w en rst (t + n) = capacity w := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    have hprev := ih (fun k hk hkn => nr k hk (by omega))
    exact frozen_step w en rst (t + n) (nr (t+n) (by omega) (by omega)) hprev

/-- The last write precedes the lower slice wrapping to zero and done rising. -/
theorem last_address_wrap (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (last : count w en rst t = capacity w - 1)
    (hw : writes w en rst t = true) :
    BooleanContract w en rst 1 t = some (word w (capacity w - 1)) ∧
    BooleanContract w en rst 2 t = some (bit true) ∧
    BooleanContract w en rst 1 (t + 1) = some (word w 0) ∧
    BooleanContract w en rst 3 (t + 1) = some (bit true) := by
  have hc := capacity_positive w
  have hn : count w en rst (t+1) = capacity w := by
    have hs := write_advances w en rst t hw
    omega
  have hnd : capacity w ≤ (requests en rst (t+1)).length :=
    (count_done w en rst (t+1)).mp (by omega)
  have hlmod : (capacity w - 1) % capacity w = capacity w - 1 :=
    Nat.mod_eq_of_lt (by omega)
  simp [BooleanContract, last, hw, hn, hnd, hlmod]

theorem requests_always (t : Nat) :
    requests (fun _ => true) (fun _ => false) t = List.range t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [requests, ih, List.range_succ]

theorem continuous_count (w t : Nat) :
    count w (fun _ => true) (fun _ => false) t = min t (capacity w) := by
  simp [count, requests_always]

/-- Useful operation for every width and every one of its addresses. -/
theorem productive_witness (w k : Nat) (hk : k < capacity w) :
    BooleanContract w (fun _ => true) (fun _ => false) 1 k = some (word w k) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 2 k = some (bit true) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 3 k = some (bit false) := by
  simp [BooleanContract, continuous_count, requests_always, writes,
    Nat.min_eq_left (Nat.le_of_lt hk), Nat.mod_eq_of_lt hk, hk, Nat.not_le_of_gt hk]

theorem initial_write_witness (w : Nat) :
    BooleanContract w (fun _ => true) (fun _ => false) 1 0 = some (word w 0) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 2 0 = some (bit true) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 3 0 = some (bit false) :=
  productive_witness w 0 (capacity_positive w)

theorem completion_witness (w : Nat) :
    BooleanContract w (fun _ => true) (fun _ => false) 1 (capacity w) = some (word w 0) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 2 (capacity w) = some (bit false) ∧
    BooleanContract w (fun _ => true) (fun _ => false) 3 (capacity w) = some (bit true) := by
  simp [BooleanContract, continuous_count, requests_always, writes]

theorem zero_width_witness :
    BooleanContract 0 (fun _ => true) (fun _ => false) 2 0 = some (bit true) ∧
    BooleanContract 0 (fun _ => true) (fun _ => false) 1 1 = some (word 0 0) ∧
    BooleanContract 0 (fun _ => true) (fun _ => false) 2 1 = some (bit false) ∧
    BooleanContract 0 (fun _ => true) (fun _ => false) 3 1 = some (bit true) := by
  simp [BooleanContract, count, capacity, requests, writes]

/-- During an epoch the number of requests cannot decrease. -/
theorem requests_length_mono (en rst : Nat → Bool) (s t : Nat) (hst : s ≤ t)
    (nr : ∀ k, s ≤ k → k < t → rst k = false) :
    (requests en rst s).length ≤ (requests en rst t).length := by
  induction t generalizing s with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    by_cases h : s = t+1
    · subst s; exact Nat.le_refl _
    · have hst' : s ≤ t := by omega
      have hp := ih s hst' (fun k hk hkt => nr k hk (by omega))
      have hr := nr t hst' (by omega)
      cases he : en t <;> simp [requests, hr, he] <;> omega

/-- Input-side fairness produces arbitrarily many epoch requests, even with
arbitrary stalls and arbitrary earlier reset history. -/
theorem fair_requests (en rst : Nat → Bool) (start n : Nat)
    (noReset : ∀ k, start ≤ k → rst k = false)
    (service : ∀ bound, ∃ k, bound ≤ k ∧ en k = true) :
    ∃ t, start ≤ t ∧ n ≤ (requests en rst t).length := by
  induction n with
  | zero => exact ⟨start, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨t, hst, hn⟩ := ih
    obtain ⟨k, htk, hek⟩ := service t
    have hsk : start ≤ k := by omega
    have hm := requests_length_mono en rst t k htk
      (fun j htj _ => noReset j (by omega))
    refine ⟨k+1, by omega, ?_⟩
    simp [requests, noReset k hsk, hek]
    omega

/-- Progress is unconditional once enough input events have been serviced.
The premise concerns only the independent input-history list. -/
theorem completion_by_requests (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (service : capacity w ≤ (requests en rst t).length) :
    BooleanContract w en rst 1 t = some (word w 0) ∧
    BooleanContract w en rst 2 t = some (bit false) ∧
    BooleanContract w en rst 3 t = some (bit true) := by
  simp [BooleanContract, count, done_blocks_writes w en rst t service,
    service]

theorem fair_completion (w : Nat) (en rst : Nat → Bool) (start : Nat)
    (noReset : ∀ k, start ≤ k → rst k = false)
    (service : ∀ bound, ∃ k, bound ≤ k ∧ en k = true) :
    ∃ t, start ≤ t ∧ BooleanContract w en rst 3 t = some (bit true) := by
  obtain ⟨t, hst, hn⟩ := fair_requests en rst start (capacity w) noReset service
  exact ⟨t, hst, (completion_by_requests w en rst t hn).2.2⟩

theorem fairness_witness :
    (∀ k : Nat, (fun _ : Nat => false) k = false) ∧
    (∀ bound : Nat, ∃ k, bound ≤ k ∧ (fun _ : Nat => true) k = true) := by
  exact ⟨fun _ => rfl, fun bound => ⟨bound, by omega, rfl⟩⟩

end Casper.Blocks.FreezeCounter
