/-
  Independent history, control, interval, wrap-around, and event-identity proofs
  for `casper_library_misc/stopwatch`. These proofs use only the independent
  Boolean specification and never call the netlist or its primitives.
-/
import CasperLean.Blocks.Stopwatch

namespace Casper.Blocks.Stopwatch

theorem active_succ (start stop reset : ℕ → Bool) (t : ℕ) :
    Active start stop reset (t + 1) ↔
      (reset t = false ∧ stop t = false ∧ (start t = true ∨ Active start stop reset t)) := by
  constructor
  · rintro ⟨s, hs, hst, hsp, hrs, hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · obtain ⟨h1, h2⟩ := hk t hlt (Nat.lt_succ_self t)
      refine ⟨h2, h1, Or.inr ⟨s, hlt, hst, hsp, hrs, fun k hsk hkt => hk k hsk (by omega)⟩⟩
    · subst heq
      exact ⟨hrs, hsp, Or.inl hst⟩
  · rintro ⟨hr, hsp, hst | ⟨s, hs, hst, hsp', hrs, hk⟩⟩
    · exact ⟨t, Nat.lt_succ_self t, hst, hsp, hr, fun k h1 h2 => by omega⟩
    · refine ⟨s, by omega, hst, hsp', hrs, fun k hsk hkt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkt with hlt | heq
      · exact hk k hsk hlt
      · subst heq
        exact ⟨hsp, hr⟩

theorem running_iff_active (start stop reset : ℕ → Bool) (t : ℕ) :
    running start stop reset t = true ↔ Active start stop reset t := by
  induction t with
  | zero =>
    simp only [running, Bool.false_eq_true, false_iff]
    rintro ⟨s, hs, -⟩
    omega
  | succ t ih =>
    rw [active_succ, ← ih]
    simp only [running]
    cases reset t <;> cases stop t <;> cases start t <;> simp

theorem boolean_reg_bisim (start stop reset : ℕ → Bool) (t : ℕ) :
    (reg3Bool start stop reset t && reg1Bool start reset t) = running start stop reset t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [reg3Bool, reg1Bool, running]
    cases reset t <;> cases stop t <;> cases start t <;> simp [ih]

theorem sinceResetClocks_lt (start stop reset : ℕ → Bool) (t k : ℕ)
    (hk : k ∈ sinceResetClocks start stop reset t) : k < t := by
  induction t with
  | zero => simp [sinceResetClocks] at hk
  | succ t ih =>
    simp only [sinceResetClocks] at hk
    split at hk
    · simp at hk
    · split at hk
      · rcases List.mem_append.mp hk with h | h
        · exact Nat.lt_succ_of_lt (ih h)
        · simp at h; omega
      · exact Nat.lt_succ_of_lt (ih hk)

theorem sinceResetClocks_spec (start stop reset : ℕ → Bool) (t k : ℕ) :
    k ∈ sinceResetClocks start stop reset t ↔
      k < t ∧ Active start stop reset k ∧ ∀ r, k ≤ r → r < t → reset r = false := by
  induction t with
  | zero => simp [sinceResetClocks]
  | succ t ih =>
    simp only [sinceResetClocks]
    by_cases hr : reset t = true
    · simp only [hr, ite_true, List.not_mem_nil, false_iff]
      rintro ⟨hk, -, hall⟩
      have := hall t (by omega) (Nat.lt_succ_self t)
      rw [hr] at this
      exact Bool.noConfusion this
    · have hr' : reset t = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ite_false]
      have key : (k < t + 1 ∧ Active start stop reset k ∧
          ∀ r, k ≤ r → r < t + 1 → reset r = false) ↔
          ((k < t ∧ Active start stop reset k ∧ ∀ r, k ≤ r → r < t → reset r = false) ∨
            (k = t ∧ Active start stop reset t)) := by
        constructor
        · rintro ⟨hk, hact, hall⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inl ⟨hlt, hact, fun r h1 h2 => hall r h1 (by omega)⟩
          · subst heq
            exact Or.inr ⟨rfl, hact⟩
        · rintro (⟨hk, hact, hall⟩ | ⟨heq, hact⟩)
          · refine ⟨by omega, hact, fun r h1 h2 => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
            · exact hall r h1 hlt
            · subst heq; exact hr'
          · subst heq
            refine ⟨Nat.lt_succ_self _, hact, fun r h1 h2 => ?_⟩
            have : r = k := by omega
            subst this; exact hr'
      rw [key, ← ih, ← running_iff_active]
      by_cases hrun : running start stop reset t = true
      · simp only [hrun, ite_true, List.mem_append, List.mem_singleton, and_true]
      · have hrun' : running start stop reset t = false := by simpa using hrun
        simp only [hrun', Bool.false_eq_true, ite_false, and_false, or_false]

theorem sinceResetClocks_ordered (start stop reset : ℕ → Bool) (t : ℕ) :
    (sinceResetClocks start stop reset t).Pairwise (fun u v => u < v) := by
  induction t with
  | zero => simp [sinceResetClocks]
  | succ t ih =>
    simp only [sinceResetClocks]
    split
    · exact List.Pairwise.nil
    · split
      · rw [List.pairwise_append]
        refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        rw [hb]
        exact sinceResetClocks_lt start stop reset t a ha
      · exact ih

theorem sinceResetClocks_nodup (start stop reset : ℕ → Bool) (t : ℕ) :
    (sinceResetClocks start stop reset t).Nodup :=
  (sinceResetClocks_ordered start stop reset t).imp (fun h => Nat.ne_of_lt h)

theorem count_lt_modulus (start stop reset : ℕ → Bool) (t : ℕ) :
    count start stop reset t < 2 ^ 32 := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    simp only [count]
    split
    · exact Nat.two_pow_pos 32
    · split
      · exact Nat.mod_lt _ (Nat.two_pow_pos 32)
      · exact ih

theorem count_eq_sinceResetClocks_mod (start stop reset : ℕ → Bool) (t : ℕ) :
    count start stop reset t = (sinceResetClocks start stop reset t).length % 2 ^ 32 := by
  induction t with
  | zero => simp [count, sinceResetClocks]
  | succ t ih =>
    simp only [count, sinceResetClocks]
    split
    · simp
    · split
      · rw [List.length_append, List.length_singleton, ih, Nat.mod_add_mod]
      · exact ih

theorem count_eq_sinceResetClocks_exact (start stop reset : ℕ → Bool) (t : ℕ)
    (h : (sinceResetClocks start stop reset t).length < 2 ^ 32) :
    count start stop reset t = (sinceResetClocks start stop reset t).length := by
  rw [count_eq_sinceResetClocks_mod, Nat.mod_eq_of_lt h]

theorem reset_priority (start stop reset : ℕ → Bool) (t : ℕ) (hr : reset t = true) :
    running start stop reset (t + 1) = false ∧ count start stop reset (t + 1) = 0 ∧
      count start stop reset (t + 2) = 0 := by
  have h1 : running start stop reset (t + 1) = false := by simp [running, hr]
  have h2 : count start stop reset (t + 1) = 0 := by simp [count, hr]
  refine ⟨h1, h2, ?_⟩
  show count start stop reset (t + 1 + 1) = 0
  rw [count]
  split
  · rfl
  · rw [h1, h2]; simp

theorem stop_priority (start stop reset : ℕ → Bool) (t : ℕ) (hsp : stop t = true) :
    running start stop reset (t + 1) = false := by
  simp [running, hsp]

theorem start_enables (start stop reset : ℕ → Bool) (t : ℕ) (hst : start t = true)
    (hsp : stop t = false) (hr : reset t = false) :
    running start stop reset (t + 1) = true := by
  simp [running, hst, hsp, hr]

theorem idle_holds_running (start stop reset : ℕ → Bool) (t : ℕ) (hst : start t = false)
    (hsp : stop t = false) (hr : reset t = false) :
    running start stop reset (t + 1) = running start stop reset t := by
  simp [running, hst, hsp, hr]

theorem stopped_holds_count (start stop reset : ℕ → Bool) (t : ℕ)
    (hrun : running start stop reset t = false) (hr : reset t = false) :
    count start stop reset (t + 1) = count start stop reset t := by
  simp [count, hrun, hr]

theorem running_increments_count (start stop reset : ℕ → Bool) (t : ℕ)
    (hrun : running start stop reset t = true) (hr : reset t = false) :
    count start stop reset (t + 1) = (count start stop reset t + 1) % 2 ^ 32 := by
  simp [count, hrun, hr]

private theorem running_succ_true (start stop reset : ℕ → Bool) (t : ℕ)
    (hr : reset t = false) (hsp : stop t = false)
    (h : start t = true ∨ running start stop reset t = true) :
    running start stop reset (t + 1) = true := by
  rcases h with h | h <;> simp [running, hr, hsp, h]

theorem running_interval (start stop reset : ℕ → Bool) (t_start t_stop : ℕ)
    (hord : t_start < t_stop) (hst : start t_start = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_stop → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_stop → reset k = false) :
    ∀ d, d ≤ t_stop - t_start →
      (0 < d → running start stop reset (t_start + d) = true) ∧
        count start stop reset (t_start + 1 + d) =
          (count start stop reset (t_start + 1) + d) % 2 ^ 32 := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    simp only [Nat.add_zero]
    exact (Nat.mod_eq_of_lt (count_lt_modulus _ _ _ _)).symm
  | succ d ih =>
    intro hd
    obtain ⟨ihr, ihc⟩ := ih (by omega)
    have hrun : running start stop reset (t_start + (d + 1)) = true := by
      rw [← Nat.add_assoc]
      apply running_succ_true
      · exact hnor _ (by omega) (by omega)
      · exact hnosp _ (by omega) (by omega)
      · rcases Nat.eq_zero_or_pos d with h0 | hpos
        · subst h0; exact Or.inl hst
        · exact Or.inr (ihr hpos)
    refine ⟨fun _ => hrun, ?_⟩
    have e : t_start + 1 + (d + 1) = (t_start + 1 + d) + 1 := by omega
    have e2 : t_start + 1 + d = t_start + (d + 1) := by omega
    rw [e, running_increments_count _ _ _ _ (by rw [e2]; exact hrun)
      (hnor _ (by omega) (by omega)), ihc, Nat.mod_add_mod, Nat.add_assoc]

theorem elapsed_interval (start stop reset : ℕ → Bool) (t_start t_stop : ℕ)
    (hord : t_start < t_stop) (hst : start t_start = true) (hsp : stop t_stop = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_stop → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_stop → reset k = false) :
    running start stop reset (t_stop + 1) = false ∧
      count start stop reset (t_stop + 1) =
        (count start stop reset (t_start + 1) + (t_stop - t_start)) % 2 ^ 32 := by
  refine ⟨stop_priority _ _ _ _ hsp, ?_⟩
  have h := (running_interval start stop reset t_start t_stop hord hst hnosp hnor
    (t_stop - t_start) (Nat.le_refl _)).2
  have e : t_start + 1 + (t_stop - t_start) = t_stop + 1 := by omega
  rw [e] at h
  exact h

theorem elapsed_interval_exact (start stop reset : ℕ → Bool) (t_start t_stop : ℕ)
    (hord : t_start < t_stop) (hst : start t_start = true) (hsp : stop t_stop = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_stop → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_stop → reset k = false)
    (hzero : count start stop reset (t_start + 1) = 0)
    (hsmall : t_stop - t_start < 2 ^ 32) :
    running start stop reset (t_stop + 1) = false ∧
      count start stop reset (t_stop + 1) = t_stop - t_start := by
  obtain ⟨h1, h2⟩ := elapsed_interval start stop reset t_start t_stop hord hst hsp hnosp hnor
  refine ⟨h1, ?_⟩
  rw [h2, hzero, Nat.zero_add, Nat.mod_eq_of_lt hsmall]

theorem hold_while_stopped (start stop reset : ℕ → Bool) (t0 k : ℕ)
    (hrun : running start stop reset t0 = false)
    (hnost : ∀ u, t0 ≤ u → u < t0 + k → start u = false)
    (hnor : ∀ u, t0 ≤ u → u < t0 + k → reset u = false) :
    ∀ d, d ≤ k → running start stop reset (t0 + d) = false ∧
      count start stop reset (t0 + d) = count start stop reset t0 := by
  intro d
  induction d with
  | zero => intro _; exact ⟨hrun, rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨ihr, ihc⟩ := ih (by omega)
    have hs := hnost (t0 + d) (by omega) (by omega)
    have hr := hnor (t0 + d) (by omega) (by omega)
    rw [← Nat.add_assoc]
    refine ⟨?_, ?_⟩
    · simp [running, hs, hr, ihr]
    · rw [stopped_holds_count _ _ _ _ ihr hr, ihc]

theorem resume_without_reset (start stop reset : ℕ → Bool) (t1 t2 t3 t4 : ℕ)
    (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (hst1 : start t1 = true) (hsp2 : stop t2 = true)
    (hst3 : start t3 = true) (hsp4 : stop t4 = true)
    (hnosp1 : ∀ k, t1 ≤ k → k < t2 → stop k = false)
    (hnost_mid : ∀ k, t2 < k → k < t3 → start k = false)
    (hnosp2 : ∀ k, t3 ≤ k → k < t4 → stop k = false)
    (hnor : ∀ k, t1 ≤ k → k ≤ t4 → reset k = false) :
    running start stop reset (t4 + 1) = false ∧
      count start stop reset (t4 + 1) =
        (count start stop reset (t1 + 1) + (t2 - t1) + (t4 - t3)) % 2 ^ 32 := by
  obtain ⟨hA1, hA2⟩ := elapsed_interval start stop reset t1 t2 h12 hst1 hsp2 hnosp1
    (fun k h1 h2 => hnor k h1 (by omega))
  have hH := hold_while_stopped start stop reset (t2 + 1) (t3 - (t2 + 1)) hA1
    (fun u h1 h2 => hnost_mid u (by omega) (by omega))
    (fun u h1 h2 => hnor u (by omega) (by omega)) (t3 - (t2 + 1)) (Nat.le_refl _)
  have e : t2 + 1 + (t3 - (t2 + 1)) = t3 := by omega
  rw [e] at hH
  obtain ⟨hH1, hH2⟩ := hH
  have hC := stopped_holds_count start stop reset t3 hH1 (hnor t3 (by omega) (by omega))
  obtain ⟨hB1, hB2⟩ := elapsed_interval start stop reset t3 t4 h34 hst3 hsp4 hnosp2
    (fun k h1 h2 => hnor k (by omega) h2)
  refine ⟨hB1, ?_⟩
  rw [hB2, hC, hH2, hA2, Nat.mod_add_mod]

theorem wrap_around_exact (start stop reset : ℕ → Bool) (t_start : ℕ)
    (hst : start t_start = true) (hsp : stop (t_start + 2 ^ 32) = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_start + 2 ^ 32 → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_start + 2 ^ 32 → reset k = false)
    (hzero : count start stop reset (t_start + 1) = 0) :
    count start stop reset (t_start + 2 ^ 32) = 2 ^ 32 - 1 ∧
      count start stop reset (t_start + 2 ^ 32 + 1) = 0 ∧
        running start stop reset (t_start + 2 ^ 32 + 1) = false := by
  have hpos : 0 < 2 ^ 32 := Nat.two_pow_pos 32
  have hI := running_interval start stop reset t_start (t_start + 2 ^ 32) (by omega)
    hst hnosp hnor
  have hsub : t_start + 2 ^ 32 - t_start = 2 ^ 32 := by omega
  rw [hsub, hzero] at hI
  refine ⟨?_, ?_, stop_priority _ _ _ _ hsp⟩
  · have h := (hI (2 ^ 32 - 1) (by omega)).2
    have e : t_start + 1 + (2 ^ 32 - 1) = t_start + 2 ^ 32 := by omega
    rw [e, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · have h := (hI (2 ^ 32) (Nat.le_refl _)).2
    have e : t_start + 1 + 2 ^ 32 = t_start + 2 ^ 32 + 1 := by omega
    rw [e, Nat.zero_add, Nat.mod_self] at h
    exact h

theorem mid_count_reset (start stop reset : ℕ → Bool) (t_rst k : ℕ)
    (hr : reset t_rst = true)
    (hnost : ∀ u, t_rst + 1 ≤ u → u < t_rst + 1 + k → start u = false) :
    ∀ d, d ≤ k → running start stop reset (t_rst + 1 + d) = false ∧
      count start stop reset (t_rst + 1 + d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨h1, h2, -⟩ := reset_priority start stop reset t_rst hr
    exact ⟨h1, h2⟩
  | succ d ih =>
    intro hd
    obtain ⟨ihr, ihc⟩ := ih (by omega)
    have hs := hnost (t_rst + 1 + d) (by omega) (by omega)
    rw [← Nat.add_assoc]
    refine ⟨?_, ?_⟩
    · simp [running, hs, ihr]
    · rw [count]
      split
      · rfl
      · rw [ihr, ihc]; simp

theorem running_prefix (st1 sp1 rs1 st2 sp2 rs2 : ℕ → Bool) (t : ℕ)
    (hst : ∀ k < t, st1 k = st2 k) (hsp : ∀ k < t, sp1 k = sp2 k)
    (hrs : ∀ k < t, rs1 k = rs2 k) :
    running st1 sp1 rs1 t = running st2 sp2 rs2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [running]
    rw [hst t (Nat.lt_succ_self t), hsp t (Nat.lt_succ_self t), hrs t (Nat.lt_succ_self t),
      ih (fun k hk => hst k (by omega)) (fun k hk => hsp k (by omega))
        (fun k hk => hrs k (by omega))]

theorem count_prefix (st1 sp1 rs1 st2 sp2 rs2 : ℕ → Bool) (t : ℕ)
    (hst : ∀ k < t, st1 k = st2 k) (hsp : ∀ k < t, sp1 k = sp2 k)
    (hrs : ∀ k < t, rs1 k = rs2 k) :
    count st1 sp1 rs1 t = count st2 sp2 rs2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [count]
    rw [hrs t (Nat.lt_succ_self t),
      running_prefix st1 sp1 rs1 st2 sp2 rs2 t (fun k hk => hst k (by omega))
        (fun k hk => hsp k (by omega)) (fun k hk => hrs k (by omega)),
      ih (fun k hk => hst k (by omega)) (fun k hk => hsp k (by omega))
        (fun k hk => hrs k (by omega))]

end Casper.Blocks.Stopwatch
