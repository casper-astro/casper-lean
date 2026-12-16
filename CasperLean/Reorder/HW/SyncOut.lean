/-
  The `sync_out` path (`reorder_init.m` lines 177-196, identical in stock and patched and in
  every drawing): `pre_sync_delay` (P) -> `sync_delay_en` (DelayLen = N, enabled by
  `pre_sync_delay OR delay_we0`) -> `post_sync_delay` (bl + 2·db + fl) -> `sync_out`.

  `sync_delay_en` (casper_library_delays, system_238): Counter (Down, load pin, en),
  load = In, din = DelayLen, CE = In | ((In | c≠0) & en); Out = Mux(UseCounter=1) of
  (c == 1).  So c' = In ? N : (c≠0 ∧ en) ? c-1 : c, and Out = (c = 1).
-/
import CasperLean.Reorder.HW.Order1

namespace Reorder
namespace HW
namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

section
variable (Pd L2 : ℕ)

def psd : ℕ → Bool := dly Pd false c.sync
def we0 : ℕ → Bool := dly Pd false c.en
/-- The `sync_delay_en` down-counter. -/
def sdeCnt : ℕ → ℕ
  | 0 => 0
  | s + 1 => if c.psd Pd s then N
             else if decide (sdeCnt s ≠ 0) && (c.psd Pd s || c.we0 Pd s) then sdeCnt s - 1
             else sdeCnt s
def syncOut : ℕ → Bool := dly L2 false (fun s => decide (c.sdeCnt Pd s = 1))

/-- The counter in input time: `cc t` is the count in the cycle where input cycle `t`'s
  delayed sync/en arrive. -/
def cc (t : ℕ) : ℕ := c.sdeCnt Pd (t + Pd)

theorem cc_zero : c.cc Pd 0 = 0 := by
  unfold cc
  have : ∀ s ≤ Pd, c.sdeCnt Pd s = 0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 : c.psd Pd s = false := by unfold psd; exact dly_of_lt _ _ (by omega)
      rw [sdeCnt, h1, ih (by omega)]; simp
  exact this _ (by omega)

theorem cc_succ (t : ℕ) :
    c.cc Pd (t + 1) = if c.sync t then N
      else if decide (c.cc Pd t ≠ 0) && c.en t then c.cc Pd t - 1 else c.cc Pd t := by
  unfold cc
  rw [show t + 1 + Pd = (t + Pd) + 1 by omega, sdeCnt]
  have h1 : c.psd Pd (t + Pd) = c.sync t := by unfold psd; rw [dly_add]
  have h2 : c.we0 Pd (t + Pd) = c.en t := by unfold we0; rw [dly_add]
  rw [h1, h2]
  cases c.sync t <;> simp

theorem syncOut_at (t : ℕ) : c.syncOut Pd L2 (t + (Pd + L2)) = decide (c.cc Pd t = 1) := by
  unfold syncOut cc
  rw [show t + (Pd + L2) = (t + Pd) + L2 by omega, dly_add]

/-- During pipeline fill `sync_out` is low. -/
theorem syncOut_fill (s : ℕ) (hs : s < Pd + L2) : c.syncOut Pd L2 s = false := by
  unfold syncOut
  by_cases h : L2 ≤ s
  · rw [dly_of_le _ _ h]
    have : c.sdeCnt Pd (s - L2) = 0 := by
      have := c.cc_zero Pd
      unfold cc at this
      have key : ∀ u ≤ Pd, c.sdeCnt Pd u = 0 := by
        intro u hu
        induction u with
        | zero => rfl
        | succ u ih =>
          have h1 : c.psd Pd u = false := by unfold psd; exact dly_of_lt _ _ (by omega)
          rw [sdeCnt, h1, ih (by omega)]; simp
      exact key _ (by omega)
    simp [this]
  · rw [dly_of_lt _ _ (by omega)]

/-- **Closed form.** Before any sync the counter is 0. -/
theorem cc_nosync (u : ℕ) (h : ∀ w < u, c.sync w = false) : c.cc Pd u = 0 := by
  induction u with
  | zero => exact c.cc_zero Pd
  | succ u ih =>
    rw [c.cc_succ, h u (by omega), ih (fun w hw => h w (by omega))]; simp

/-- **Closed form.** After a sync at `t0` and before the next one, the counter is `N` minus
  the number of enabled cycles strictly after `t0` (saturating at 0). -/
theorem cc_after (t0 : ℕ) (hs : c.sync t0 = true) :
    ∀ u, t0 < u → (∀ w, t0 < w → w < u → c.sync w = false) →
      c.cc Pd u = N - nen c.inp (t0 + 1) u := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro h1 hno
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h1) with h | h
    · subst h; rw [c.cc_succ, hs, nen_self]; simp
    · rw [c.cc_succ, hno u h (by omega), ih h (fun w hw1 hw2 => hno w hw1 (by omega)),
        nen_succ _ (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Cfg.en]
      by_cases he : (c.inp u).en = true <;> simp [he] <;> (try split_ifs) <;> omega

theorem lastSync (u : ℕ) (h : ∃ w < u, c.sync w = true) :
    ∃ t0 < u, c.sync t0 = true ∧ ∀ w, t0 < w → w < u → c.sync w = false := by
  induction u with
  | zero => obtain ⟨w, hw, -⟩ := h; omega
  | succ u ih =>
    by_cases hs : c.sync u = true
    · exact ⟨u, by omega, hs, fun w h1 h2 => by omega⟩
    · obtain ⟨w, hw, hsw⟩ := h
      have hw' : w < u := by
        rcases Nat.lt_or_ge w u with h' | h'
        · exact h'
        · obtain rfl : w = u := by omega
          exact absurd hsw hs
      obtain ⟨t0, ht0, hs0, hno⟩ := ih ⟨w, hw', hsw⟩
      refine ⟨t0, by omega, hs0, fun w' h1 h2 => ?_⟩
      rcases Nat.lt_or_ge w' u with h' | h'
      · exact hno w' h1 h'
      · obtain rfl : w' = u := by omega
        simpa using hs

/-- **`sync_out`, exact characterization.** `sync_out` is high `D = Pd + L2` cycles after
  input cycle `u` iff the most recent input sync `t0 < u` has exactly `N - 1` enabled cycles
  strictly between it and `u`. -/
theorem syncOut_iff (u : ℕ) :
    c.syncOut Pd L2 (u + (Pd + L2)) = true ↔
      ∃ t0 < u, c.sync t0 = true ∧ (∀ w, t0 < w → w < u → c.sync w = false) ∧
        nen c.inp (t0 + 1) u = N - 1 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [c.syncOut_at, decide_eq_true_iff]
  constructor
  · intro h
    by_cases hex : ∃ w < u, c.sync w = true
    · obtain ⟨t0, ht0, hs0, hno⟩ := c.lastSync u hex
      refine ⟨t0, ht0, hs0, hno, ?_⟩
      rw [c.cc_after Pd t0 hs0 u ht0 hno] at h
      have := nen_le c.inp (t0 + 1) u
      omega
    · simp only [not_exists, not_and, Bool.not_eq_true] at hex
      rw [c.cc_nosync Pd u hex] at h
      omega
  · rintro ⟨t0, ht0, hs0, hno, hn⟩
    rw [c.cc_after Pd t0 hs0 u ht0 hno, hn]; omega

/-- A marker cycle in input time, attributed to the sync `t0`. -/
theorem marker_iff_count (t0 : ℕ) (hs : c.sync t0 = true) (u : ℕ) (hu : t0 < u)
    (hno : ∀ w, t0 < w → w < u → c.sync w = false) :
    c.syncOut Pd L2 (u + (Pd + L2)) = true ↔ nen c.inp (t0 + 1) u = N - 1 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [c.syncOut_at, decide_eq_true_iff, c.cc_after Pd t0 hs u hu hno]
  have := nen_le c.inp (t0 + 1) u
  omega

theorem nen_step_le {γ : Type} (inp : ℕ → Inp γ) (a x : ℕ) (h : a ≤ x) :
    nen inp a (x + 1) ≤ nen inp a x + 1 := by
  rw [nen_succ _ h]; split_ifs <;> omega

theorem ivt {γ : Type} (inp : ℕ → Inp γ) (a k : ℕ) :
    ∀ b, a ≤ b → k ≤ nen inp a b → ∃ x, a ≤ x ∧ x ≤ b ∧ nen inp a x = k := by
  intro b
  induction b with
  | zero =>
    intro h hk
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, le_rfl, le_rfl, by rw [nen_self] at hk ⊢; omega⟩
  | succ b ih =>
    intro hab hk
    rcases Nat.eq_or_lt_of_le hab with h | h
    · exact ⟨a, le_rfl, by omega, by rw [← h, nen_self] at hk; rw [nen_self]; omega⟩
    · by_cases hk' : k ≤ nen inp a b
      · obtain ⟨x, h1, h2, h3⟩ := ih (by omega) hk'
        exact ⟨x, h1, by omega, h3⟩
      · have := nen_step_le inp a b (by omega)
        exact ⟨b + 1, by omega, le_rfl, by omega⟩

/-- **C3.4 (one output sync per input sync; absorption, exactly).** For consecutive syncs
  `t0 < t1`, the sync `t0` produces a marker (a `sync_out` cycle attributed to it, in
  `(t0, t1]`) iff at least `N - 1` enabled cycles lie strictly between them. -/
theorem marker_exists_iff (t0 t1 : ℕ) (hs : c.sync t0 = true) (h01 : t0 < t1)
    (hno : ∀ w, t0 < w → w < t1 → c.sync w = false) :
    (∃ u, t0 < u ∧ u ≤ t1 ∧ c.syncOut Pd L2 (u + (Pd + L2)) = true) ↔
      N - 1 ≤ nen c.inp (t0 + 1) t1 := by
  constructor
  · rintro ⟨u, h1, h2, hm⟩
    rw [c.marker_iff_count Pd L2 t0 hs u h1 (fun w hw1 hw2 => hno w hw1 (by omega))] at hm
    rw [← hm]; exact nen_mono _ (by omega) h2
  · intro hk
    obtain ⟨x, h1, h2, h3⟩ := ivt c.inp (t0 + 1) (N - 1) t1 (by omega) hk
    exact ⟨x, by omega, h2,
      (c.marker_iff_count Pd L2 t0 hs x (by omega) (fun w hw1 hw2 => hno w hw1 (by omega))).2 h3⟩

/-- The marker attributed to a sync is one contiguous run. -/
theorem marker_contiguous (t0 : ℕ) (hs : c.sync t0 = true) (u1 u u2 : ℕ) (h1 : t0 < u1)
    (h2 : u1 ≤ u) (h3 : u ≤ u2) (hno : ∀ w, t0 < w → w < u2 → c.sync w = false)
    (hm1 : c.syncOut Pd L2 (u1 + (Pd + L2)) = true)
    (hm2 : c.syncOut Pd L2 (u2 + (Pd + L2)) = true) :
    c.syncOut Pd L2 (u + (Pd + L2)) = true := by
  rw [c.marker_iff_count Pd L2 t0 hs u1 h1 (fun w a b => hno w a (by omega))] at hm1
  rw [c.marker_iff_count Pd L2 t0 hs u2 (by omega) hno] at hm2
  rw [c.marker_iff_count Pd L2 t0 hs u (by omega) (fun w a b => hno w a (by omega))]
  have := nen_mono c.inp (by omega : t0 + 1 ≤ u1) h2
  have := nen_mono c.inp (by omega : t0 + 1 ≤ u) h3
  omega

/-- Runs of different syncs are separated: no marker in the cycle after a sync (`N ≥ 2`). -/
theorem no_marker_after_sync (hN : 2 ≤ N) (t1 : ℕ) (hs : c.sync t1 = true) :
    c.syncOut Pd L2 (t1 + 1 + (Pd + L2)) = false := by
  rw [c.syncOut_at, c.cc_succ, hs]; simp; omega

/-- Before the first sync there is no marker. -/
theorem no_marker_before_first (u : ℕ) (h : ∀ w < u, c.sync w = false) :
    c.syncOut Pd L2 (u + (Pd + L2)) = false := by
  rw [c.syncOut_at, c.cc_nosync Pd u h]; simp

/-- **Where a marker run ends (C3.3, sync-path side).** Let `e` be the `N`-th enabled cycle
  after the sync `t0`, with no other sync in between.  Then the run ends exactly at `e`
  (`valid` is high there), and from every cycle of the run the next enabled cycle is `e`. -/
theorem marker_end (hN : 2 ≤ N) (t0 e : ℕ) (hs : c.sync t0 = true) (he : t0 < e)
    (hen : c.en e = true) (hcnt : nen c.inp (t0 + 1) e = N - 1)
    (hno : ∀ w, t0 < w → w < e → c.sync w = false) :
    c.syncOut Pd L2 (e + (Pd + L2)) = true ∧ c.syncOut Pd L2 (e + 1 + (Pd + L2)) = false ∧
      ∀ u, t0 < u → u ≤ e → c.syncOut Pd L2 (u + (Pd + L2)) = true →
        ∀ w, u ≤ w → w < e → c.en w = false := by
  refine ⟨(c.marker_iff_count Pd L2 t0 hs e he hno).2 hcnt, ?_, ?_⟩
  · by_cases hse : c.sync e = true
    · exact c.no_marker_after_sync Pd L2 hN e hse
    · have hno' : ∀ w, t0 < w → w < e + 1 → c.sync w = false := by
        intro w h1 h2
        rcases Nat.lt_or_ge w e with h | h
        · exact hno w h1 h
        · obtain rfl : w = e := by omega
          simpa using hse
      rw [Bool.eq_false_iff]
      intro hm
      rw [c.marker_iff_count Pd L2 t0 hs (e + 1) (by omega) hno', nen_succ _ (by omega)] at hm
      simp [Cfg.en] at hen
      simp [hen] at hm; omega
  · intro u h1 h2 hm w hw1 hw2
    rw [c.marker_iff_count Pd L2 t0 hs u h1 (fun w a b => hno w a (by omega))] at hm
    by_contra hw
    have hw' : c.en w = true := by simpa using hw
    have a1 := nen_mono c.inp (by omega : t0 + 1 ≤ u) hw1
    have a2 : nen c.inp (t0 + 1) (w + 1) = nen c.inp (t0 + 1) w + 1 := by
      rw [nen_succ _ (by omega)]; simp [Cfg.en] at hw'; simp [hw']
    have a3 := nen_mono c.inp (by omega : t0 + 1 ≤ w + 1) (by omega : w + 1 ≤ e)
    omega

end

end Cfg
end HW
end Reorder
