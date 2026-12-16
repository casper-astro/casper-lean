import CasperLean.Fixed.SyncDelay.History

namespace Casper.Fixed.SyncDelay

theorem latest_iff (c : Config) (x : Stream) (u t : Nat) :
    latest c x t = some u ↔ u < t ∧ accepted c (x u) = true ∧
      ∀ j, u < j → j < t → accepted c (x j) = false := by
  induction t with
  | zero => simp [latest]
  | succ t ih =>
    rw [latest]
    cases h : accepted c (x t)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hu, ha, hq⟩
        refine ⟨by omega, ha, ?_⟩
        intro j hj hj'
        by_cases he : j = t
        · exact he.symm ▸ h
        exact hq j hj (by omega)
      · rintro ⟨hu, ha, hq⟩
        have : u ≠ t := by intro he; subst u; simp [ha] at h
        exact ⟨by omega, ha, fun j hj hj' => hq j hj (by omega)⟩
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, h, by intros; omega⟩
      · rintro ⟨hu, _, hq⟩
        by_cases he : u < t
        · have := hq t he (by omega)
          simp [h] at this
        omega

theorem reload (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (ha : accepted c (x t) = true) :
    latest c x (t+1) = some t ∧ (run c x (t+1)).count = sample c (x t) := by
  simp [latest, ha, count_step c x hx]

theorem disabled_stall (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (he : c.enabled = true) (hu : useCounter c = true) (hs : (x t).en = false) :
    accepted c (x t) = false ∧ (run c x (t+1)).count = (run c x t).count ∧
    due c (run c x (t+1)) = false := by
  simp [accepted, gated, he, hu, hs, count_step c x hx, due_service c x _ hu, moved, service]

theorem programmable_zero (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hp : c.programmable = true) (ha : accepted c (x t) = true) (hz : (x t).delay = 0) :
    output c x t = .bit true ∧ (run c x (t+1)).count = 0 := by
  simp [output_history c x hx, contract, ha, count_step c x hx, sample, hp, hz]

theorem due_survives_reload (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hu : useCounter c = true) (hd : expiry c x t = true) (ha : accepted c (x t) = true) :
    output c x t = .bit true ∧ (run c x (t+1)).count = sample c (x t) := by
  refine ⟨?_, (reload c x hx t ha).2⟩
  rw [output_history c x hx]
  cases hp : c.programmable
  · have hn : c.delayLen ≠ 0 := by simpa [useCounter, hp] using hu
    simp [contract, hp, hn, hd]
  · simp [contract, hp, hd]

theorem fixed_zero (k : Storage) (en : Bool) (x : Stream) (t : Nat) :
    output ⟨k,0,en,false⟩ x t = .bit (x t).sync := by
  rw [output_history _ x (by simp [Legal])]
  rfl

theorem fixed_one (k : Storage) (en : Bool) (x : Stream) (t : Nat) :
    output ⟨k,1,en,false⟩ x (t+1) = .bit ((x t).sync && (if en then (x t).en else true)) := by
  let c : Config := ⟨k,1,en,false⟩
  have hx : Legal c x := by simp [Legal, c]
  have hb : (run c x t).count ≤ 1 := by
    rw [count_history c x hx, remaining]
    cases latest c x t <;> simp [sample, c]
  change output c x (t+1) = _
  rw [output, routed_clock]
  change Value.bit (due c (run c x (t+1))) = _
  rw [due_service c x _ (by rfl), moved, count_step c x hx]
  have hne : 1 ≠ (run c x t).count - 1 := by omega
  cases en <;> cases he : (x t).en <;> cases hs : (x t).sync <;>
    simp [accepted, gated, sample, service, useCounter, c, hs, he] at hne ⊢ <;> omega

theorem service_delivery (c : Config) (x : Stream) (hx : Legal c x) (u t : Nat)
    (hut : u < t) (ha : accepted c (x u) = true)
    (hq : ∀ j, u < j → j < t → accepted c (x j) = false)
    (hm : moved c x t = true)
    (hd : sample c (x u) = (ticks c x t - ticks c x (u+1)) + 1) :
    output c x t = .bit true := by
  have hl := (latest_iff c x u t).mpr ⟨hut, ha, hq⟩
  have hex : expiry c x t = true := by simp [expiry, hl, hd, hm]
  rw [output_history c x hx]
  cases hp : c.programmable
  · have hpos : c.delayLen ≠ 0 := by simp [sample, hp] at hd; omega
    simp [contract, hp, hpos, hex]
  · simp [contract, hp, hex]

theorem ticks_all (c : Config) (x : Stream) (h : ∀ j, service c (x j) = true) (t : Nat) :
    ticks c x t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ticks, ih, h]

/-- Fixed, unqualified public block. No spacing assumption, even on a due edge. -/
theorem fixed_timing (k : Storage) (d : Nat) (x : Stream) (t : Nat) :
    output ⟨k,d,false,false⟩ x t = .bit
      (if d = 0 then (x t).sync else
        match latest ⟨k,d,false,false⟩ x t with
        | none => false
        | some u => decide (t = u+d)) := by
  let c : Config := ⟨k,d,false,false⟩
  have hx : Legal c x := by simp [Legal, c]
  change output c x t = _
  rw [output_history c x hx]
  change Value.bit (if d = 0 then (x t).sync else expiry c x t) = _
  by_cases hd : d = 0
  · simp [hd]
  simp only [hd, ↓reduceIte, expiry]
  cases hl : latest c x t with
  | none => rfl
  | some u =>
    have hb := latest_bound c x t u hl
    have hm : moved c x t = true := by cases t <;> first | omega | rfl
    have all := ticks_all c x (by intro j; rfl)
    simp only [all, hm, Bool.and_true, Value.bit.injEq, decide_eq_decide]
    change d = t - (u+1) + 1 ↔ _
    omega

theorem fixed_delivery (k : Storage) (d u : Nat) (x : Stream) (hd : 0 < d)
    (ha : (x u).sync = true)
    (hq : ∀ j, u < j → j < u+d → (x j).sync = false) :
    output ⟨k,d,false,false⟩ x (u+d) = .bit true := by
  have hl := (latest_iff ⟨k,d,false,false⟩ x u (u+d)).mpr ⟨by omega, ha, hq⟩
  simp [fixed_timing, hl, Nat.ne_of_gt hd]

def impulse (n v : Nat) : Stream := fun j => ⟨decide (j = n), true, v⟩

theorem productive (c : Config) (u : Nat) :
    Legal c (impulse u c.delayLen) ∧
    output c (impulse u c.delayLen) (u+c.delayLen) = .bit true := by
  let x := impulse u c.delayLen
  have hx : Legal c x := fun _ _ => (load_capacity c).2
  have ha : accepted c (x u) = true := by simp [accepted, x, impulse]
  refine ⟨hx, ?_⟩
  by_cases hz : c.delayLen = 0
  · rw [output_history c x hx]
    cases hp : c.programmable <;> simp [contract, hp, hz, x, impulse, accepted]
  have all : ∀ j, service c (x j) = true := by simp [service, x, impulse]
  apply service_delivery c x hx u _ (by omega) ha
  · intro j hj _
    simp [accepted, impulse, x, Nat.ne_of_gt hj]
  · cases ht : u+c.delayLen with
    | zero => omega
    | succ t => exact all t
  · rw [ticks_all c x all, ticks_all c x all]
    simp [sample, x, impulse]
    omega

end Casper.Fixed.SyncDelay
