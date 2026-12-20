import CasperLean.Fixed.SyncDelay.Saved

namespace Casper.Fixed.SyncDelay

theorem fixed_impulse (k : Storage) (d u t : Nat) :
    output ⟨k,d,false,false⟩ (impulse u d) t = .bit (decide (t = u+d)) := by
  rw [fixed_timing]
  by_cases hz : d = 0
  · simp [hz, impulse]
  let c : Config := ⟨k,d,false,false⟩
  by_cases ht : u < t
  · have hl : latest c (impulse u d) t = some u := by
      apply (latest_iff _ _ _ _).mpr
      refine ⟨ht, by simp [accepted, impulse], ?_⟩
      intro j hj _
      simp [accepted, impulse, Nat.ne_of_gt hj]
    unfold c at hl
    simp [hz, hl]
  · have hl : latest c (impulse u d) t = none := by
      cases h : latest c (impulse u d) t with
      | none => rfl
      | some j =>
        obtain ⟨hj, ha, _⟩ := (latest_iff _ _ _ _).mp h
        simp [accepted, impulse, show j ≠ u by omega] at ha
    unfold c at hl
    simp [hz, hl, show t ≠ u+d by omega]

theorem fixed_nonidentity (k : Storage) (d : Nat) (hd : 0 < d) :
    output ⟨k,d,false,false⟩ (impulse 0 d) 0 = .bit false ∧
    output ⟨k,d,false,false⟩ (impulse 0 d) d = .bit true := by
  simp [fixed_impulse, show 0 ≠ d by omega]

theorem sync_load_priority (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (he : c.enabled = true) (_hu : useCounter c = true) :
    (run c x (t+1)).count =
      if (x t).sync then sample c (x t)
      else if (x t).en then (run c x t).count - 1
      else (run c x t).count := by
  rw [count_step c x hx]
  cases hs : (x t).sync <;> cases hen : (x t).en <;> simp [accepted, service, he, hs, hen]

theorem config_coverage (c : Config) : (c.delayLen = 0 ∨ c.delayLen = 1 ∨ 2 ≤ c.delayLen) ∧
    resolve (.scalar c.storage (.ofNat c.delayLen)) c.enabled c.programmable = some c ∧
    (useCounter c = false ↔ c.delayLen = 0 ∧ c.programmable = false) := by
  exact ⟨by omega, rfl, by simp [useCounter]⟩

/-- The same graph that the typed interface returns supplies the public pin
    and both state transitions. Any prior drawing is allowed. -/
theorem admitted_contract (prior : Option Graph) (raw : MaskValue) (en prog : Bool)
    (c : Config) (hc : resolve raw en prog = some c) (x : Stream) (hx : Legal c x) (t : Nat) :
    initializeDrawing prior raw en prog = .drawn (generate c) ∧
    c.delayLen < 2^bitWidth c ∧
    clock (generate c) (run c x t) (ports c (x t)) =
      (run c x (t+1), .bit (contract c x t)) ∧
    (run c x (t+1)).count = remaining c x (t+1) ∧
    (run c x (t+1)).count < 2^bitWidth c := by
  refine ⟨by simp [initializeDrawing, hc], (load_capacity c).2, ?_,
    count_history c x hx _, counter_bound c x _⟩
  exact Prod.ext rfl (output_history c x hx t)

end Casper.Fixed.SyncDelay
