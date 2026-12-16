import CasperLean.Blocks.SquareTransposerNoDuplication

/-!
# Event identity for arbitrary finite service histories

No-duplication is a finite-prefix safety property. It does not require the
infinite input-service enumeration used to guarantee delivery of every event.
The rank lemmas below count only accepted clocks already present in a history.
They prove uniqueness at any two valid physical output clocks, even when input
enable eventually remains false forever. Reset is unrestricted.

These results compare original clock/lane identities, not equal payload values.
Repeated register values on invalid clocks are not additional deliveries.
No future-service assumption or assumed output-correctness oracle is used.
-/

namespace Casper.Blocks.SquareTransposer

/-- The finite service rank of an accepted history entry. -/
theorem acceptedBefore_getElem_rank (enable : Nat → Bool) (t i s : Nat)
    (hp : (acceptedBefore enable t)[i]? = some s) :
    (acceptedBefore enable t).length = (acceptedBefore enable s).length + i + 1 := by
  induction t generalizing i s with
  | zero => simp [acceptedBefore_zero] at hp
  | succ t ih =>
    cases he : enable t with
    | false =>
      simp only [acceptedBefore_succ, he, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact ih i s hp
    | true =>
      simp only [acceptedBefore_succ, he, ↓reduceIte] at hp ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero] at hp
        have hs : t = s := Option.some.inj hp
        subst s
        simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        have hr := ih i s hp
        simp only [List.length_cons]
        omega

/-- A present d-step prior clock fixes the finite service-rank difference. -/
theorem previousClock_rank (enable : Nat → Bool) (d t s : Nat)
    (hp : previousClock d enable t = some s) :
    (acceptedBefore enable t).length = (acceptedBefore enable s).length + d := by
  cases d with
  | zero =>
    simp only [previousClock_zero] at hp
    have hs : t = s := Option.some.inj hp
    subst s
    omega
  | succ d =>
    simp only [previousClock, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hp
    have hr := acceptedBefore_getElem_rank enable t d s hp
    omega

/-- A fixed delay cannot read one original clock at two serviced clocks. -/
theorem previousClock_active_injective {enable : Nat → Bool} {d t t' s : Nat}
    (ht : enable t = true) (ht' : enable t' = true)
    (hp : previousClock d enable t = some s)
    (hp' : previousClock d enable t' = some s) : t = t' := by
  apply active_clock_count_injective ht ht'
  rw [previousClock_rank enable d t s hp, previousClock_rank enable d t' s hp']

/-- At an active observation clock, a present prior clock is also active.
The observation hypothesis matters for the zero-delay bypass. -/
theorem previousClock_preserves_active {enable : Nat → Bool} {d t s : Nat}
    (ht : enable t = true) (hp : previousClock d enable t = some s) :
    enable s = true := by
  by_cases hd : d = 0
  · rw [hd, previousClock_zero] at hp
    exact (Option.some.inj hp) ▸ ht
  · exact (previousClock_member (by omega) hp).2

/-- Decompose a present async origin into its exact front-delay and back-delay
reads. This uses only the observed finite history, with no service schedule. -/
theorem sourceOrigin_async_decomposition {n t o : Nat}
    (enable reset : Nat → Bool) (ht : n ≤ t) (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset t o = some p) :
    ∃ b, previousClock (laneCount n - 1 - o) enable (t - n) = some b ∧
      p.2 = routeLane (laneCount n)
        (negResidue (laneCount n) (epochCount enable reset b)) o ∧
      previousClock p.2 enable b = some p.1 := by
  unfold sourceOrigin at hp
  have hservice : backService n true enable = outputService n enable := rfl
  rw [hservice] at hp
  rw [previousClock_outputService ht] at hp
  cases hb : previousClock (laneCount n - 1 - o) enable (t - n) with
  | none => simp only [hb, Option.map_none, Option.bind_none] at hp; cases hp
  | some b =>
    have hbn : ¬ b + n < n := by omega
    simp only [hb, Option.map_some, Option.bind_some, hbn, ↓reduceIte,
      Nat.add_sub_cancel] at hp
    let q := routeLane (laneCount n)
      (negResidue (laneCount n) (epochCount enable reset b)) o
    change (previousClock q enable b).map (fun s => (s, q)) = some p at hp
    obtain ⟨s, hs, hpair⟩ := Option.map_eq_some_iff.mp hp
    have hq : q = p.2 := congrArg Prod.snd hpair
    have hsource : s = p.1 := congrArg Prod.fst hpair
    exact ⟨b, rfl, hq.symm, by simpa only [hq, hsource] using hs⟩

/-- Every present valid output identifies an actually accepted input clock and
a real input lane. This remains true after the final input service. -/
theorem sourceOrigin_valid_has_input_finite {n t o : Nat}
    (enable reset : Nat → Bool)
    (hv : outputService n enable t = true) (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset t o = some p) :
    enable p.1 = true ∧ p.2 < laneCount n ∧ p.1 ≤ t - n := by
  obtain ⟨ht, he⟩ := (outputService_true_iff n enable t).mp hv
  obtain ⟨b, hb, hq, hs⟩ := sourceOrigin_async_decomposition enable reset ht p hp
  have hbactive := previousClock_preserves_active he hb
  refine ⟨previousClock_preserves_active hbactive hs, ?_, ?_⟩
  · rw [hq]
    exact routeLane_bounded (laneCount_pos n) _ _
  · have hsb := previousClock_not_future hs
    have hbt := previousClock_not_future hb
    omega

/-- Arbitrary enable/reset histories, including permanently stopped service:
one original input clock/lane cannot appear at two distinct valid physical
output positions. No infinite enumeration or eventual progress is required. -/
theorem sourceOrigin_valid_no_duplication_finite {n t t' o o' : Nat}
    (enable reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n)
    (hv : outputService n enable t = true) (hv' : outputService n enable t' = true)
    (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset t o = some p)
    (hp' : sourceOrigin n true enable reset t' o' = some p) :
    t = t' ∧ o = o' := by
  obtain ⟨ht, he⟩ := (outputService_true_iff n enable t).mp hv
  obtain ⟨ht', he'⟩ := (outputService_true_iff n enable t').mp hv'
  obtain ⟨b, hb, hq, hs⟩ := sourceOrigin_async_decomposition enable reset ht p hp
  obtain ⟨b', hb', hq', hs'⟩ := sourceOrigin_async_decomposition enable reset ht' p hp'
  have hbactive := previousClock_preserves_active he hb
  have hbactive' := previousClock_preserves_active he' hb'
  have hbarrel : b = b' := previousClock_active_injective hbactive hbactive' hs hs'
  subst b'
  have hlane : o = o' := routeLane_injective (laneCount_pos n) _ ho ho' (hq.symm.trans hq')
  subst o'
  have hinputtime : t - n = t' - n := previousClock_active_injective he he' hb hb'
  exact ⟨by omega, rfl⟩

/-- Independent physical-clock/lane tags supplied at the public input. -/
def identityInput (enable reset : Nat → Bool) : CircuitInput (Option (Nat × Nat)) :=
  { data := fun s q => some (s, q), sync := reset, enable := enable }

/-- Executing the circuit on identity tags returns exactly its proved origin,
including `none` for startup positions that have no accepted source event. -/
theorem runAt_identity_history (n : Nat) (async : Bool)
    (enable reset : Nat → Bool) (t : Nat) (o : Fin (laneCount n)) :
    (runAt n async none (identityInput enable reset) t).data o =
      sourceOrigin n async (inputService async (identityInput enable reset)) reset t o.val := by
  rw [runAt_data_history]
  change ((sourceOrigin n async (inputService async (identityInput enable reset)) reset t o.val).map
    (fun p => some p)).getD none = _
  cases sourceOrigin n async (inputService async (identityInput enable reset)) reset t o.val <;> rfl

/-- Public runner identity uniqueness in both modes. Async observations must
have public dvalid=true; synchronous observations need no validity premise.
Enable and reset may have arbitrary finite or infinite service histories. -/
theorem runAt_identity_no_duplication_finite {n t t' : Nat}
    (async : Bool) (enable reset : Nat → Bool) (o o' : Fin (laneCount n))
    (hv : async = true → (runAt n async none (identityInput enable reset) t).valid = some true)
    (hv' : async = true → (runAt n async none (identityInput enable reset) t').valid = some true)
    (p : Nat × Nat)
    (hp : (runAt n async none (identityInput enable reset) t).data o = some p)
    (hp' : (runAt n async none (identityInput enable reset) t').data o' = some p) :
    t = t' ∧ o = o' := by
  rw [runAt_identity_history] at hp hp'
  cases async with
  | false =>
    change sourceOrigin n false (fun _ => true) reset t o.val = some p at hp
    change sourceOrigin n false (fun _ => true) reset t' o'.val = some p at hp'
    have h := sourceOrigin_continuous_physical_no_duplication false reset o.isLt o'.isLt p hp hp'
    exact ⟨h.1, Fin.ext h.2⟩
  | true =>
    have hvalid := hv rfl
    have hvalid' := hv' rfl
    rw [runAt_valid_history] at hvalid hvalid'
    change some (outputService n enable t) = some true at hvalid
    change some (outputService n enable t') = some true at hvalid'
    change sourceOrigin n true enable reset t o.val = some p at hp
    change sourceOrigin n true enable reset t' o'.val = some p at hp'
    have h := sourceOrigin_valid_no_duplication_finite enable reset o.isLt o'.isLt
      (Option.some.inj hvalid) (Option.some.inj hvalid') p hp hp'
    exact ⟨h.1, Fin.ext h.2⟩

end Casper.Blocks.SquareTransposer
