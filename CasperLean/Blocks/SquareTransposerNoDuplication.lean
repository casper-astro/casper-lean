import CasperLean.Blocks.SquareTransposerProgress
import CasperLean.Blocks.SquareTransposerRouting

/-!
# No duplicated identities among all present serviced outputs

Forward delivery and injectivity of chosen delivery coordinates do not alone
exclude an extra, unchosen output of the same event. This module analyzes every
serviced output, including both startup-underflow cases, and proves that each
present original clock/lane has exactly its routed delivery coordinate.

The input-side service enumeration permits arbitrary stalls. Resets are
arbitrary and need not coincide with enabled clocks. Comparisons concern source
event identities, never equal payload values. Repeated values on unserviced
clocks are intentionally not counted as additional delivered events.
-/

namespace Casper.Blocks.SquareTransposer

/-- Complete service-index equation, including an insufficient input history. -/
theorem previousClock_at_service_total {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (d k : Nat) :
    previousClock d enable (clock k) =
      if d ≤ k then some (clock (k - d)) else none := by
  by_cases hd : d ≤ k
  · rw [ite_eq_left hd]
    exact previousClock_at_service service hd
  · rw [ite_eq_right hd]
    have hd0 : d ≠ 0 := by omega
    simp only [previousClock, hd0, ↓reduceIte]
    apply List.getElem?_eq_none
    rw [service.count]
    omega

/-- Every serviced output is classified: an unfilled back register, an unfilled
selected front register, or one exact accepted input clock/lane. -/
theorem sourceOrigin_at_service_total {n j o : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool) :
    sourceOrigin n true enable reset (clock j + n) o =
      if laneCount n - 1 - o ≤ j then
        let b := j - (laneCount n - 1 - o)
        let q := routeLane (laneCount n)
          (negResidue (laneCount n) (epochCount enable reset (clock b))) o
        if q ≤ b then some (clock (b - q), q) else none
      else none := by
  unfold sourceOrigin
  change (previousClock (laneCount n - 1 - o) (outputService n enable)
    (clock j + n)).bind _ = _
  rw [previousClock_outputService (by omega), Nat.add_sub_cancel,
    previousClock_at_service_total service]
  by_cases hback : laneCount n - 1 - o ≤ j
  · simp only [hback, ↓reduceIte, Option.map_some, Option.bind_some]
    have hb : ¬clock (j - (laneCount n - 1 - o)) + n < n := by omega
    simp only [hb, ↓reduceIte, Nat.add_sub_cancel, routeLane]
    rw [previousClock_at_service_total service]
    split <;> rename_i hf
    · simp only [hf, ↓reduceIte, Option.map_some]
    · simp only [hf, ↓reduceIte, Option.map_none]
  · simp only [hback, ↓reduceIte, Option.map_none, Option.bind_none]

/-- Every present serviced origin is an accepted input, with a bounded lane. -/
theorem sourceOrigin_serviced_has_input {n j o : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    {p : Nat × Nat}
    (hp : sourceOrigin n true enable reset (clock j + n) o = some p) :
    ∃ k q, q < laneCount n ∧ p = (clock k, q) := by
  rw [sourceOrigin_at_service_total service reset] at hp
  by_cases hback : laneCount n - 1 - o ≤ j
  · simp only [hback, ↓reduceIte] at hp
    let b := j - (laneCount n - 1 - o)
    let q := routeLane (laneCount n)
      (negResidue (laneCount n) (epochCount enable reset (clock b))) o
    change (if q ≤ b then some (clock (b - q), q) else none) = some p at hp
    by_cases hfront : q ≤ b
    · rw [ite_eq_left hfront] at hp
      exact ⟨b - q, q, routeLane_bounded (laneCount_pos n) _ _,
        (Option.some.inj hp).symm⟩
    · simp only [hfront, ↓reduceIte] at hp
      cases hp
  · simp only [hback, ↓reduceIte] at hp
    cases hp

/-- Any serviced output of a specified accepted input is its previously
constructed delivery coordinate. This rules out additional hidden copies. -/
theorem sourceOrigin_serviced_inverse {n j o k q : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (ho : o < laneCount n)
    (hp : sourceOrigin n true enable reset (clock j + n) o = some (clock k, q)) :
    let phase := fun b => negResidue (laneCount n) (epochCount enable reset (clock b))
    (deliveredEvent (laneCount n) phase k q, deliveredLane (laneCount n) phase k q) = (j, o) := by
  let phase := fun b => negResidue (laneCount n) (epochCount enable reset (clock b))
  change (deliveredEvent (laneCount n) phase k q,
    deliveredLane (laneCount n) phase k q) = (j, o)
  rw [sourceOrigin_at_service_total service reset] at hp
  by_cases hback : laneCount n - 1 - o ≤ j
  · simp only [hback, ↓reduceIte] at hp
    let b := j - (laneCount n - 1 - o)
    let selected := routeLane (laneCount n) (phase b) o
    change (if selected ≤ b then some (clock (b - selected), selected) else none) =
      some (clock k, q) at hp
    by_cases hfront : selected ≤ b
    · rw [ite_eq_left hfront] at hp
      have hpair := Option.some.inj hp
      have hk : b - selected = k := service.injective (congrArg Prod.fst hpair)
      have hq : selected = q := congrArg Prod.snd hpair
      have hsource : routedSource (laneCount n) phase j o = (k, q) := by
        change (b - selected, selected) = (k, q)
        exact Prod.ext hk hq
      have inverse := delivery_of_routedSource (laneCount_pos n) phase j ho hback hfront
      simpa only [hsource] using inverse
    · simp only [hfront, ↓reduceIte] at hp
      cases hp
  · simp only [hback, ↓reduceIte] at hp
    cases hp

/-- Arbitrary stalls and resets: one accepted event/lane cannot appear at two
different serviced output positions. No hypothesis restricts the phase history. -/
theorem sourceOrigin_serviced_no_duplication {n j j' o o' k q : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n)
    (hp : sourceOrigin n true enable reset (clock j + n) o = some (clock k, q))
    (hp' : sourceOrigin n true enable reset (clock j' + n) o' = some (clock k, q)) :
    j = j' ∧ o = o' := by
  have h := sourceOrigin_serviced_inverse service reset ho hp
  have h' := sourceOrigin_serviced_inverse service reset ho' hp'
  exact Prod.mk.inj (h.symm.trans h')

/-- Stronger formulation for any shared present original clock/lane: the caller
does not need to know its accepted-event number in advance. -/
theorem sourceOrigin_serviced_no_duplication_present {n j j' o o' : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n) (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset (clock j + n) o = some p)
    (hp' : sourceOrigin n true enable reset (clock j' + n) o' = some p) :
    j = j' ∧ o = o' := by
  obtain ⟨k, q, _, hidentity⟩ := sourceOrigin_serviced_has_input service reset hp
  rw [hidentity] at hp hp'
  exact sourceOrigin_serviced_no_duplication service reset ho ho' hp hp'

theorem previousClock_continuous_total (d t : Nat) :
    previousClock d (fun _ => true) t = if d ≤ t then some (t - d) else none := by
  exact previousClock_at_service_total continuous_service_enumeration d t

/-- Both modes have the same complete origin classification under continuous
input service. In synchronous mode, the back registers clock during startup;
their early contents are correctly rejected by the barrel-startup condition. -/
theorem sourceOrigin_continuous_total {n j o : Nat} (async : Bool) (reset : Nat → Bool) :
    sourceOrigin n async (fun _ => true) reset (j + n) o =
      if laneCount n - 1 - o ≤ j then
        let b := j - (laneCount n - 1 - o)
        let q := routeLane (laneCount n)
          (negResidue (laneCount n) (epochCount (fun _ => true) reset b)) o
        if q ≤ b then some (b - q, q) else none
      else none := by
  cases async with
  | true =>
    exact sourceOrigin_at_service_total continuous_service_enumeration reset
  | false =>
    unfold sourceOrigin
    change (previousClock (laneCount n - 1 - o) (fun _ => true) (j + n)).bind _ = _
    by_cases hback : laneCount n - 1 - o ≤ j
    · rw [previousClock_continuous (by omega)]
      simp only [hback, ↓reduceIte, Option.bind_some]
      have htime : j + n - (laneCount n - 1 - o) = j - (laneCount n - 1 - o) + n := by omega
      rw [htime]
      have hb : ¬j - (laneCount n - 1 - o) + n < n := by omega
      simp only [hb, ↓reduceIte, Nat.add_sub_cancel, routeLane]
      rw [previousClock_continuous_total]
      split <;> rename_i hf
      · simp only [hf, ↓reduceIte, Option.map_some]
      · simp only [hf, ↓reduceIte, Option.map_none]
    · rw [previousClock_continuous_total]
      simp only [hback, ↓reduceIte]
      by_cases hphysical : laneCount n - 1 - o ≤ j + n
      · simp only [hphysical, ↓reduceIte, Option.bind_some]
        have hb : j + n - (laneCount n - 1 - o) < n := by omega
        simp only [hb, ↓reduceIte]
      · simp only [hphysical, ↓reduceIte, Option.bind_none]

/-- Ordinary and always-enabled async data origins agree, including startup. -/
theorem sourceOrigin_continuous_mode_independent {n j o : Nat}
    (async : Bool) (reset : Nat → Bool) :
    sourceOrigin n async (fun _ => true) reset (j + n) o =
      sourceOrigin n true (fun _ => true) reset (j + n) o := by
  rw [sourceOrigin_continuous_total, sourceOrigin_continuous_total]

/-- Synchronous counterpart, also valid for continuously enabled async mode. -/
theorem sourceOrigin_continuous_no_duplication_present {n j j' o o' : Nat}
    (async : Bool) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n) (p : Nat × Nat)
    (hp : sourceOrigin n async (fun _ => true) reset (j + n) o = some p)
    (hp' : sourceOrigin n async (fun _ => true) reset (j' + n) o' = some p) :
    j = j' ∧ o = o' := by
  rw [sourceOrigin_continuous_mode_independent async reset] at hp hp'
  exact sourceOrigin_serviced_no_duplication_present continuous_service_enumeration reset ho ho' p hp hp'

/-- Counting accepted input clocks is monotone in physical time. -/
theorem accepted_count_monotone (enable : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    (acceptedBefore enable a).length ≤ (acceptedBefore enable b).length := by
  have hs : List.Sublist (List.range a) (List.range b) := List.range_sublist.mpr hab
  have hf := List.Sublist.filter enable hs
  simpa only [acceptedBefore, List.length_reverse] using hf.length_le

theorem accepted_count_strict_of_active {enable : Nat → Bool} {a b : Nat}
    (ha : enable a = true) (hab : a < b) :
    (acceptedBefore enable a).length < (acceptedBefore enable b).length := by
  have h := accepted_count_monotone enable (a := a + 1) (b := b) (by omega)
  rw [acceptedBefore_succ] at h
  simp only [ha, ↓reduceIte, List.length_cons] at h
  omega

/-- Two active input clocks with the same event number must be the same clock. -/
theorem active_clock_count_injective {enable : Nat → Bool} {a b : Nat}
    (ha : enable a = true) (hb : enable b = true)
    (hc : (acceptedBefore enable a).length = (acceptedBefore enable b).length) : a = b := by
  by_cases hab : a < b
  · have := accepted_count_strict_of_active ha hab
    omega
  · by_cases hba : b < a
    · have := accepted_count_strict_of_active hb hba
      omega
    · omega

/-- The input-only enumeration covers every active physical clock. Its declared
history property is therefore sufficient for literal coverage of all services,
not just a selected productive subsequence. -/
theorem ServiceEnumeration.complete {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (t : Nat) (ht : enable t = true) :
    clock (acceptedBefore enable t).length = t := by
  apply active_clock_count_injective (service.active _) ht
  exact service.count _

theorem outputService_true_iff (n : Nat) (enable : Nat → Bool) (t : Nat) :
    outputService n enable t = true ↔ n ≤ t ∧ enable (t - n) = true := by
  by_cases ht : t < n
  · simp [outputService, ht, show ¬n ≤ t by omega]
  · simp [outputService, ht, show n ≤ t by omega]

/-- All physical output clocks whose dvalid is true are covered. Two such
present outputs with the same original clock/lane coincide in time and lane,
under arbitrary stalls and arbitrary reset histories. -/
theorem sourceOrigin_valid_no_duplication {n t t' o o' : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n)
    (hv : outputService n enable t = true) (hv' : outputService n enable t' = true)
    (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset t o = some p)
    (hp' : sourceOrigin n true enable reset t' o' = some p) :
    t = t' ∧ o = o' := by
  obtain ⟨ht, he⟩ := (outputService_true_iff n enable t).mp hv
  obtain ⟨ht', he'⟩ := (outputService_true_iff n enable t').mp hv'
  let j := (acceptedBefore enable (t - n)).length
  let j' := (acceptedBefore enable (t' - n)).length
  have hc : clock j = t - n := service.complete (t - n) he
  have hc' : clock j' = t' - n := service.complete (t' - n) he'
  have htime : clock j + n = t := by rw [hc]; omega
  have htime' : clock j' + n = t' := by rw [hc']; omega
  rw [← htime] at hp
  rw [← htime'] at hp'
  have hindex := sourceOrigin_serviced_no_duplication_present service reset ho ho' p hp hp'
  constructor
  · calc
      t = clock j + n := htime.symm
      _ = clock j' + n := congrArg (fun k => clock k + n) hindex.1
      _ = t' := htime'
  · exact hindex.2

theorem previousClock_not_future {d t s : Nat} {enable : Nat → Bool}
    (hp : previousClock d enable t = some s) : s ≤ t := by
  by_cases hd : d = 0
  · simp only [previousClock, hd, ↓reduceIte] at hp
    have := Option.some.inj hp
    omega
  · have := (previousClock_member (by omega) hp).1
    omega

/-- Neither control mode can manufacture a source origin before the barrel's
physical latency, including the synchronous back registers' early contents. -/
theorem sourceOrigin_before_barrel {n t o : Nat} (async : Bool)
    (enable reset : Nat → Bool) (ht : t < n) :
    sourceOrigin n async enable reset t o = none := by
  unfold sourceOrigin
  cases hb : previousClock (laneCount n - 1 - o) (backService n async enable) t with
  | none => rfl
  | some b =>
    have hbt : b ≤ t := previousClock_not_future hb
    have hbn : b < n := by omega
    simp only [Option.bind_some, hbn, ↓reduceIte]

theorem sourceOrigin_present_after_barrel {n t o : Nat} (async : Bool)
    (enable reset : Nat → Bool) {p : Nat × Nat}
    (hp : sourceOrigin n async enable reset t o = some p) : n ≤ t := by
  by_cases ht : t < n
  · rw [sourceOrigin_before_barrel async enable reset ht] at hp
    cases hp
  · omega

/-- Every present physical-clock output in synchronous mode is unique by its
original event identity. The same result covers continuously enabled async
mode without requiring the caller to supply a separately indexed time. -/
theorem sourceOrigin_continuous_physical_no_duplication {n t t' o o' : Nat}
    (async : Bool) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n) (p : Nat × Nat)
    (hp : sourceOrigin n async (fun _ => true) reset t o = some p)
    (hp' : sourceOrigin n async (fun _ => true) reset t' o' = some p) :
    t = t' ∧ o = o' := by
  have ht := sourceOrigin_present_after_barrel async (fun _ => true) reset hp
  have ht' := sourceOrigin_present_after_barrel async (fun _ => true) reset hp'
  have hpindex : sourceOrigin n async (fun _ => true) reset ((t - n) + n) o = some p := by
    simpa only [Nat.sub_add_cancel ht] using hp
  have hpindex' : sourceOrigin n async (fun _ => true) reset ((t' - n) + n) o' = some p := by
    simpa only [Nat.sub_add_cancel ht'] using hp'
  have hindex := sourceOrigin_continuous_no_duplication_present async reset ho ho' p hpindex hpindex'
  exact ⟨by omega, hindex.2⟩

end Casper.Blocks.SquareTransposer
