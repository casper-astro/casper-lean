import CasperLean.Blocks.FineDelSubBlk

namespace Casper.Blocks.FineDelSubBlk

/- The independent specification stores event identities and unbounded event
counts. It never calls step, run, combinational, or output. Only the explicitly
defined scalar number operations are shared with the primitive model. -/
def lag {α : Type} (z : α) (f : Nat → α) : Nat → Nat → α
  | 0, t => f t
  | _ + 1, 0 => z
  | n + 1, t + 1 => lag z f n t

def pipeSpec {α : Type} (z : α) (f : Nat → α) (t : Nat) : Pipe3 α :=
  ⟨lag z f 1 t, lag z f 2 t, lag z f 3 t⟩

theorem pipeSpec_push {α : Type} (z : α) (f : Nat → α) (t : Nat) :
    (pipeSpec z f t).push (f t) = pipeSpec z f (t + 1) := rfl

theorem lag_add {α : Type} (z : α) (f : Nat → α) (n t : Nat) :
    lag z f n (t + n) = f t := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [lag, Nat.add_assoc] using ih

theorem lag_before {α : Type} (z : α) (f : Nat → α) (n t : Nat)
    (h : t < n) : lag z f n t = z := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t (by omega)

theorem lag_formula {α : Type} (z : α) (f : Nat → α) (n t : Nat) :
    lag z f n t = if n ≤ t then f (t - n) else z := by
  by_cases h : n ≤ t
  · simp only [ite_eq_left h]
    simpa [Nat.sub_add_cancel h] using lag_add z f n (t - n)
  · simp only [ite_eq_right h]
    exact lag_before z f n t (by omega)

theorem lag_compose {α : Type} (z : α) (f : Nat → α) (m n t : Nat) :
    lag z (lag z f m) n t = lag z f (m + n) t := by
  induction n generalizing t with
  | zero => simp [lag]
  | succ n ih =>
    cases t with
    | zero => simp [lag]
    | succ t => simpa [lag, Nat.add_assoc] using ih t

def lastCapture (i : Nat → Input) : Nat → Option Nat
  | 0 => none
  | t + 1 => if (i t).sync then some t else lastCapture i t

def heldSpec (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  match lastCapture i t with
  | none => 0
  | some k => wrap c.inputBits (i k).theta

def eventsSince (reset enable : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if reset t then [] else if enable t then eventsSince reset enable t ++ [t]
      else eventsSince reset enable t

def countCode (bits : Nat) (reset enable : Nat → Bool) (t : Nat) : Nat :=
  wrap bits (counterStep * (eventsSince reset enable t).length)

def counter1Spec (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  countCode c.counterBits (fun k => (i k).sync) (fun _ => true) t

def product1Spec (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  quantize c (heldSpec c i t) (counter1Spec c i t)

def enable2Spec (c : Config) (i : Nat → Input) (t : Nat) : Bool :=
  decide (lowValue c ≤ lag 0 (product1Spec c i) 3 t)

def reset2Spec (c : Config) (i : Nat → Input) (t : Nat) : Bool :=
  decide (lag 0 (counter1Spec c i) 3 t = 0)

def counter2Spec (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  countCode c.counterBits (reset2Spec c i) (enable2Spec c i) t

def product2Spec (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  quantize c (heldSpec c i t) (counter2Spec c i t)

def publicCode (c : Config) (i : Nat → Input) (t : Nat) : Nat :=
  if lag false (enable2Spec c i) 3 t
  then wrap c.thetaBits (upperValue c + lag 0 (product2Spec c i) 3 t)
  else lag 0 (product1Spec c i) 6 t

def publicSpec (c : Config) (i : Nat → Input) (t : Nat) : Output :=
  ⟨publicCode c i t, c.thetaBits, true, c.thetaBinaryBits⟩

def historyState (c : Config) (i : Nat → Input) (t : Nat) : State :=
  { held := heldSpec c i t
    counter1 := counter1Spec c i t
    counter2 := counter2Spec c i t
    counterDelay := pipeSpec 0 (counter1Spec c i) t
    mult1 := pipeSpec 0 (product1Spec c i) t
    mult2 := pipeSpec 0 (product2Spec c i) t
    selectDelay := pipeSpec false (enable2Spec c i) t
    productDelay := pipeSpec 0 (lag 0 (product1Spec c i) 3) t }

theorem heldSpec_succ (c : Config) (i : Nat → Input) (t : Nat) :
    heldSpec c i (t + 1) = if (i t).sync then wrap c.inputBits (i t).theta else heldSpec c i t := by
  cases h : (i t).sync <;> simp [heldSpec, lastCapture, h]

theorem countCode_succ (bits : Nat) (reset enable : Nat → Bool) (t : Nat) :
    countCode bits reset enable (t + 1) =
      if reset t then 0 else if enable t then bump bits (countCode bits reset enable t)
      else countCode bits reset enable t := by
  cases hr : reset t <;> cases he : enable t <;>
    simp [countCode, eventsSince, hr, he, bump, wrap, counterStep,
      Nat.mul_add, Nat.add_mod]

theorem counter1Spec_succ (c : Config) (i : Nat → Input) (t : Nat) :
    counter1Spec c i (t + 1) = if (i t).sync then 0 else bump c.counterBits (counter1Spec c i t) := by
  simpa [counter1Spec] using countCode_succ c.counterBits (fun k => (i k).sync) (fun _ => true) t

theorem counter2Spec_succ (c : Config) (i : Nat → Input) (t : Nat) :
    counter2Spec c i (t + 1) = if reset2Spec c i t then 0
      else if enable2Spec c i t then bump c.counterBits (counter2Spec c i t) else counter2Spec c i t :=
  countCode_succ c.counterBits (reset2Spec c i) (enable2Spec c i) t

theorem historyState_initial (c : Config) (i : Nat → Input) : historyState c i 0 = initial := by
  simp [historyState, initial, heldSpec, lastCapture, counter1Spec, counter2Spec,
    countCode, eventsSince, wrap, pipeSpec, lag, Pipe3.fill]

theorem historyState_next (c : Config) (i : Nat → Input) (t : Nat) :
    step c (historyState c i t) (i t) = historyState c i (t + 1) := by
  simp only [historyState, step, combinational, heldSpec_succ, counter1Spec_succ,
    counter2Spec_succ, pipeSpec, Pipe3.push, lag, product1Spec, product2Spec,
    enable2Spec, reset2Spec]
  rfl

/- This is the implementation-to-independent-history refinement theorem.
It has no correctness hypotheses, no fairness premise, and no finite bound. -/
theorem run_refines_history (c : Config) (i : Nat → Input) (t : Nat) :
    run c i t = historyState c i t := by
  induction t with
  | zero => exact (historyState_initial c i).symm
  | succ t ih =>
    rw [run, ih]
    exact historyState_next c i t

theorem output_refines_spec (c : Config) (i : Nat → Input) (t : Nat) :
    traceAt c i t = publicSpec c i t := by
  rw [traceAt, run_refines_history]
  simp only [output, combinational, historyState, publicSpec, publicCode, pipeSpec]
  rw [lag_compose]
  rfl

theorem lastCapture_below (i : Nat → Input) (t k : Nat) (h : lastCapture i t = some k) : k < t := by
  induction t with
  | zero => simp [lastCapture] at h
  | succ t ih =>
    cases hs : (i t).sync with
    | false =>
      have hh : lastCapture i t = some k := by simpa [lastCapture, hs] using h
      have := ih hh
      omega
    | true =>
      have hk : t = k := by simpa [lastCapture, hs] using h
      omega

theorem lastCapture_synced (i : Nat → Input) (t k : Nat) (h : lastCapture i t = some k) :
    (i k).sync = true := by
  induction t with
  | zero => simp [lastCapture] at h
  | succ t ih =>
    cases hs : (i t).sync with
    | false => exact ih (by simpa [lastCapture, hs] using h)
    | true =>
      have hk : t = k := by simpa [lastCapture, hs] using h
      simpa [← hk] using hs

theorem lastCapture_no_later (i : Nat → Input) (t k j : Nat)
    (h : lastCapture i t = some k) (hkj : k < j) (hjt : j < t) : (i j).sync = false := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases hs : (i t).sync with
    | false =>
      by_cases hj : j = t
      · simpa [hj] using hs
      · exact ih (by simpa [lastCapture, hs] using h) (by omega)
    | true =>
      have hk : t = k := by simpa [lastCapture, hs] using h
      omega

theorem eventsSince_below (reset enable : Nat → Bool) (t k : Nat)
    (h : k ∈ eventsSince reset enable t) : k < t := by
  induction t with
  | zero => simp [eventsSince] at h
  | succ t ih =>
    cases hr : reset t <;> cases he : enable t <;>
      simp [eventsSince, hr, he] at h
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_self t)
    · rcases h with h | h
      · exact Nat.lt_trans (ih h) (Nat.lt_succ_self t)
      · omega

def LegalEvent (reset enable : Nat → Bool) (t k : Nat) : Prop :=
  k < t ∧ enable k = true ∧ ∀ j, k ≤ j → j < t → reset j = false

theorem legalEvent_extend (reset enable : Nat → Bool) (t k : Nat)
    (h : LegalEvent reset enable t k) (hr : reset t = false) :
    LegalEvent reset enable (t + 1) k := by
  rcases h with ⟨hkt, he, hn⟩
  refine ⟨by omega, he, ?_⟩
  intro j hkj hjt
  by_cases hj : j = t
  · simpa [hj] using hr
  · exact hn j hkj (by omega)

/- Membership names exactly the enabled clock events that survive resets.
Equal data values cannot stand in for the wrong clock or reset epoch. -/
theorem eventsSince_membership (reset enable : Nat → Bool) (t k : Nat) :
    k ∈ eventsSince reset enable t ↔ LegalEvent reset enable t k := by
  induction t with
  | zero => simp [eventsSince, LegalEvent]
  | succ t ih =>
    constructor
    · intro hm
      cases hr : reset t with
      | true => simp [eventsSince, hr] at hm
      | false =>
        cases he : enable t with
        | false =>
          have hold : k ∈ eventsSince reset enable t := by simpa [eventsSince, hr, he] using hm
          exact legalEvent_extend reset enable t k (ih.mp hold) hr
        | true =>
          have hor : k ∈ eventsSince reset enable t ∨ k = t := by simpa [eventsSince, hr, he] using hm
          rcases hor with hold | hk
          · exact legalEvent_extend reset enable t k (ih.mp hold) hr
          · subst k
            refine ⟨by omega, he, ?_⟩
            intro j htj hjt
            have hj : j = t := by omega
            simpa [hj] using hr
    · intro hl
      rcases hl with ⟨hkt, hek, hn⟩
      have hr : reset t = false := hn t (by omega) (by omega)
      by_cases hk : k = t
      · subst k
        simp [eventsSince, hr, hek]
      · have hlt : k < t := by omega
        have hold : k ∈ eventsSince reset enable t :=
          ih.mpr ⟨hlt, hek, fun j hkj hjt => hn j hkj (by omega)⟩
        cases he : enable t <;> simp [eventsSince, hr, he, hold]

theorem eventsSince_nodup (reset enable : Nat → Bool) (t : Nat) :
    (eventsSince reset enable t).Nodup := by
  induction t with
  | zero => simp [eventsSince]
  | succ t ih =>
    cases hr : reset t <;> cases he : enable t <;> simp only [eventsSince, hr, he]
    · exact ih
    · apply List.pairwise_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = t := by simpa using hb
      subst b
      exact Nat.ne_of_lt (eventsSince_below reset enable t a ha)
    · simp
    · simp

theorem eventsSince_strictly_ordered (reset enable : Nat → Bool) (t : Nat) :
    (eventsSince reset enable t).Pairwise (fun a b => a < b) := by
  induction t with
  | zero => simp [eventsSince]
  | succ t ih =>
    cases hr : reset t <;> cases he : enable t <;> simp only [eventsSince, hr, he]
    · exact ih
    · apply List.pairwise_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = t := by simpa using hb
      subst b
      exact eventsSince_below reset enable t a ha
    · simp
    · simp

theorem counter1_count_identity (c : Config) (i : Nat → Input) (t : Nat) :
    (run c i t).counter1 = wrap c.counterBits
      (2 * (eventsSince (fun k => (i k).sync) (fun _ => true) t).length) := by
  rw [run_refines_history]
  rfl

theorem counter2_count_identity (c : Config) (i : Nat → Input) (t : Nat) :
    (run c i t).counter2 = wrap c.counterBits
      (2 * (eventsSince (reset2Spec c i) (enable2Spec c i) t).length) := by
  rw [run_refines_history]
  rfl

theorem held_event_identity (c : Config) (i : Nat → Input) (t k : Nat)
    (h : lastCapture i t = some k) :
    (run c i t).held = wrap c.inputBits (i k).theta ∧ k < t ∧
    (i k).sync = true ∧ ∀ j, k < j → j < t → (i j).sync = false := by
  refine ⟨?_, lastCapture_below i t k h, lastCapture_synced i t k h, ?_⟩
  · rw [run_refines_history]
    simp [historyState, heldSpec, h]
  · intro j hkj hjt
    exact lastCapture_no_later i t k j h hkj hjt

/- Different epoch identifiers remain visible even if theta payloads agree. -/
structure Provenance where
  selectorClock : Nat
  lowProductClock : Nat
  highProductClock : Nat
  lowThetaEvent : Option Nat
  highThetaEvent : Option Nat
  deriving DecidableEq

def provenance (i : Nat → Input) (k : Nat) : Provenance :=
  ⟨k, k, k + 3, lastCapture i k, lastCapture i (k + 3)⟩

theorem settled_timing (c : Config) (i : Nat → Input) (k : Nat) :
    (traceAt c i (k + 6)).code =
      if lowValue c ≤ product1Spec c i k then
        wrap c.thetaBits (upperValue c + product2Spec c i (k + 3))
      else product1Spec c i k := by
  have hs : lag false (enable2Spec c i) 3 (k + 6) = enable2Spec c i (k + 3) := by
    simpa [Nat.add_assoc] using lag_add false (enable2Spec c i) 3 (k + 3)
  have he : enable2Spec c i (k + 3) = decide (lowValue c ≤ product1Spec c i k) := by
    simp [enable2Spec, lag_add]
  have hh : lag 0 (product2Spec c i) 3 (k + 6) = product2Spec c i (k + 3) := by
    simpa [Nat.add_assoc] using lag_add 0 (product2Spec c i) 3 (k + 3)
  have hl : lag 0 (product1Spec c i) 6 (k + 6) = product1Spec c i k := lag_add _ _ _ _
  rw [output_refines_spec]
  simp [publicSpec, publicCode, hs, he, hh, hl]

theorem settled_branch_identity (i : Nat → Input) (k : Nat) :
    (provenance i k).selectorClock = k ∧
    (provenance i k).lowProductClock = k ∧
    (provenance i k).highProductClock = k + 3 ∧
    (provenance i k).lowThetaEvent = lastCapture i k ∧
    (provenance i k).highThetaEvent = lastCapture i (k + 3) := by simp [provenance]

theorem finite_prefix_consistency (c : Config) (i j : Nat → Input) (t : Nat)
    (h : ∀ k, k < t → i k = j k) : run c i t = run c j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun k hk => h k (by omega)), h t (by omega)]

theorem output_causality (c : Config) (i j : Nat → Input) (t : Nat)
    (h : ∀ k, k < t → i k = j k) : traceAt c i t = traceAt c j t := by
  simp only [traceAt, finite_prefix_consistency c i j t h]

theorem delivery_clocks (c : Config) (i : Nat → Input) (n : Nat) :
    (runTrace c i n).map Delivery.clock = List.range n := by
  simp [runTrace, List.map_map, Function.comp_def]

theorem delivery_length (c : Config) (i : Nat → Input) (n : Nat) :
    (runTrace c i n).length = n := by simp [runTrace]

theorem delivery_no_duplicate_clocks (c : Config) (i : Nat → Input) (n : Nat) :
    ((runTrace c i n).map Delivery.clock).Nodup := by
  rw [delivery_clocks]
  exact List.nodup_range

end Casper.Blocks.FineDelSubBlk
