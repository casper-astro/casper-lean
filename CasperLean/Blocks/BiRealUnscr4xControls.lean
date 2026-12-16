import Std

/-!
Source-specific clock and enabled-event primitives for bi_real_unscr_4x.
Every state is observed before its clock edge. The counter uses an explicit
reset-dominant primitive interpretation. The long sync delay follows the actual
static sync_delay_en SLX graph: a sync loads even during a stall, and count=1 is
not qualified by enable. Parent l1 supplies that qualification separately.
-/
namespace Casper.BiRealUnscr4x.Controls

universe u

/-- A chain of d ordinary clock registers, initialized to z. -/
def tap {α : Type u} : Nat → α → (Nat → α) → Nat → α
  | 0, _, x, t => x t
  | _ + 1, z, _, 0 => z
  | d + 1, z, x, t + 1 => tap d z x t

/-- Independent clock-indexed specification; no register execution. -/
def tapSpec {α : Type u} (d : Nat) (z : α) (x : Nat → α) (t : Nat) : α :=
  if d ≤ t then x (t - d) else z

theorem tap_correct {α : Type u} (d : Nat) (z : α) (x : Nat → α) (t : Nat) :
    tap d z x t = tapSpec d z x t := by
  induction d generalizing t with
  | zero => simp [tap, tapSpec]
  | succ d ih =>
    cases t with
    | zero => simp [tap, tapSpec]
    | succ t => simpa [tap, tapSpec] using ih t

theorem tap_composition {α : Type u} (a b : Nat) (z : α) (x : Nat → α) (t : Nat) :
    tap b z (fun s => tap a z x s) t = tap (a + b) z x t := by
  simp only [tap_correct, tapSpec]
  by_cases h : a + b ≤ t
  · have hb : b ≤ t := by omega
    have ha : a ≤ t - b := by omega
    have hs : t - b - a = t - (a + b) := by omega
    simp [h, hb, ha, hs]
  · by_cases hb : b ≤ t
    · have ha : ¬ a ≤ t - b := by omega
      simp [h, hb, ha]
    · simp [h, hb]

theorem tap_prefix {α : Type u} (d : Nat) (z : α) (x y : Nat → α) (t : Nat)
    (h : ∀ s, s ≤ t → x s = y s) :
    tap d z x t = tap d z y t := by
  simp only [tap_correct, tapSpec]
  split
  · exact h _ (by omega)
  · rfl

theorem tap_progress {α : Type u} (d t : Nat) (z : α) (x : Nat → α) :
    tap d z x (t + d) = x t := by
  simp [tap_correct, tapSpec]

/-- Source enabled stages, evolved one clock at a time; d=0 is a wire. -/
def holdDelay {α : Type u} (d : Nat) (z : α) (en : Nat → Bool)
    (x : Nat → α) : Nat → α
  | 0 => match d with
    | 0 => x 0
    | _ + 1 => z
  | t + 1 => match d with
    | 0 => x (t + 1)
    | k + 1 =>
        if en t then holdDelay k z en x t else holdDelay (k + 1) z en x t

@[simp] theorem holdDelay_zero {α : Type u} (z : α) (en : Nat → Bool)
    (x : Nat → α) (t : Nat) : holdDelay 0 z en x t = x t := by
  cases t <;> rfl

@[simp] theorem holdDelay_initial {α : Type u} (d : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) : holdDelay (d + 1) z en x 0 = z := rfl

theorem holdDelay_next {α : Type u} (d : Nat) (z : α) (en : Nat → Bool)
    (x : Nat → α) (t : Nat) :
    holdDelay (d + 1) z en x (t + 1) =
      if en t then holdDelay d z en x t else holdDelay (d + 1) z en x t := rfl

/-- Newest-first accepted input times, strictly before the observed clock. -/
def enabledPrefix (en : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if en t then t :: enabledPrefix en t else enabledPrefix en t

/-- Lookup preserves event identity even when two input payloads are equal. -/
def eventAt : List Nat → Nat → Option Nat
  | [], _ => none
  | i :: _, 0 => some i
  | _ :: is, k + 1 => eventAt is k

def eventValue {α : Type u} (z : α) (x : Nat → α) (events : List Nat) (k : Nat) : α :=
  match eventAt events k with
  | none => z
  | some i => x i

/-- Independent newest-enabled-prefix specification of an enabled FIFO. -/
def holdSpec {α : Type u} (d : Nat) (z : α) (en : Nat → Bool)
    (x : Nat → α) (t : Nat) : α :=
  match d with
  | 0 => x t
  | k + 1 => eventValue z x (enabledPrefix en t) k

def holdOrigin (d : Nat) (en : Nat → Bool) (t : Nat) : Option Nat :=
  match d with
  | 0 => some t
  | k + 1 => eventAt (enabledPrefix en t) k

theorem holdDelay_correct {α : Type u} (d : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) (t : Nat) :
    holdDelay d z en x t = holdSpec d z en x t := by
  induction t generalizing d with
  | zero => cases d <;> rfl
  | succ t ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases h : en t with
      | false =>
        simpa [holdDelay, holdSpec, enabledPrefix, h] using ih (d + 1)
      | true =>
        cases d with
        | zero => simp [holdDelay, holdSpec, enabledPrefix, eventValue, eventAt, h]
        | succ d =>
          simpa [holdDelay, holdSpec, enabledPrefix, eventValue, eventAt, h] using ih (d + 1)

theorem holdDelay_stall {α : Type u} (d : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) (t : Nat) (h : en t = false) :
    holdDelay (d + 1) z en x (t + 1) = holdDelay (d + 1) z en x t := by
  simp [holdDelay, h]

theorem holdDelay_advance {α : Type u} (d : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) (t : Nat) (h : en t = true) :
    holdDelay (d + 1) z en x (t + 1) = holdDelay d z en x t := by
  simp [holdDelay, h]

/-- Cascading stages on the same enable is exactly one longer event delay.
This discharges the delay_srl split into one FF and its remaining SRL chain. -/
theorem holdDelay_composition {α : Type u} (a b : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) (t : Nat) :
    holdDelay b z en (fun s => holdDelay a z en x s) t =
      holdDelay (a + b) z en x t := by
  induction t generalizing a b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [holdDelay_initial]
  | succ t ih =>
    cases b with
    | zero => simp
    | succ b =>
      have hAdd : a + (b + 1) = (a + b) + 1 := by omega
      rw [hAdd]
      cases he : en t with
      | false =>
        simpa only [hAdd, holdDelay_next, he, Bool.false_eq_true, ↓reduceIte]
          using ih a (b + 1)
      | true =>
        simpa only [holdDelay_next, he, ↓reduceIte] using ih a b

theorem holdDelay_always {α : Type u} (d : Nat) (z : α)
    (x : Nat → α) (t : Nat) :
    holdDelay d z (fun _ => true) x t = tap d z x t := by
  induction t generalizing d with
  | zero => cases d <;> rfl
  | succ t ih =>
    cases d with
    | zero => rfl
    | succ d => simpa only [holdDelay, tap, ↓reduceIte] using ih d

theorem enabledPrefix_event (en : Nat → Bool) (t i : Nat)
    (h : i ∈ enabledPrefix en t) : i < t ∧ en i = true := by
  induction t with
  | zero => simp [enabledPrefix] at h
  | succ t ih =>
    cases he : en t with
    | false =>
      have hp := ih (by simpa [enabledPrefix, he] using h)
      exact ⟨by omega, hp.2⟩
    | true =>
      have hm : i = t ∨ i ∈ enabledPrefix en t := by
        simpa [enabledPrefix, he] using h
      rcases hm with rfl | hm
      · exact ⟨by omega, he⟩
      · have hp := ih hm
        exact ⟨by omega, hp.2⟩

theorem eventAt_member (events : List Nat) (k i : Nat)
    (h : eventAt events k = some i) : i ∈ events := by
  induction events generalizing k with
  | nil => simp [eventAt] at h
  | cons j js ih =>
    cases k with
    | zero =>
      have hj : j = i := by simpa [eventAt] using h
      simp [hj]
    | succ k =>
      exact List.mem_cons_of_mem j (ih k (by simpa [eventAt] using h))

theorem holdOrigin_is_input (d t i : Nat) (en : Nat → Bool)
    (h : holdOrigin (d + 1) en t = some i) :
    i < t ∧ en i = true := by
  apply enabledPrefix_event en t i
  exact eventAt_member _ d i h

theorem holdDelay_origin_value {α : Type u} (d t i : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α) (h : holdOrigin d en t = some i) :
    holdDelay d z en x t = x i := by
  rw [holdDelay_correct]
  cases d with
  | zero =>
    have ht : t = i := by simpa [holdOrigin] using h
    simp [holdSpec, ht]
  | succ d =>
    have he : eventAt (enabledPrefix en t) d = some i := h
    simp [holdSpec, eventValue, he]

theorem holdDelay_prefix {α : Type u} (d : Nat) (z : α)
    (en₁ en₂ : Nat → Bool) (x y : Nat → α) (t : Nat)
    (he : ∀ s, s < t → en₁ s = en₂ s)
    (hx : ∀ s, s ≤ t → x s = y s) :
    holdDelay d z en₁ x t = holdDelay d z en₂ y t := by
  induction t generalizing d with
  | zero => cases d <;> simp [holdDelay, hx 0 (by omega)]
  | succ t ih =>
    have he' : ∀ s, s < t → en₁ s = en₂ s := fun s hs => he s (by omega)
    have hx' : ∀ s, s ≤ t → x s = y s := fun s hs => hx s (by omega)
    cases d with
    | zero => exact hx (t + 1) (by omega)
    | succ d =>
      simp only [holdDelay, he t (by omega)]
      split
      · exact ih d he' hx'
      · exact ih (d + 1) he' hx'

/-- A finite input-side service interval delivers its first input after d edges. -/
theorem holdDelay_progress {α : Type u} (d t : Nat) (z : α)
    (en : Nat → Bool) (x : Nat → α)
    (he : ∀ s, t ≤ s → s < t + d → en s = true) :
    holdDelay d z en x (t + d) = x t := by
  induction d with
  | zero => simp [holdDelay]
  | succ d ih =>
    have hl : en (t + d) = true := he (t + d) (by omega) (by omega)
    rw [show t + (d + 1) = (t + d) + 1 by omega, holdDelay_advance d z en x (t + d) hl]
    exact ih (fun s hs ht => he s hs (by omega))

structure Control where
  reset : Bool
  enabled : Bool
  deriving DecidableEq, Repr

/-- A reversed finite input prefix, independent of operational state. -/
def controlHistory (reset en : Nat → Bool) : Nat → List Control
  | 0 => []
  | t + 1 => ⟨reset t, en t⟩ :: controlHistory reset en t

theorem history_reverse_prefix (reset en : Nat → Bool) (t : Nat) :
    controlHistory reset en t =
      (List.range t).reverse.map (fun s => (⟨reset s, en s⟩ : Control)) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [controlHistory, List.range_succ, List.reverse_append, ih]

/-- Count enabled inputs strictly after the newest reset in a reversed history. -/
def sinceReset : List Control → Nat
  | [] => 0
  | c :: cs => if c.reset then 0 else if c.enabled then sinceReset cs + 1 else sinceReset cs

def counter (width : Nat) (reset en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0
      else if en t then (counter width reset en t + 1) % 2 ^ width
      else counter width reset en t

def counterSpec (width : Nat) (reset en : Nat → Bool) (t : Nat) : Nat :=
  sinceReset (controlHistory reset en t) % 2 ^ width

theorem counter_correct (width : Nat) (reset en : Nat → Bool) (t : Nat) :
    counter width reset en t = counterSpec width reset en t := by
  induction t with
  | zero => simp [counter, counterSpec, controlHistory, sinceReset]
  | succ t ih =>
    simp only [counter, counterSpec, controlHistory, sinceReset]
    cases hr : reset t <;> cases he : en t <;>
      simp [hr, he, ih, counterSpec, Nat.add_mod]

theorem power_two_positive (width : Nat) : 0 < 2 ^ width := by
  induction width with
  | zero => decide
  | succ width ih => simp only [Nat.pow_succ]; omega

theorem counter_range (width : Nat) (reset en : Nat → Bool) (t : Nat) :
    counter width reset en t < 2 ^ width := by
  rw [counter_correct]
  exact Nat.mod_lt _ (power_two_positive width)

theorem counter_reset_priority (width : Nat) (reset en : Nat → Bool) (t : Nat)
    (h : reset t = true) : counter width reset en (t + 1) = 0 := by
  simp [counter, h]

theorem counter_stall (width : Nat) (reset en : Nat → Bool) (t : Nat)
    (hr : reset t = false) (he : en t = false) :
    counter width reset en (t + 1) = counter width reset en t := by
  simp [counter, hr, he]

theorem counter_increment (width : Nat) (reset en : Nat → Bool) (t : Nat)
    (hr : reset t = false) (he : en t = true) :
    counter width reset en (t + 1) = (counter width reset en t + 1) % 2 ^ width := by
  simp [counter, hr, he]

theorem counter_free_running (width t : Nat) :
    counter width (fun _ => false) (fun _ => true) t = t % 2 ^ width := by
  induction t with
  | zero => simp [counter]
  | succ t ih => simp [counter, ih, Nat.add_mod]

theorem counter_prefix (width t : Nat) (r₁ e₁ r₂ e₂ : Nat → Bool)
    (hr : ∀ s, s < t → r₁ s = r₂ s)
    (he : ∀ s, s < t → e₁ s = e₂ s) :
    counter width r₁ e₁ t = counter width r₂ e₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs => hr s (by omega)) (fun s hs => he s (by omega))
    simp only [counter, hr t (by omega), he t (by omega), ih']

/-- Exact source countdown state: sync load dominates a disabled decrement. -/
def syncState (d : Nat) (sync en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then d
      else if en t then syncState d sync en t - 1
      else syncState d sync en t

/-- Number of enabled edges newer than the most recent sync, or no sync yet. -/
def lastSyncAge : List Control → Option Nat
  | [] => none
  | c :: cs => if c.reset then some 0
      else if c.enabled then (lastSyncAge cs).map (fun n => n + 1)
      else lastSyncAge cs

def syncStateSpec (d : Nat) (sync en : Nat → Bool) (t : Nat) : Nat :=
  match lastSyncAge (controlHistory sync en t) with
  | none => 0
  | some age => d - age

theorem syncState_correct (d : Nat) (sync en : Nat → Bool) (t : Nat) :
    syncState d sync en t = syncStateSpec d sync en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [syncState, syncStateSpec, controlHistory, lastSyncAge]
    cases hs : sync t <;> cases he : en t <;>
      simp [hs, he, ih, syncStateSpec]
    cases ha : lastSyncAge (controlHistory sync en t) <;>
      simp [ha, Nat.sub_sub]

/-- DelayLen=0 bypasses; otherwise the positive-delay output is count=1. -/
def syncCountdown (d : Nat) (sync en : Nat → Bool) (t : Nat) : Bool :=
  if d = 0 then sync t else decide (syncState d sync en t = 1)

def syncCountdownSpec (d : Nat) (sync en : Nat → Bool) (t : Nat) : Bool :=
  if d = 0 then sync t else decide (syncStateSpec d sync en t = 1)

theorem syncCountdown_correct (d : Nat) (sync en : Nat → Bool) (t : Nat) :
    syncCountdown d sync en t = syncCountdownSpec d sync en t := by
  simp [syncCountdown, syncCountdownSpec, syncState_correct]

theorem sync_load_during_stall (d : Nat) (sync en : Nat → Bool) (t : Nat)
    (hs : sync t = true) :
    syncState d sync en (t + 1) = d := by
  simp [syncState, hs]

theorem sync_state_stall (d : Nat) (sync en : Nat → Bool) (t : Nat)
    (hs : sync t = false) (he : en t = false) :
    syncState d sync en (t + 1) = syncState d sync en t := by
  simp [syncState, hs, he]

theorem sync_count_one_holds (d : Nat) (sync en : Nat → Bool) (t : Nat)
    (hd : d ≠ 0) (hs : sync t = false) (he : en t = false)
    (hc : syncState d sync en t = 1) :
    syncCountdown d sync en t = true ∧ syncCountdown d sync en (t + 1) = true := by
  simp [syncCountdown, hd, sync_state_stall d sync en t hs he, hc]

theorem syncCountdown_prefix (d t : Nat) (s₁ e₁ s₂ e₂ : Nat → Bool)
    (hs : ∀ s, s ≤ t → s₁ s = s₂ s)
    (he : ∀ s, s < t → e₁ s = e₂ s) :
    syncCountdown d s₁ e₁ t = syncCountdown d s₂ e₂ t := by
  have stateEq : syncState d s₁ e₁ t = syncState d s₂ e₂ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ih' := ih (fun s h => hs s (by omega)) (fun s h => he s (by omega))
      simp only [syncState, hs t (by omega), he t (by omega), ih']
  simp [syncCountdown, stateEq, hs t (by omega)]

theorem sync_input_service_progress (d t : Nat) (sync en : Nat → Bool)
    (hd : 0 < d)
    (h : lastSyncAge (controlHistory sync en t) = some (d - 1)) :
    syncCountdown d sync en t = true := by
  have he : d - (d - 1) = 1 := by omega
  simp [syncCountdown_correct, syncCountdownSpec, syncStateSpec, h, he, Nat.ne_of_gt hd]

theorem single_sync_state (d t : Nat) :
    syncState d (fun s => decide (s = 0)) (fun _ => true) (t + 1) = d - t := by
  induction t with
  | zero => simp [syncState]
  | succ t ih =>
    rw [syncState]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    omega

theorem single_sync_progress (d : Nat) (hd : 0 < d) :
    syncCountdown d (fun s => decide (s = 0)) (fun _ => true) d = true := by
  have ht : d = (d - 1) + 1 := by omega
  have hv : syncState d (fun s => decide (s = 0)) (fun _ => true) d = 1 := by
    rw [ht, single_sync_state]
    omega
  simp [syncCountdown, Nat.ne_of_gt hd, hv]

/-- Retriggering cancels the first scheduled pulse, then delivers the later one. -/
theorem sync_retrigger_witness :
    syncCountdown 3 (fun t => decide (t = 0 ∨ t = 2)) (fun _ => true) 3 = false ∧
    syncCountdown 3 (fun t => decide (t = 0)) (fun _ => true) 3 = true ∧
    syncCountdown 3 (fun t => decide (t = 0 ∨ t = 2)) (fun _ => true) 5 = true := by
  decide

/-- The static child does not qualify its count-one output by its enable. -/
theorem sync_stall_witness :
    syncCountdown 3 (fun t => decide (t = 0)) (fun t => decide (t ≤ 2)) 3 = true ∧
    syncCountdown 3 (fun t => decide (t = 0)) (fun t => decide (t ≤ 2)) 4 = true := by
  decide

theorem sync_load_priority_witness :
    syncState 4 (fun t => decide (t = 0)) (fun _ => false) 1 = 4 ∧
    counter 3 (fun t => decide (t = 2)) (fun _ => true) 3 = 0 := by
  decide

/-- Reset still clears a nonzero parent counter on an edge with no service. -/
theorem disabled_reset_priority_witness :
    counter 2 (fun t => decide (t = 1)) (fun t => decide (t = 0)) 1 = 1 ∧
    counter 2 (fun t => decide (t = 1)) (fun t => decide (t = 0)) 2 = 0 ∧
    counter 2 (fun t => decide (t = 1)) (fun t => decide (t = 0)) 4 = 0 := by
  decide

/-- Infinite repeated syncs need not produce any positive-delay sync pulse.
This is a counterexample to an unconditional pulse-losslessness assertion. -/
theorem sync_every_clock_cancels (d : Nat) (hd : 1 < d) (en : Nat → Bool) (t : Nat) :
    syncCountdown d (fun _ => true) en t = false := by
  have hn : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  cases t with
  | zero => simp [syncCountdown, hn, syncState]
  | succ t => simp [syncCountdown, hn, syncState, h1]

theorem enabled_delay_distinguishes_stall :
    holdDelay 1 99 (fun t => decide (t = 0)) (fun t => t) 3 = 0 ∧
    tap 1 99 (fun t => t) 3 = 2 := by
  decide

end Casper.BiRealUnscr4x.Controls
