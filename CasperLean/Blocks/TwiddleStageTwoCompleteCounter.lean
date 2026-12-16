import Std

/-!
# Stage-two twiddle counter and phase

This module gives the represented counter primitive an executable transition
system and an independent last-reset-suffix specification.  Its controls are
the signals at the counter's input pins; the parent circuit supplies the
BRAM-delayed sync and optional enable.  `counter ... t` is sampled before tick
`t`, hence a reset at tick `t` affects sample `t + 1`.

The pinned parent sets `n_bits = FFTSize - 1`, reset on, and enable according to
`async`; it leaves Counter initialization/priority and Slice parameters to the
vendor library.  Initial zero, reset priority, and MSB selection below are
explicit semantics of the represented primitive, not a vendor-execution claim.
-/

namespace Casper.TwiddleStage2

universe u

/-- A counter-input event: reset first, enable second. -/
abbrev CounterEvent := Bool × Bool

/-- Reset has priority over enable. The disabled transition preserves state. -/
def counterStep (width state : Nat) (event : CounterEvent) : Nat :=
  if event.1 then 0
  else if event.2 then (state + 1) % (2 ^ width)
  else state

/-- The actual state transition interpreter, starting at zero. -/
def counter (width : Nat) (sync enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => counterStep width (counter width sync enable t) (sync t, enable t)

/-- The same primitive evaluated on an explicit finite event list. -/
def runCounter (width : Nat) (events : List CounterEvent) : Nat :=
  events.foldl (counterStep width) 0

/-- Finite history contains precisely the events at indices less than `t`. -/
def counterHistory (sync enable : Nat → Bool) : Nat → List CounterEvent
  | 0 => []
  | t + 1 => counterHistory sync enable t ++ [(sync t, enable t)]

/-- Independent extraction: scan backward to the latest reset and discard it
and everything earlier, then restore chronological order. -/
def activeSuffix (events : List CounterEvent) : List CounterEvent :=
  (events.reverse.takeWhile (fun event => !event.1)).reverse

/-- Independent public specification: count enabled events strictly after the
last reset, or throughout the history if no reset occurred. -/
def counterSpec (width : Nat) (events : List CounterEvent) : Nat :=
  (activeSuffix events).countP Prod.snd % (2 ^ width)

/-- A small list induction principle with the chronological extension at the
right end. It has no counter-specific hypotheses. -/
theorem counter_snoc_induction {α : Type u} {P : List α → Prop}
    (hnil : P [])
    (hsnoc : ∀ events event, P events → P (events ++ [event]))
    (events : List α) : P events := by
  have hrev : ∀ xs : List α, P xs.reverse := by
    intro xs
    induction xs with
    | nil => simpa using hnil
    | cons x xs ih => simpa using hsnoc xs.reverse x ih
  simpa using hrev events.reverse

@[simp] theorem activeSuffix_nil : activeSuffix [] = [] := rfl

@[simp] theorem activeSuffix_reset (events : List CounterEvent) (enable : Bool) :
    activeSuffix (events ++ [(true, enable)]) = [] := by
  simp [activeSuffix]

@[simp] theorem activeSuffix_continue (events : List CounterEvent) (enable : Bool) :
    activeSuffix (events ++ [(false, enable)]) =
      activeSuffix events ++ [(false, enable)] := by
  simp [activeSuffix]

theorem activeSuffix_of_no_reset (events : List CounterEvent)
    (hreset : ∀ event ∈ events, event.1 = false) :
    activeSuffix events = events := by
  have hreverse : ∀ event ∈ events.reverse, (!event.1) = true := by
    intro event hevent
    have hmem : event ∈ events := by simpa using hevent
    simp [hreset event hmem]
  have htake : events.reverse.takeWhile (fun event => !event.1) = events.reverse := by
    simpa using
      (List.takeWhile_append_of_pos (l₁ := events.reverse) (l₂ := []) hreverse)
  simp [activeSuffix, htake]

/-- The reset event is excluded even when it is simultaneously enabled; all
events before it are irrelevant when no later reset occurs. -/
theorem activeSuffix_after_last_reset (before after : List CounterEvent)
    (enable : Bool) (hreset : ∀ event ∈ after, event.1 = false) :
    activeSuffix (before ++ [(true, enable)] ++ after) = after := by
  have hreverse : ∀ event ∈ after.reverse, (!event.1) = true := by
    intro event hevent
    have hmem : event ∈ after := by simpa using hevent
    simp [hreset event hmem]
  simp [activeSuffix, List.takeWhile_append_of_pos hreverse]

theorem runCounter_snoc (width : Nat) (events : List CounterEvent)
    (event : CounterEvent) :
    runCounter width (events ++ [event]) =
      counterStep width (runCounter width events) event := by
  simp [runCounter]

/-- Every finite execution agrees with the independently extracted suffix.
No behavioral assumption is imposed on reset or enable. -/
theorem runCounter_eq_spec (width : Nat) (events : List CounterEvent) :
    runCounter width events = counterSpec width events := by
  apply counter_snoc_induction (P := fun xs => runCounter width xs = counterSpec width xs)
  · simp [runCounter, counterSpec]
  · intro xs event ih
    rw [runCounter_snoc, ih]
    rcases event with ⟨reset, enable⟩
    cases reset <;> cases enable <;>
      simp [counterStep, counterSpec, Nat.add_mod]

theorem counter_eq_run (width : Nat) (sync enable : Nat → Bool) (t : Nat) :
    counter width sync enable t = runCounter width (counterHistory sync enable t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [counter, counterHistory, runCounter_snoc, ih]

/-- The principal unbounded-history refinement theorem. The arbitrary natural
`t` ranges over all finite prefixes of any total legal control history. -/
theorem counter_eq_spec (width : Nat) (sync enable : Nat → Bool) (t : Nat) :
    counter width sync enable t = counterSpec width (counterHistory sync enable t) := by
  rw [counter_eq_run, runCounter_eq_spec]

theorem counter_after_last_reset (width : Nat) (before after : List CounterEvent)
    (enable : Bool) (hreset : ∀ event ∈ after, event.1 = false) :
    runCounter width (before ++ [(true, enable)] ++ after) =
      after.countP Prod.snd % (2 ^ width) := by
  rw [runCounter_eq_spec]
  simp only [counterSpec, activeSuffix_after_last_reset before after enable hreset]

theorem counter_no_reset_count (width : Nat) (events : List CounterEvent)
    (hreset : ∀ event ∈ events, event.1 = false) :
    runCounter width events = events.countP Prod.snd % (2 ^ width) := by
  rw [runCounter_eq_spec]
  simp only [counterSpec, activeSuffix_of_no_reset events hreset]

theorem counter_modulus_pos (width : Nat) : 0 < 2 ^ width := by
  exact Nat.pow_pos (by decide)

theorem counter_bounded (width : Nat) (sync enable : Nat → Bool) (t : Nat) :
    counter width sync enable t < 2 ^ width := by
  rw [counter_eq_spec]
  exact Nat.mod_lt _ (counter_modulus_pos width)

@[simp] theorem counter_initial (width : Nat) (sync enable : Nat → Bool) :
    counter width sync enable 0 = 0 := rfl

theorem counter_reset (width : Nat) (sync enable : Nat → Bool) (t : Nat)
    (hreset : sync t = true) :
    counter width sync enable (t + 1) = 0 := by
  simp [counter, counterStep, hreset]

theorem counter_advance (width : Nat) (sync enable : Nat → Bool) (t : Nat)
    (hreset : sync t = false) (henable : enable t = true) :
    counter width sync enable (t + 1) =
      (counter width sync enable t + 1) % (2 ^ width) := by
  simp [counter, counterStep, hreset, henable]

theorem counter_hold (width : Nat) (sync enable : Nat → Bool) (t : Nat)
    (hreset : sync t = false) (henable : enable t = false) :
    counter width sync enable (t + 1) = counter width sync enable t := by
  simp [counter, counterStep, hreset, henable]

/-- Sync resets a disabled counter as well. -/
theorem counter_reset_disabled (width : Nat) (sync enable : Nat → Bool) (t : Nat)
    (hreset : sync t = true) (_henable : enable t = false) :
    counter width sync enable (t + 1) = 0 :=
  counter_reset width sync enable t hreset

theorem counter_wrap (width : Nat) (sync enable : Nat → Bool) (t : Nat)
    (hreset : sync t = false) (henable : enable t = true)
    (hlast : counter width sync enable t = 2 ^ width - 1) :
    counter width sync enable (t + 1) = 0 := by
  rw [counter_advance width sync enable t hreset henable, hlast]
  have hpositive := counter_modulus_pos width
  have hadd : 2 ^ width - 1 + 1 = 2 ^ width := by omega
  simp [hadd]

theorem counter_zero_width (sync enable : Nat → Bool) (t : Nat) :
    counter 0 sync enable t = 0 := by
  have h := counter_bounded 0 sync enable t
  simp only [Nat.pow_zero] at h
  omega

theorem counterHistory_length (sync enable : Nat → Bool) (t : Nat) :
    (counterHistory sync enable t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [counterHistory, ih]

/-- Extending a finite event history does not change the already observed
prefix; in particular no future reset can retroactively change its result. -/
theorem runCounter_prefix_consistency (width : Nat)
    (prefixEvents extension : List CounterEvent) :
    runCounter width ((prefixEvents ++ extension).take prefixEvents.length) =
      runCounter width prefixEvents := by
  simp

/-- Executions with the same input prefix have identical sampled states. -/
theorem counter_prefix_consistency (width : Nat)
    (sync₁ enable₁ sync₂ enable₂ : Nat → Bool) (t : Nat) :
    (∀ i, i < t → sync₁ i = sync₂ i) →
    (∀ i, i < t → enable₁ i = enable₂ i) →
    counter width sync₁ enable₁ t = counter width sync₂ enable₂ t := by
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
      intro hs he
      have hs' : ∀ i, i < t → sync₁ i = sync₂ i := by
        intro i hi
        exact hs i (by omega)
      have he' : ∀ i, i < t → enable₁ i = enable₂ i := by
        intro i hi
        exact he i (by omega)
      rw [counter, counter, ih hs' he', hs t (by omega), he t (by omega)]

theorem counter_free_running (width t : Nat) :
    counter width (fun _ => false) (fun _ => true) t = t % (2 ^ width) := by
  induction t with
  | zero => simp [counter]
  | succ t ih => simp [counter, counterStep, ih, Nat.add_mod]

theorem counter_always_stalled (width t : Nat) :
    counter width (fun _ => false) (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [counter, counterStep, ih]

/-- Explicit modeled one-bit MSB Slice. Parent source leaves the vendor Slice
configuration unspecified, so this definition names that correspondence bound. -/
def selector (width state : Nat) : Bool :=
  decide (2 ^ (width - 1) ≤ state)

theorem selector_true_iff (width state : Nat) :
    selector width state = true ↔ 2 ^ (width - 1) ≤ state := by
  simp [selector]

theorem selector_false_iff (width state : Nat) :
    selector width state = false ↔ state < 2 ^ (width - 1) := by
  simp [selector]

/-- Selector seen by input event `k` after the BRAM pre-delay. Controls passed
here are already the signals at the counter pins. -/
def inputPhase (width bram : Nat) (sync enable : Nat → Bool) (k : Nat) : Bool :=
  selector width (counter width sync enable (k + bram))

theorem inputPhase_eq_spec (width bram : Nat) (sync enable : Nat → Bool) (k : Nat) :
    inputPhase width bram sync enable k =
      decide (2 ^ (width - 1) ≤
        counterSpec width (counterHistory sync enable (k + bram))) := by
  simp only [inputPhase, selector, counter_eq_spec]

theorem free_running_phase (width bram k : Nat) :
    inputPhase width bram (fun _ => false) (fun _ => true) k =
      decide (2 ^ (width - 1) ≤ (k + bram) % (2 ^ width)) := by
  simp [inputPhase, selector, counter_free_running]

/-! Distinguishing finite witnesses are kernel-reduced, not native oracles. -/

theorem reset_while_disabled_witness :
    counter 2 (fun t => decide (t = 1)) (fun t => decide (t = 0)) 1 = 1 ∧
    counter 2 (fun t => decide (t = 1)) (fun t => decide (t = 0)) 2 = 0 := by
  decide

theorem reset_changes_next_sample_witness :
    counter 2 (fun t => decide (t = 1)) (fun _ => true) 1 = 1 ∧
    counter 2 (fun t => decide (t = 1)) (fun _ => true) 2 = 0 ∧
    counter 2 (fun t => decide (t = 1)) (fun _ => true) 3 = 1 := by
  decide

theorem wrap_witness :
    counter 2 (fun _ => false) (fun _ => true) 3 = 3 ∧
    counter 2 (fun _ => false) (fun _ => true) 4 = 0 := by
  decide

theorem stall_witness :
    counter 2 (fun _ => false) (fun t => decide (t = 0)) 1 = 1 ∧
    counter 2 (fun _ => false) (fun t => decide (t = 0)) 4 = 1 := by
  decide

theorem selector_half_cycle_witness :
    inputPhase 2 0 (fun _ => false) (fun _ => true) 1 = false ∧
    inputPhase 2 0 (fun _ => false) (fun _ => true) 2 = true ∧
    inputPhase 2 0 (fun _ => false) (fun _ => true) 4 = false := by
  decide

end Casper.TwiddleStage2
