import CasperLean.Blocks.WindowDelayModel

/-! Independent timestamp/event specification and the countdown refinement. -/
namespace Casper.WindowDelay

private theorem bool_ext (a b : Bool) (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

def previous (initial : Bool) (input : Nat → Bool) : Nat → Bool
  | 0 => initial
  | t + 1 => input t

def risingEvents (initial : Bool) (input : Nat → Bool) (t : Nat) : Bool :=
  rise (input t) (previous initial input t)

def fallingEvents (initial : Bool) (input : Nat → Bool) (t : Nat) : Bool :=
  fall (input t) (previous initial input t)

/-- The source identity of the most recent event strictly before clock t.
This scans events and stores a timestamp; it does not run a countdown. -/
def latest (events : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if events t then some t else latest events t

/-- Residual from an absolute deadline, independent of counter transitions. -/
def residual (lag : Nat) (last : Option Nat) (t : Nat) : Nat :=
  match last with
  | none => 0
  | some k => (k + lag + 1) - t

/-- Executable isolated sync_delay counter, with the source's load priority. -/
def counter (lag : Nat) (events : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => counterStep lag (events t) (counter lag events t)

theorem residual_decrement (lag t : Nat) (last : Option Nat) :
    residual lag last t - 1 = residual lag last (t+1) := by
  cases last <;> simp only [residual] <;> omega

theorem counter_history (lag : Nat) (events : Nat → Bool) (t : Nat) :
    counter lag events t = residual lag (latest events t) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases he : events t
    · simpa [counter, counterStep, latest, he, ih] using
        residual_decrement lag t (latest events t)
    · simp [counter, counterStep, latest, he, residual]

theorem residual_step (lag : Nat) (events : Nat → Bool) (t : Nat) :
    counterStep lag (events t) (residual lag (latest events t) t) =
      residual lag (latest events (t+1)) (t+1) := by
  rw [← counter_history, ← counter_history]
  rfl

theorem counter_bound (lag : Nat) (events : Nat → Bool) (t : Nat) :
    counter lag events t ≤ lag := by
  induction t with
  | zero => simp [counter]
  | succ t ih => exact counterStep_bound lag _ _ ih

theorem latest_event (events : Nat → Bool) (t k : Nat) :
    latest events t = some k ↔
      k < t ∧ events k = true ∧
      ∀ j, k < j → j < t → events j = false := by
  induction t with
  | zero => simp [latest]
  | succ t ih =>
    cases he : events t
    · have hr : latest events (t+1) = latest events t := by simp [latest, he]
      rw [hr, ih]
      constructor
      · rintro ⟨hkt, hk, hgap⟩
        refine ⟨by omega, hk, ?_⟩
        intro j hkj hjt
        by_cases hj : j < t
        · exact hgap j hkj hj
        · have hjeq : j = t := by omega
          simpa [hjeq] using he
      · rintro ⟨hkt, hk, hgap⟩
        have hkne : k ≠ t := by intro h; subst k; simp [he] at hk
        exact ⟨by omega, hk, fun j hkj hjt => hgap j hkj (by omega)⟩
    · have hr : latest events (t+1) = some t := by simp [latest, he]
      rw [hr]
      simp only [Option.some.injEq]
      constructor
      · intro htk
        subst k
        exact ⟨by omega, he, by intro j hj hjt; omega⟩
      · rintro ⟨hkt, hk, hgap⟩
        by_cases htk : t = k
        · exact htk
        · have hkt' : k < t := by omega
          have hfalse := hgap t hkt' (by omega)
          simp [he] at hfalse

theorem latest_lt (events : Nat → Bool) (t k : Nat)
    (h : latest events t = some k) : k < t :=
  (latest_event events t k).mp h |>.1

/-- Every delivered event retains its exact input-clock identity. The strict
interior excludes a new event on the maturity clock: emission then reload is legal. -/
def Delivered (lag : Nat) (events : Nat → Bool) (origin time : Nat) : Prop :=
  events origin = true ∧ time = origin + lag ∧
    ∀ j, origin < j → j < time → events j = false

/-- Independent event/deadline output. There is no call to counter, counterStep,
stepCircuit or run in this specification. -/
def deadlinePulse (lag : Nat) (events : Nat → Bool) (t : Nat) : Bool :=
  if lag = 0 then events t
  else match latest events t with
    | none => false
    | some k => decide (t = k + lag)

theorem deadline_event_iff (lag : Nat) (events : Nat → Bool) (t : Nat) :
    deadlinePulse lag events t = true ↔ ∃ k, Delivered lag events k t := by
  by_cases hz : lag = 0
  · subst lag
    simp only [deadlinePulse, ↓reduceIte]
    constructor
    · intro h
      exact ⟨t, h, by omega, by intro j hj hjt; omega⟩
    · rintro ⟨k, hk, ht, hgap⟩
      have hkt : k = t := by omega
      simpa [hkt] using hk
  · unfold deadlinePulse
    simp only [hz, ↓reduceIte]
    cases hl : latest events t with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, ht, hgap⟩
      have hkt : k < t := by omega
      have hs := (latest_event events t k).mpr ⟨hkt, hk, hgap⟩
      simp [hl] at hs
    | some k =>
      simp only [decide_eq_true_eq]
      constructor
      · intro ht
        have hs := (latest_event events t k).mp hl
        exact ⟨k, hs.2.1, ht, hs.2.2⟩
      · rintro ⟨j, hj, ht, hgap⟩
        have hjt : j < t := by omega
        have hs := (latest_event events t j).mpr ⟨hjt, hj, hgap⟩
        rw [hl] at hs
        have hkj : k = j := Option.some.inj hs
        simpa [hkj] using ht

theorem timer_matches_history (lag : Nat) (events : Nat → Bool) (t : Nat) :
    timerOutput lag (counter lag events t) (events t) = deadlinePulse lag events t := by
  rw [counter_history]
  by_cases hz : lag = 0
  · simp [timerOutput, deadlinePulse, hz]
  · cases hl : latest events t with
    | none => simp [timerOutput, deadlinePulse, hz, hl, residual]
    | some k =>
      apply bool_ext
      simp only [timerOutput, deadlinePulse, hz, ↓reduceIte, hl, residual,
        beq_iff_eq, decide_eq_true_eq]
      omega

theorem residual_pulse (lag : Nat) (events : Nat → Bool) (t : Nat) :
    timerOutput lag (residual lag (latest events t) t) (events t) =
      deadlinePulse lag events t := by
  rw [← counter_history]
  exact timer_matches_history lag events t

theorem timer_event_iff (lag : Nat) (events : Nat → Bool) (t : Nat) :
    timerOutput lag (counter lag events t) (events t) = true ↔
      ∃ k, Delivered lag events k t := by
  rw [timer_matches_history]
  exact deadline_event_iff lag events t

theorem event_unique_origin (lag : Nat) (events : Nat → Bool) (i j t : Nat)
    (hi : Delivered lag events i t) (hj : Delivered lag events j t) : i = j := by
  have := hi.2.1
  have := hj.2.1
  omega

theorem event_no_duplication (lag : Nat) (events : Nat → Bool) (i t u : Nat)
    (ht : Delivered lag events i t) (hu : Delivered lag events i u) : t = u := by
  have := ht.2.1
  have := hu.2.1
  omega

theorem event_order (lag : Nat) (events : Nat → Bool) (i j t u : Nat)
    (ht : Delivered lag events i t) (hu : Delivered lag events j u)
    (hij : i < j) : t < u := by
  have := ht.2.1
  have := hu.2.1
  omega

theorem event_progress (lag : Nat) (events : Nat → Bool) (origin : Nat)
    (he : events origin = true)
    (hservice : ∀ j, origin < j → j < origin + lag → events j = false) :
    deadlinePulse lag events (origin + lag) = true :=
  (deadline_event_iff lag events (origin + lag)).mpr ⟨origin, he, rfl, hservice⟩

theorem retrigger_cancels (lag : Nat) (events : Nat → Bool) (origin newer : Nat)
    (hnew : events newer = true) (hafter : origin < newer)
    (hbefore : newer < origin + lag) :
    deadlinePulse lag events (origin + lag) = false := by
  cases hp : deadlinePulse lag events (origin + lag)
  · rfl
  · obtain ⟨k, hk, htime, hgap⟩ := (deadline_event_iff lag events (origin + lag)).mp hp
    have hko : k = origin := by omega
    subst k
    have hc := hgap newer hafter hbefore
    simp [hnew] at hc

theorem timer_due_reload (lag : Nat) (h : 0 < lag) :
    timerOutput lag 1 true = true ∧ counterStep lag true 1 = lag := by
  simp [timerOutput, counterStep, show lag ≠ 0 by omega]

theorem deadline_startup (lag : Nat) (events : Nat → Bool) (t : Nat) (h : t < lag) :
    deadlinePulse lag events t = false := by
  cases hp : deadlinePulse lag events t
  · rfl
  · obtain ⟨k, hk, ht, hgap⟩ := (deadline_event_iff lag events t).mp hp
    omega

/-- Input-side service requirement. It is sufficient, satisfiable and used only
by the lossless ideal-delay corollary, never by the arbitrary-history contract. -/
def WellSpaced (lag : Nat) (events : Nat → Bool) : Prop :=
  ∀ i j, events i = true → events j = true → i < j → i + lag ≤ j

theorem spaced_delivery (lag : Nat) (events : Nat → Bool) (h : WellSpaced lag events)
    (k : Nat) : deadlinePulse lag events (k + lag) = events k := by
  apply bool_ext
  constructor
  · intro hp
    obtain ⟨j, hj, ht, hgap⟩ := (deadline_event_iff lag events (k + lag)).mp hp
    have hjk : j = k := by omega
    simpa [hjk] using hj
  · intro hk
    apply event_progress lag events k hk
    intro j hkj hj
    cases he : events j
    · rfl
    · have := h k j hk he hkj
      omega

/-- Output event history: latest delivered polarity and its original input clock.
This is an event log, not the implementation's register or countdown state. -/
def outputEvents (lag : Nat) (rising falling : Nat → Bool) : Nat → Option (Nat × Bool)
  | 0 => none
  | t + 1 =>
    if deadlinePulse lag falling t then some (t - lag, false)
    else if deadlinePulse lag rising t then some (t - lag, true)
    else outputEvents lag rising falling t

def eventValue (event : Option (Nat × Bool)) : Bool :=
  match event with
  | none => false
  | some (_, value) => value

def contractOutput (lag : Nat) (rising falling : Nat → Bool) (t : Nat) : Bool :=
  eventValue (outputEvents lag rising falling t)

theorem contractOutput_zero (lag : Nat) (rising falling : Nat → Bool) :
    contractOutput lag rising falling 0 = false := rfl

theorem contractOutput_succ (lag : Nat) (rising falling : Nat → Bool) (t : Nat) :
    contractOutput lag rising falling (t+1) =
      registerNext (contractOutput lag rising falling t)
        (deadlinePulse lag rising t) (deadlinePulse lag falling t)
        (deadlinePulse lag rising t) := by
  cases hf : deadlinePulse lag falling t <;>
    cases hr : deadlinePulse lag rising t <;>
    simp [contractOutput, outputEvents, hf, hr, registerNext, eventValue]

theorem contractOutput_startup (lag : Nat) (rising falling : Nat → Bool)
    (t : Nat) (h : t ≤ lag) : contractOutput lag rising falling t = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [contractOutput_succ, deadline_startup lag rising t (by omega),
      deadline_startup lag falling t (by omega), ih (by omega)]
    rfl

end Casper.WindowDelay
