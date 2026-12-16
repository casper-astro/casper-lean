import Std

/-!
The read controller in `casper_library_correlator/xeng_descramble`, pinned at
mlib_devel a56efef5066d816749dc5829c07173ad4dae4bdf, system_456.xml.
The implementation below follows the two free-running counters (SIDs 474,475),
two comparators (471,472), AND/OR/inverter (467--469), and register (470).
`ClockLaws` is the independent equation contract.  The stronger service theorem
identifies every address and every quiet cycle in a complete read epoch without
assuming any output behavior.  Reset is synchronous and does not mask the
combinational output in the reset cycle.
-/

namespace CasperLean.Blocks.XengDescramble.Read

structure Config where
  gap : Nat
  stop : Nat
  addressWidth : Nat
  gapWidth : Nat
  deriving DecidableEq, Repr

structure State where
  element : Nat
  delay : Nat
  done : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨0, 0, false⟩

def counter (width value : Nat) (reset enable : Bool) : Nat :=
  if reset then 0 else if enable then (value + 1) % 2 ^ width else value

def pulse (c : Config) (s : State) : Bool :=
  decide (c.gap ≤ s.delay) && !s.done

def observe (c : Config) (s : State) : Nat × Bool :=
  (s.element, pulse c s)

def step (c : Config) (s : State) (start : Bool) : State :=
  { element := counter c.addressWidth s.element start (pulse c s)
    delay := counter c.gapWidth s.delay (start || decide (c.gap ≤ s.delay)) true
    done := if start then false else if c.stop ≤ s.element then true else s.done }

def advance (c : Config) (s : State) : Nat → State
  | 0 => s
  | n + 1 => step c (advance c s n) false

def run (c : Config) (starts : Nat → Bool) : Nat → State
  | 0 => initial
  | n + 1 => step c (run c starts n) (starts n)

/-- Independent scalar laws, with no call to `step`, `counter`, or `pulse`. -/
structure ClockLaws (c : Config) (s : State) (start : Bool)
    (next : State) (output : Nat × Bool) : Prop where
  address : output.1 = s.element
  valid : output.2 = true ↔ c.gap ≤ s.delay ∧ s.done = false
  element : next.element =
    if start then 0
    else if c.gap ≤ s.delay ∧ s.done = false then
      (s.element + 1) % 2 ^ c.addressWidth else s.element
  delay : next.delay =
    if start = true ∨ c.gap ≤ s.delay then 0
    else (s.delay + 1) % 2 ^ c.gapWidth
  done : next.done =
    if start then false else if c.stop ≤ s.element then true else s.done

theorem pulse_true_iff (c : Config) (s : State) :
    pulse c s = true ↔ c.gap ≤ s.delay ∧ s.done = false := by
  simp [pulse]

theorem clock_laws (c : Config) (s : State) (start : Bool) :
    ClockLaws c s start (step c s start) (observe c s) := by
  constructor
  · rfl
  · exact pulse_true_iff c s
  · simp [step, counter, pulse]
  · simp [step, counter]
  · rfl

theorem state_ext (a b : State) (he : a.element = b.element)
    (hd : a.delay = b.delay) (hq : a.done = b.done) : a = b := by
  cases a
  cases b
  simp_all

/-- The equation contract determines a unique successor and public output. -/
theorem clock_laws_unique (c : Config) (s : State) (start : Bool)
    (next : State) (output : Nat × Bool)
    (h : ClockLaws c s start next output) :
    next = step c s start ∧ output = observe c s := by
  have hc := clock_laws c s start
  constructor
  · exact state_ext _ _ (h.element.trans hc.element.symm)
      (h.delay.trans hc.delay.symm) (h.done.trans hc.done.symm)
  · apply Prod.ext
    · exact h.address
    · have heq : (output.2 = true) ↔ ((observe c s).2 = true) :=
        h.valid.trans hc.valid.symm
      cases hv : output.2 <;> cases hp : (observe c s).2 <;> simp_all

def TraceLaws (c : Config) (starts : Nat → Bool)
    (states : Nat → State) (outputs : Nat → Nat × Bool) : Prop :=
  states 0 = initial ∧
    ∀ t, ClockLaws c (states t) (starts t) (states (t + 1)) (outputs t)

theorem arbitrary_history_contract (c : Config) (starts : Nat → Bool) :
    TraceLaws c starts (run c starts) (fun t => observe c (run c starts t)) := by
  constructor
  · rfl
  · intro t
    exact clock_laws c (run c starts t) (starts t)

theorem trace_unique (c : Config) (starts : Nat → Bool)
    (states : Nat → State) (outputs : Nat → Nat × Bool)
    (h : TraceLaws c starts states outputs) :
    (∀ t, states t = run c starts t) ∧
    (∀ t, outputs t = observe c (run c starts t)) := by
  have hs : ∀ t, states t = run c starts t := by
    intro t
    induction t with
    | zero => exact h.1
    | succ t ih =>
      have hx := (clock_laws_unique c (states t) (starts t)
        (states (t + 1)) (outputs t) (h.2 t)).1
      simpa [run, ih] using hx
  constructor
  · exact hs
  · intro t
    have hx := (clock_laws_unique c (states t) (starts t)
      (states (t + 1)) (outputs t) (h.2 t)).2
    simpa [hs t] using hx

theorem reset_priority (c : Config) (s : State) :
    step c s true = initial := by
  simp [step, counter, initial]

theorem advance_add (c : Config) (s : State) (a b : Nat) :
    advance c s (a + b) = advance c (advance c s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [advance, ih]

theorem run_no_restart_segment (c : Config) (starts : Nat → Bool) (base : Nat) :
    ∀ n, (∀ j, j < n → starts (base + j) = false) →
      run c starts (base + n) = advance c (run c starts base) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hprefix : ∀ j, j < n → starts (base + j) = false := by
      intro j hj
      exact h j (by omega)
    simp [run, advance, ih hprefix, h n (by omega)]

theorem restart_epoch (c : Config) (starts : Nat → Bool) (base n : Nat)
    (hstart : starts base = true)
    (hquiet : ∀ j, j < n → starts (base + 1 + j) = false) :
    run c starts (base + 1 + n) = advance c initial n := by
  rw [run_no_restart_segment c starts (base + 1) n hquiet]
  simp [run, hstart, reset_priority]

private theorem power_two_positive (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

def Bounded (c : Config) (s : State) : Prop :=
  s.element < 2 ^ c.addressWidth ∧ s.delay < 2 ^ c.gapWidth

theorem initial_bounded (c : Config) : Bounded c initial := by
  exact ⟨power_two_positive _, power_two_positive _⟩

theorem step_bounded (c : Config) (s : State) (start : Bool)
    (h : Bounded c s) : Bounded c (step c s start) := by
  constructor
  · simp only [step, counter]
    split
    · exact power_two_positive _
    · split
      · exact Nat.mod_lt _ (power_two_positive _)
      · exact h.1
  · simp only [step, counter]
    split
    · exact power_two_positive _
    · exact Nat.mod_lt _ (power_two_positive _)

theorem run_bounded (c : Config) (starts : Nat → Bool) (t : Nat) :
    Bounded c (run c starts t) := by
  induction t with
  | zero => exact initial_bounded c
  | succ t ih => exact step_bounded c _ _ ih

/-- Exact state during a quiet interval before the next address service. -/
theorem advance_quiet (c : Config) (e : Nat) (he : e < c.stop)
    (hg : c.gap < 2 ^ c.gapWidth) :
    ∀ k, k ≤ c.gap →
      advance c ⟨e, 0, false⟩ k = ⟨e, k, false⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkg : k < c.gap := by omega
    have hkm : k + 1 < 2 ^ c.gapWidth := by omega
    rw [advance, ih (by omega)]
    simp [step, counter, pulse, Nat.not_le_of_gt hkg,
      Nat.not_le_of_gt he, Nat.mod_eq_of_lt hkm]

theorem advance_period (c : Config) (e : Nat) (he : e < c.stop)
    (hg : c.gap < 2 ^ c.gapWidth)
    (hm : e + 1 < 2 ^ c.addressWidth) :
    advance c ⟨e, 0, false⟩ (c.gap + 1) = ⟨e + 1, 0, false⟩ := by
  rw [advance, advance_quiet c e he hg c.gap (Nat.le_refl _)]
  simp [step, counter, pulse, Nat.not_le_of_gt he, Nat.mod_eq_of_lt hm]

/-- The mask's branch-dependent terminal comparison and representable widths. -/
structure ServiceConfig (c : Config) (words : Nat) : Prop where
  positive : 0 < words
  stop : c.stop = if c.gap = 0 then words - 1 else words
  address : words ≤ 2 ^ c.addressWidth
  sparseAddress : c.gap ≠ 0 → words < 2 ^ c.addressWidth
  delay : c.gap < 2 ^ c.gapWidth

theorem epoch_state (c : Config) (words : Nat) (h : ServiceConfig c words) :
    ∀ i, i < words →
      advance c initial (i * (c.gap + 1)) = ⟨i, 0, false⟩ := by
  intro i
  induction i with
  | zero => intro _; simp [initial, advance]
  | succ i ih =>
    intro hi
    have hip : i < words := by omega
    have he : i < c.stop := by
      rw [h.stop]
      split <;> omega
    have hm : i + 1 < 2 ^ c.addressWidth := by
      have hx := h.address
      omega
    rw [Nat.succ_mul, advance_add, ih hip]
    exact advance_period c i he h.delay hm

/-- All phases, not just valid cycles: the address is held throughout each slot. -/
theorem phase_state (c : Config) (words : Nat) (h : ServiceConfig c words)
    (i r : Nat) (hi : i < words) (hr : r ≤ c.gap) :
    advance c initial (i * (c.gap + 1) + r) = ⟨i, r, false⟩ := by
  by_cases hg : c.gap = 0
  · have hz : r = 0 := by omega
    subst r
    simpa using epoch_state c words h i hi
  · rw [advance_add, epoch_state c words h i hi]
    have he : i < c.stop := by simpa [h.stop, hg] using hi
    exact advance_quiet c i he h.delay r hr

/-- Exact bounded delivery, with source address identity independent of payload. -/
theorem service_phase (c : Config) (words : Nat) (h : ServiceConfig c words)
    (i r : Nat) (hi : i < words) (hr : r ≤ c.gap) :
    observe c (advance c initial (i * (c.gap + 1) + r)) =
      (i, decide (r = c.gap)) := by
  rw [phase_state c words h i r hi hr]
  have hc : c.gap ≤ r ↔ r = c.gap := by omega
  simp [observe, pulse, hc]

theorem service_delivery (c : Config) (words : Nat) (h : ServiceConfig c words)
    (i : Nat) (hi : i < words) :
    observe c (advance c initial (i * (c.gap + 1) + c.gap)) = (i, true) := by
  simpa using service_phase c words h i c.gap hi (Nat.le_refl _)

theorem service_times_strict (c : Config) (i j : Nat) (hij : i < j) :
    i * (c.gap + 1) + c.gap < j * (c.gap + 1) + c.gap := by
  have hm := Nat.mul_lt_mul_of_pos_right hij (show 0 < c.gap + 1 by omega)
  omega

theorem completed_state (c : Config) (words : Nat) (h : ServiceConfig c words) :
    advance c initial (words * (c.gap + 1)) =
      ⟨words % 2 ^ c.addressWidth, 0, decide (c.gap = 0)⟩ := by
  cases words with
  | zero => have hx := h.positive; omega
  | succ n =>
    have ht : (n + 1) * (c.gap + 1) = (n * (c.gap + 1) + c.gap) + 1 := by
      rw [Nat.succ_mul]
      omega
    rw [ht, advance, phase_state c (n + 1) h n c.gap (by omega) (Nat.le_refl _)]
    have hc : c.stop ≤ n ↔ c.gap = 0 := by
      rw [h.stop]
      by_cases hg : c.gap = 0 <;> simp [hg]
    simp [step, counter, pulse, hc]

theorem completion_invalid (c : Config) (words : Nat) (h : ServiceConfig c words) :
    (observe c (advance c initial (words * (c.gap + 1)))).2 = false := by
  rw [completed_state c words h]
  by_cases hg : c.gap = 0
  · simp [observe, pulse, hg]
  · have hp : 0 < c.gap := by omega
    simp [observe, pulse, hg, Nat.not_le_of_gt hp]

theorem completed_done (c : Config) (words : Nat) (h : ServiceConfig c words) :
    (advance c initial (words * (c.gap + 1) + 1)).done = true := by
  rw [advance, completed_state c words h]
  by_cases hg : c.gap = 0
  · simp [step, hg]
  · have hm : words % 2 ^ c.addressWidth = words :=
      Nat.mod_eq_of_lt (h.sparseAddress hg)
    simp [step, hg, hm, h.stop]

theorem done_persistent (c : Config) (s : State) (h : s.done = true) (n : Nat) :
    (advance c s n).done = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp [advance, step, ih]

/-- No extra output is produced after the advertised finite word train. -/
theorem service_halts (c : Config) (words : Nat) (h : ServiceConfig c words) :
    (observe c (advance c initial (words * (c.gap + 1)))).2 = false ∧
    ∀ n, (observe c (advance c initial (words * (c.gap + 1) + 1 + n))).2 = false := by
  constructor
  · exact completion_invalid c words h
  · intro n
    rw [advance_add]
    have hd := done_persistent c _ (completed_done c words h) n
    simp [observe, pulse, hd]

/-- A restart followed by sufficient input-side service delivers the named word. -/
theorem restart_delivery (c : Config) (words : Nat) (h : ServiceConfig c words)
    (starts : Nat → Bool) (base i : Nat) (hi : i < words)
    (hstart : starts base = true)
    (hquiet : ∀ j, j < i * (c.gap + 1) + c.gap →
      starts (base + 1 + j) = false) :
    observe c (run c starts (base + 1 + (i * (c.gap + 1) + c.gap))) =
      (i, true) := by
  rw [restart_epoch c starts base _ hstart hquiet]
  exact service_delivery c words h i hi

/-- The source initializes the done register low: an explicit start is not needed. -/
theorem startup_dense (c : Config) (hg : c.gap = 0) :
    observe c initial = (0, true) := by
  simp [observe, pulse, initial, hg]

theorem startup_sparse (c : Config) (hg : 0 < c.gap) :
    observe c initial = (0, false) := by
  simp [observe, pulse, initial, Nat.not_le_of_gt hg]

/-- The only transient terminal state has a cleared delay counter in a sparse
schedule. This strengthens the address bound enough to exclude terminal reads. -/
def ServiceInvariant (c : Config) (words : Nat) (s : State) : Prop :=
  s.element ≤ words ∧
  (s.element = words → s.done = true ∨ (c.gap ≠ 0 ∧ s.delay = 0))

theorem initial_service_invariant (c : Config) (words : Nat)
    (h : ServiceConfig c words) : ServiceInvariant c words initial := by
  constructor
  · exact Nat.zero_le _
  · intro he
    have hp := h.positive
    simp only [initial] at he
    omega

theorem valid_address_lt (c : Config) (words : Nat) (s : State)
    (h : ServiceInvariant c words s) (hp : pulse c s = true) :
    s.element < words := by
  by_cases he : s.element < words
  · exact he
  · have heq : s.element = words := by have hb := h.1; omega
    have hv := (pulse_true_iff c s).mp hp
    rcases h.2 heq with hd | ⟨hg, hd⟩
    · simp_all
    · have hz : c.gap = 0 := by omega
      exact False.elim (hg hz)

theorem step_service_invariant (c : Config) (words : Nat)
    (hc : ServiceConfig c words) (s : State) (start : Bool)
    (h : ServiceInvariant c words s) :
    ServiceInvariant c words (step c s start) := by
  cases start with
  | true => simpa [reset_priority] using initial_service_invariant c words hc
  | false =>
    cases hp : pulse c s with
    | false =>
      have he : (step c s false).element = s.element := by
        simp [step, counter, hp]
      constructor
      · rw [he]
        exact h.1
      · intro hn
        left
        have heq : s.element = words := he.symm.trans hn
        have hs : c.stop ≤ s.element := by
          rw [hc.stop, heq]
          split <;> omega
        simp [step, hs]
    | true =>
      have hlt := valid_address_lt c words s h hp
      have he : (step c s false).element =
          (s.element + 1) % 2 ^ c.addressWidth := by
        simp [step, counter, hp]
      have hm := Nat.mod_le (s.element + 1) (2 ^ c.addressWidth)
      constructor
      · rw [he]
        omega
      · intro hn
        have hlast : s.element + 1 = words := by rw [he] at hn; omega
        by_cases hg : c.gap = 0
        · left
          have hs : c.stop ≤ s.element := by
            rw [hc.stop, ite_eq_left hg]
            omega
          simp [step, hs]
        · right
          constructor
          · exact hg
          · have ht := ((pulse_true_iff c s).mp hp).1
            simp [step, counter, ht]

theorem run_service_invariant (c : Config) (words : Nat)
    (h : ServiceConfig c words) (starts : Nat → Bool) (t : Nat) :
    ServiceInvariant c words (run c starts t) := by
  induction t with
  | zero => exact initial_service_invariant c words h
  | succ t ih => exact step_service_invariant c words h _ _ ih

/-- Arbitrary restart histories never place the RAM read address above `words`. -/
theorem run_address_le (c : Config) (words : Nat) (h : ServiceConfig c words)
    (starts : Nat → Bool) (t : Nat) : (run c starts t).element ≤ words :=
  (run_service_invariant c words h starts t).1

/-- Every asserted read enable identifies a member of the advertised word range. -/
theorem run_valid_address_lt (c : Config) (words : Nat) (h : ServiceConfig c words)
    (starts : Nat → Bool) (t : Nat) (hp : pulse c (run c starts t) = true) :
    (run c starts t).element < words :=
  valid_address_lt c words _ (run_service_invariant c words h starts t) hp

end CasperLean.Blocks.XengDescramble.Read
