import CasperLean.Blocks.WindowDelayContract

namespace Casper.WindowDelay

/-- Two short windows distinguish retriggerable timers from a shift register. -/
def twoWindows (t : Nat) : Bool := decide (t = 0 ∨ t = 2)

/-- Constant high after a low prehistory is productive for every parameter. -/
theorem constant_high_spacing (lag : Nat) :
    WellSpaced lag (risingEvents false (fun _ => true)) ∧
    WellSpaced lag (fallingEvents false (fun _ => true)) := by
  constructor
  · intro i j hi hj hij
    have hi0 : i = 0 := by
      cases i <;> simp_all [risingEvents, previous, rise]
    have hj0 : j = 0 := by
      cases j <;> simp_all [risingEvents, previous, rise]
    omega
  · intro i j hi hj hij
    simp [fallingEvents, fall] at hi

theorem productive_step (lag k : Nat) :
    (run lag false false (fun _ => true) (k + lag + 1)).q = true := by
  have h := constant_high_spacing lag
  exact ideal_delay lag (fun _ => true) h.1 h.2 k

theorem productive_startup (lag : Nat) (t : Nat) (h : t ≤ lag) :
    (run lag false false (fun _ => true) t).q = false :=
  output_startup lag false false (fun _ => true) t h

/-- A meaningful clock boundary in every positive child-delay class. -/
theorem isolated_rise_delivery (lag : Nat) :
    deadlinePulse lag (risingEvents false (fun _ => true)) lag = true := by
  have h := (constant_high_spacing lag).1
  simpa [risingEvents, previous, rise] using
    spaced_delivery lag (risingEvents false (fun _ => true)) h 0

theorem delay_one_bypass (input : Nat → Bool) (k : Nat) :
    (run 0 false false input (k+1)).q = input k := by
  simpa using ideal_delay_small 0 input (by omega) k

theorem delay_two_boundary (input : Nat → Bool) (k : Nat) :
    (run 1 false false input (k+2)).q = input k := by
  simpa [Nat.add_assoc] using ideal_delay_small 1 input (by omega) k

theorem delay_three_boundary (input : Nat → Bool) (k : Nat) :
    (run 2 false false input (k+3)).q = input k := by
  simpa [Nat.add_assoc] using ideal_delay_small 2 input (by omega) k

/-- Upstream behavior is preserved: the first of these two windows is lost.
At delay4 the later window is delivered at q6 and cleared at q7. -/
theorem retrigger_counterexample :
    twoWindows 0 = true ∧
    (run 3 false false twoWindows 4).q = false ∧
    (run 3 false false twoWindows 6).q = true ∧
    (run 3 false false twoWindows 7).q = false := by decide

/-- The same cancellation is observable at the actual library default delay10. -/
theorem default_retrigger_counterexample :
    twoWindows 0 = true ∧
    (run 9 false false twoWindows 10).q = false ∧
    (run 9 false false twoWindows 12).q = true ∧
    (run 9 false false twoWindows 13).q = false := by decide

/-- Empty-in-time operation is legal, with no invented valid or output-absence bit. -/
theorem idle_witness (lag t : Nat) :
    (run lag false false (fun _ => false) t).q = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_output_next, ih]
    have hr : ∀ k, risingEvents false (fun _ => false) k = false := by
      intro k
      simp [risingEvents, rise]
    have hf : ∀ k, fallingEvents false (fun _ => false) k = false := by
      intro k
      cases k <;> simp [fallingEvents, previous, fall]
    have dr : deadlinePulse lag (risingEvents false (fun _ => false)) t = false := by
      cases hp : deadlinePulse lag (risingEvents false (fun _ => false)) t
      · rfl
      · obtain ⟨k, hk, _, _⟩ := (deadline_event_iff _ _ _).mp hp
        simp [hr k] at hk
    have df : deadlinePulse lag (fallingEvents false (fun _ => false)) t = false := by
      cases hp : deadlinePulse lag (fallingEvents false (fun _ => false)) t
      · rfl
      · obtain ⟨k, hk, _, _⟩ := (deadline_event_iff _ _ _).mp hp
        simp [hf k] at hk
    rw [dr, df]
    rfl

/-- Initial predecessor choice is deliberately visible, because the edge Delay
initialization is absent from the pinned XML. -/
theorem initialization_distinguishes :
    (run 0 false false (fun _ => true) 1).q = true ∧
    (run 0 true true (fun _ => true) 1).q = false := by decide

/-- No two output events at one clock are merged by the source register's
priority, even though the primitive itself has a defined simultaneous case. -/
theorem priority_boundary_witness :
    registerNext true true true true = false ∧
    registerNext false true false true = true ∧
    registerNext true false false false = true := by decide

/-- One low clock establishes both edge memories before a lasting high input. -/
def primedHigh : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem productive_all_initializations (lag : Nat) (riseInit fallInit : Bool) :
    (run lag riseInit fallInit primedHigh (lag + 2)).q = true := by
  have he : risingEvents riseInit primedHigh 1 = true := by
    simp [risingEvents, previous, primedHigh, rise]
  have hservice : ∀ j, 1 < j → j < 1 + lag → risingEvents riseInit primedHigh j = false := by
    intro j hj _
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ j => simp [risingEvents, previous, primedHigh, rise]
  have hp := rising_progress lag riseInit fallInit primedHigh 1 he hservice
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp

end Casper.WindowDelay
