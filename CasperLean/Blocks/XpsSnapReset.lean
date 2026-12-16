import Std

/-!
The two-state synchronous reset fragment emitted by SNAP's infrastructure.
The source is `jasper_library/hdl_sources/infrastructure/snap_infrastructure.v`
at the family's sealed source pin. Clock edges and PLL lock are
environment inputs.  There is no claim about MMCM or IDELAYCTRL behavior.
The HDL specifies no power-up register initialization: the main result therefore
quantifies over every sixteen-bit initial count and both Boolean registers.
-/

namespace Casper.Blocks.XpsSnap.Reset

def maxCount : Nat := 65535

structure State where
  count : Nat
  active : Bool
  delayed : Bool
  deriving DecidableEq

/-- Exactly the numerical range of a sixteen-bit HDL counter. -/
def Valid (s : State) : Prop := s.count ≤ maxCount

/-- Values at a rising edge, respecting nonblocking assignments. -/
def step (s : State) (locked : Bool) : State :=
  if locked then
    if s.count = maxCount then
      ⟨maxCount, false, s.active⟩
    else
      ⟨s.count + 1, true, s.active⟩
  else
    ⟨0, false, s.active⟩

/-- Continuous output gating, separate from the clocked register transition. -/
def observe (s : State) (locked : Bool) : Bool := s.delayed && locked

def stateAt (initial : State) (locks : Nat → Bool) : Nat → State
  | 0 => initial
  | n + 1 => step (stateAt initial locks n) (locks n)

/-- Output immediately after edge n, with that edge's lock input. -/
def edgeOutput (initial : State) (locks : Nat → Bool) (n : Nat) : Bool :=
  observe (stateAt initial locks (n + 1)) (locks n)

/-- Independent arithmetic and register specification: no executable calls. -/
def TransitionSpec (before : State) (locked : Bool) (after : State) : Prop :=
  after.count = (if locked then min (before.count + 1) maxCount else 0) ∧
  after.active = (locked && decide (before.count < maxCount)) ∧
  after.delayed = before.active

/-- An arbitrary-length trace contract stated for supplied observations. -/
def TraceContract (initial : State) (locks : Nat → Bool)
    (states : Nat → State) (outputs : Nat → Bool) : Prop :=
  states 0 = initial ∧
  ∀ n, Valid (states n) ∧
    TransitionSpec (states n) (locks n) (states (n + 1)) ∧
    outputs n = ((states n).active && locks n)

theorem state_ext (a b : State) (hc : a.count = b.count)
    (ha : a.active = b.active) (hd : a.delayed = b.delayed) : a = b := by
  cases a
  cases b
  simp_all

theorem step_count (s : State) (locked : Bool) (h : Valid s) :
    (step s locked).count =
      (if locked then min (s.count + 1) maxCount else 0) := by
  cases locked with
  | false => rfl
  | true =>
    by_cases hc : s.count = maxCount
    · have hle : maxCount ≤ maxCount + 1 := by omega
      simp [step, hc, Nat.min_eq_right hle]
    · have hnext : s.count + 1 ≤ maxCount := by
        unfold Valid at h
        omega
      simp [step, hc, Nat.min_eq_left hnext]

theorem step_active (s : State) (locked : Bool) (h : Valid s) :
    (step s locked).active = (locked && decide (s.count < maxCount)) := by
  cases locked with
  | false => rfl
  | true =>
    by_cases hc : s.count = maxCount
    · simp [step, hc]
    · have hlt : s.count < maxCount := by
        unfold Valid at h
        omega
      simp [step, hc, hlt]

theorem step_delayed (s : State) (locked : Bool) :
    (step s locked).delayed = s.active := by
  cases locked with
  | false => rfl
  | true =>
    by_cases hc : s.count = maxCount <;> simp [step, hc]

theorem step_valid (s : State) (locked : Bool) (h : Valid s) :
    Valid (step s locked) := by
  unfold Valid
  rw [step_count s locked h]
  cases locked with
  | false => exact Nat.zero_le _
  | true => exact Nat.min_le_right _ _

theorem step_contract (s : State) (locked : Bool) (h : Valid s) :
    TransitionSpec s locked (step s locked) :=
  ⟨step_count s locked h, step_active s locked h, step_delayed s locked⟩

theorem stateAt_valid (initial : State) (locks : Nat → Bool)
    (h : Valid initial) (n : Nat) : Valid (stateAt initial locks n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_valid _ _ ih

/-- The principal result covers every legal initial state and every lock history. -/
theorem trace_contract (initial : State) (locks : Nat → Bool)
    (h : Valid initial) :
    TraceContract initial locks (stateAt initial locks) (edgeOutput initial locks) := by
  refine ⟨rfl, ?_⟩
  intro n
  refine ⟨stateAt_valid initial locks h n,
    step_contract _ _ (stateAt_valid initial locks h n), ?_⟩
  simp [edgeOutput, stateAt, observe, step_delayed]

/-- Future lock inputs cannot change a completed finite prefix. -/
theorem stateAt_prefix (initial : State) (locks₁ locks₂ : Nat → Bool) (n : Nat) :
    (∀ k, k < n → locks₁ k = locks₂ k) →
      stateAt initial locks₁ n = stateAt initial locks₂ n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [stateAt]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem stateAt_shift (initial : State) (locks : Nat → Bool) (start n : Nat) :
    stateAt initial locks (start + n) =
      stateAt (stateAt initial locks start) (fun i => locks (start + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (stateAt initial locks (start + n)) (locks (start + n)) =
      step (stateAt (stateAt initial locks start) (fun i => locks (start + i)) n)
        (locks (start + n))
    rw [ih]

def alwaysLocked : Nat → Bool := fun _ => true

theorem count_when_locked (initial : State) (h : Valid initial) (n : Nat) :
    (stateAt initial alwaysLocked n).count = min (initial.count + n) maxCount := by
  induction n with
  | zero => simpa [stateAt, Valid] using (Nat.min_eq_left h).symm
  | succ n ih =>
    calc
      (stateAt initial alwaysLocked (n + 1)).count =
          min ((stateAt initial alwaysLocked n).count + 1) maxCount :=
        step_count _ true (stateAt_valid initial alwaysLocked h n)
      _ = min (min (initial.count + n) maxCount + 1) maxCount := by rw [ih]
      _ = min (initial.count + (n + 1)) maxCount := by
        by_cases hle : initial.count + n ≤ maxCount
        · simp [Nat.min_eq_left hle, Nat.add_assoc]
        · have hge : maxCount ≤ initial.count + n := by omega
          have hge' : maxCount ≤ initial.count + (n + 1) := by omega
          have hsucc : maxCount ≤ maxCount + 1 := by omega
          simp [Nat.min_eq_right hge, Nat.min_eq_right hge', Nat.min_eq_right hsucc]

theorem active_when_locked (initial : State) (h : Valid initial) (n : Nat) :
    (stateAt initial alwaysLocked (n + 1)).active =
      decide (initial.count + n < maxCount) := by
  calc
    (stateAt initial alwaysLocked (n + 1)).active =
        decide ((stateAt initial alwaysLocked n).count < maxCount) :=
      step_active _ true (stateAt_valid initial alwaysLocked h n)
    _ = decide (min (initial.count + n) maxCount < maxCount) := by
      rw [count_when_locked initial h n]
    _ = decide (initial.count + n < maxCount) := by
      by_cases hlt : initial.count + n < maxCount
      · have hle : initial.count + n ≤ maxCount := by omega
        simp [Nat.min_eq_left hle, hlt]
      · have hge : maxCount ≤ initial.count + n := by omega
        simp [Nat.min_eq_right hge, hlt]

theorem delayed_when_locked (initial : State) (h : Valid initial) (n : Nat) :
    (stateAt initial alwaysLocked (n + 2)).delayed =
      decide (initial.count + n < maxCount) := by
  calc
    (stateAt initial alwaysLocked (n + 2)).delayed =
        (stateAt initial alwaysLocked (n + 1)).active := step_delayed _ true
    _ = decide (initial.count + n < maxCount) := active_when_locked initial h n

def cleared : State := ⟨0, false, false⟩

def settled : State := ⟨maxCount, false, false⟩

theorem cleared_valid : Valid cleared := by simp [Valid, cleared, maxCount]

theorem settled_valid : Valid settled := by simp [Valid, settled]

theorem settled_stable : step settled true = settled := by
  simp [step, settled]

/-- Saturation plus the delayed register require at most 65537 locked edges. -/
theorem lock_eventually_settles (initial : State) (h : Valid initial) :
    stateAt initial alwaysLocked (maxCount + 2) = settled := by
  apply state_ext
  · change (stateAt initial alwaysLocked (maxCount + 2)).count = maxCount
    rw [count_when_locked initial h]
    apply Nat.min_eq_right
    omega
  · change (stateAt initial alwaysLocked (maxCount + 2)).active = false
    have hlt : ¬ initial.count + (maxCount + 1) < maxCount := by omega
    simpa [Nat.add_assoc, hlt] using active_when_locked initial h (maxCount + 1)
  · change (stateAt initial alwaysLocked (maxCount + 2)).delayed = false
    have hlt : ¬ initial.count + maxCount < maxCount := by omega
    simpa [hlt] using delayed_when_locked initial h maxCount

/-- A finite input-side service condition, valid after any preceding history. -/
theorem sustained_lock_progress (initial : State) (locks : Nat → Bool)
    (h : Valid initial) (start : Nat)
    (service : ∀ k, k < maxCount + 2 → locks (start + k) = true) :
    stateAt initial locks (start + (maxCount + 2)) = settled := by
  rw [stateAt_shift]
  rw [stateAt_prefix (stateAt initial locks start)
    (fun i => locks (start + i)) alwaysLocked (maxCount + 2) service]
  exact lock_eventually_settles _ (stateAt_valid initial locks h start)

/-- Loss of lock immediately gates the output, independently of stored state. -/
theorem unlocked_output (s : State) : observe s false = false := by
  simp [observe]

/-- An unlock clears count and active, but delayed receives the OLD active bit. -/
theorem unlock_transition (s : State) : step s false = ⟨0, false, s.active⟩ := rfl

theorem two_unlocks_normalize (s : State) : step (step s false) false = cleared := rfl

theorem unlock_retains_old_active_witness :
    (step ⟨7, true, false⟩ false).delayed = true ∧
      observe (step ⟨7, true, false⟩ false) false = false := by decide

theorem first_locked_edge :
    stateAt cleared alwaysLocked 1 = ⟨1, true, false⟩ := by
  simp [stateAt, alwaysLocked, step, cleared, maxCount]

theorem second_locked_edge :
    stateAt cleared alwaysLocked 2 = ⟨2, true, true⟩ := by
  simp [stateAt, alwaysLocked, step, cleared, maxCount]

/-- Exact reset pulse on the explicit cleared-state witness, with edge indexing. -/
theorem cleared_pulse (n : Nat) :
    observe (stateAt cleared alwaysLocked (n + 2)) true = decide (n < maxCount) := by
  simpa [observe, cleared] using delayed_when_locked cleared cleared_valid n

/-- The delayed reset remains high at edge 65536: 65536 is not the settle bound. -/
theorem reset_still_high_at_65536 :
    observe (stateAt cleared alwaysLocked 65536) true = true := by
  simpa [maxCount] using cleared_pulse 65534

theorem reset_low_at_65537 :
    observe (stateAt cleared alwaysLocked 65537) true = false := by
  simpa [maxCount] using cleared_pulse 65535

theorem no_wrap_after_saturation (s : State) (hc : s.count = maxCount) :
    (step s true).count = maxCount ∧ (step s true).active = false := by
  simp [step, hc]

end Casper.Blocks.XpsSnap.Reset

