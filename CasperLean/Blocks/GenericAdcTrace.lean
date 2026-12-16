import Std

/-
The indexed-sample interpreter for the generic_adc Downsample/Integer Delay
paths.  A tick is an output-sample index of one represented downsampler.  It is
not a claim about the wall-clock scheduler of a particular Simulink release.
The source leaves delay initial conditions unset, so both initial fill values
are explicit inputs.  `none` in sourceClock marks initial fill only; it is not
an HDL unknown or a hardware valid signal.
-/

namespace Casper.Blocks.GenericAdc.Trace

universe u

/-- A payload and its contributing input-sample identity. -/
structure Cell (α : Type u) where
  value : α
  sourceClock : Option Nat

/-- The one-register and two-register circuits requested by adc_common.m. -/
inductive State (α : Type u) where
  | one (cell : Cell α)
  | two (recent older : Cell α)

def initialCell {α : Type u} (value : α) : Cell α :=
  ⟨value, none⟩

def initial {α : Type u} (lane : Nat) (first second : α) : State α :=
  if lane = 0 then .two (initialCell second) (initialCell first)
  else .one (initialCell first)

def delay (lane : Nat) : Nat :=
  if lane = 0 then 2 else 1

/-- The source uses ds as data phase, but 2*ds as interleaved sync phase. -/
def syncPhase (interleaved : Bool) (lane : Nat) : Nat :=
  if interleaved then 2 * lane else lane

def syncCount (interleaved : Bool) (factor : Nat) : Nat :=
  if interleaved then factor / 2 else factor

def sampled {α : Type u} (factor phase : Nat) (input : Nat → α) (tick : Nat) : Cell α :=
  ⟨input (factor * tick + phase), some (factor * tick + phase)⟩

def advance {α : Type u} (state : State α) (incoming : Cell α) : State α :=
  match state with
  | .one _ => .one incoming
  | .two recent _ => .two incoming recent

def observe {α : Type u} (state : State α) : Cell α :=
  match state with
  | .one cell => cell
  | .two _ older => older

/-- State immediately before output tick t; each step consumes sample t. -/
def execute {α : Type u} (factor phase : Nat) (input : Nat → α)
    (start : State α) : Nat → State α
  | 0 => start
  | t + 1 => advance (execute factor phase input start t) (sampled factor phase input t)

def output {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (tick : Nat) : Cell α :=
  observe (execute factor phase input (initial lane first second) tick)

/--
Independent public formula: startup fill, then the source sample at the
specified affine input index.  This definition calls none of the interpreter,
state transition, sample constructor, or output functions.
-/
def specification {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (tick : Nat) : Cell α :=
  if lane = 0 then
    if tick = 0 then ⟨first, none⟩
    else if tick = 1 then ⟨second, none⟩
    else ⟨input (factor * (tick - 2) + phase), some (factor * (tick - 2) + phase)⟩
  else
    if tick = 0 then ⟨first, none⟩
    else ⟨input (factor * (tick - 1) + phase), some (factor * (tick - 1) + phase)⟩

theorem delay_partition (lane : Nat) :
    (lane = 0 ∧ delay lane = 2) ∨ (lane ≠ 0 ∧ delay lane = 1) := by
  by_cases h : lane = 0
  · exact Or.inl ⟨h, by simp [delay, h]⟩
  · exact Or.inr ⟨h, by simp [delay, h]⟩

theorem execute_initial {α : Type u} (factor phase : Nat) (input : Nat → α)
    (start : State α) : execute factor phase input start 0 = start := by
  rfl

theorem execute_step {α : Type u} (factor phase : Nat) (input : Nat → α)
    (start : State α) (t : Nat) :
    execute factor phase input start (t + 1) =
      advance (execute factor phase input start t) (sampled factor phase input t) := by
  rfl

theorem one_state {α : Type u} (factor phase : Nat) (input : Nat → α)
    (start : Cell α) (t : Nat) :
    execute factor phase input (.one start) (t + 1) = .one (sampled factor phase input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance (execute factor phase input (.one start) (t + 1))
      (sampled factor phase input (t + 1)) = .one (sampled factor phase input (t + 1))
    rw [ih]
    rfl

theorem two_state_one {α : Type u} (factor phase : Nat) (input : Nat → α)
    (recent older : Cell α) :
    execute factor phase input (.two recent older) 1 =
      .two (sampled factor phase input 0) recent := by
  rfl

theorem two_state {α : Type u} (factor phase : Nat) (input : Nat → α)
    (recent older : Cell α) (t : Nat) :
    execute factor phase input (.two recent older) (t + 1 + 1) =
      .two (sampled factor phase input (t + 1)) (sampled factor phase input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance (execute factor phase input (.two recent older) (t + 1 + 1))
      (sampled factor phase input (t + 1 + 1)) =
        .two (sampled factor phase input (t + 1 + 1)) (sampled factor phase input (t + 1))
    rw [ih]
    rfl

/-- Complete stateful interpreter refinement, for every history and every tick. -/
theorem trace_contract {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (tick : Nat) :
    output factor phase lane first second input tick =
      specification factor phase lane first second input tick := by
  by_cases h : lane = 0
  · subst lane
    cases tick with
    | zero => rfl
    | succ tick =>
      cases tick with
      | zero => rfl
      | succ tick =>
        simp [output, initial, specification, two_state, observe, sampled]
  · cases tick with
    | zero => simp [output, initial, h, execute, observe, specification, initialCell]
    | succ tick =>
      simp [output, initial, h, specification, one_state, observe, sampled]

/-- The exact contributing input sample after the lane's initial fill. -/
theorem delivered {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (tick : Nat) (h : delay lane ≤ tick) :
    output factor phase lane first second input tick =
      ⟨input (factor * (tick - delay lane) + phase),
        some (factor * (tick - delay lane) + phase)⟩ := by
  rw [trace_contract]
  by_cases hl : lane = 0
  · have hd : 2 ≤ tick := by simpa [delay, hl] using h
    have h0 : tick ≠ 0 := by omega
    have h1 : tick ≠ 1 := by omega
    simp [specification, delay, hl, h0, h1]
  · have hd : 1 ≤ tick := by simpa [delay, hl] using h
    have h0 : tick ≠ 0 := by omega
    simp [specification, delay, hl, h0]

/-- Initial fill carries no contributing input identity, even if values coincide. -/
theorem startup_identity {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (tick : Nat) (h : tick < delay lane) :
    (output factor phase lane first second input tick).sourceClock = none := by
  rw [trace_contract]
  by_cases hl : lane = 0
  · have hd : tick < 2 := by simpa [delay, hl] using h
    by_cases h0 : tick = 0
    · simp [specification, hl, h0]
    · have h1 : tick = 1 := by omega
      simp [specification, hl, h1]
  · have hd : tick < 1 := by simpa [delay, hl] using h
    have h0 : tick = 0 := by omega
    simp [specification, hl, h0]

/-- Every downsampled event is delivered after the exact configured delay. -/
theorem delivery_at {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (event : Nat) :
    output factor phase lane first second input (event + delay lane) =
      ⟨input (factor * event + phase), some (factor * event + phase)⟩ := by
  have h : delay lane ≤ event + delay lane := by omega
  simpa using delivered factor phase lane first second input (event + delay lane) h

theorem initialized_output {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) :
    output factor phase lane first second input 0 = ⟨first, none⟩ := by
  by_cases h : lane = 0 <;>
    simp [output, initial, h, execute, observe, initialCell]

theorem first_lane_second_fill {α : Type u} (factor phase : Nat) (first second : α)
    (input : Nat → α) :
    output factor phase 0 first second input 1 = ⟨second, none⟩ := by
  rfl

theorem later_lane_one_delay {α : Type u} (factor phase lane : Nat) (h : lane ≠ 0)
    (first second : α) (input : Nat → α) :
    output factor phase lane first second input 1 = ⟨input phase, some phase⟩ := by
  simpa [delay, h] using delivery_at factor phase lane first second input 0

theorem first_lane_two_delays {α : Type u} (factor phase : Nat) (first second : α)
    (input : Nat → α) :
    output factor phase 0 first second input 2 = ⟨input phase, some phase⟩ := by
  simpa [delay] using delivery_at factor phase 0 first second input 0

/-- Every finite observation is computed by the same recursive execution. -/
def finiteRun {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (horizon : Nat) : Fin horizon → Cell α :=
  fun tick => output factor phase lane first second input tick.val

theorem finite_contract {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (horizon : Nat) (tick : Fin horizon) :
    finiteRun factor phase lane first second input horizon tick =
      specification factor phase lane first second input tick.val := by
  exact trace_contract factor phase lane first second input tick.val

theorem prefix_consistency {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (small large : Nat) (h : small ≤ large) (tick : Fin small) :
    finiteRun factor phase lane first second input small tick =
      finiteRun factor phase lane first second input large
        ⟨tick.val, Nat.lt_of_lt_of_le tick.isLt h⟩ := by
  rfl

/-- Only samples consumed before the observation can affect the state. -/
theorem execution_causal {α : Type u} (factor phase : Nat) (input other : Nat → α)
    (start : State α) :
    ∀ tick, (∀ k, k < tick → input (factor * k + phase) = other (factor * k + phase)) →
      execute factor phase input start tick = execute factor phase other start tick := by
  intro tick
  induction tick with
  | zero => intro _; rfl
  | succ tick ih =>
    intro h
    have hp : ∀ k, k < tick → input (factor * k + phase) = other (factor * k + phase) := by
      intro k hk
      exact h k (by omega)
    have hc := h tick (by omega)
    simp only [execute]
    rw [ih hp]
    simp [sampled, hc]

/-- Arithmetic helper proved without a source or scheduling assumption. -/
theorem scale_monotone (factor : Nat) :
    ∀ upper lower, lower ≤ upper → factor * lower ≤ factor * upper := by
  intro upper
  induction upper with
  | zero =>
    intro lower h
    have hz : lower = 0 := by omega
    simp [hz]
  | succ upper ih =>
    intro lower h
    by_cases he : lower = upper + 1
    · simp [he]
    · have hp : lower ≤ upper := by omega
      have hm := ih lower hp
      simp only [Nat.mul_succ]
      omega

theorem index_strictly_increases (factor phase : Nat) (hf : 0 < factor) :
    ∀ upper lower, lower < upper → factor * lower + phase < factor * upper + phase := by
  intro upper
  induction upper with
  | zero => intro lower h; omega
  | succ upper ih =>
    intro lower h
    by_cases he : lower = upper
    · subst lower
      simp only [Nat.mul_succ]
      omega
    · have hp : lower < upper := by omega
      have hm := ih lower hp
      simp only [Nat.mul_succ]
      omega

/-- Distinct event ticks cannot be hidden by equal payloads. -/
theorem event_index_injective (factor phase : Nat) (hf : 0 < factor)
    (left right : Nat) (h : factor * left + phase = factor * right + phase) :
    left = right := by
  by_cases hn : left = right
  · exact hn
  · by_cases hl : left < right
    · have hh := index_strictly_increases factor phase hf right left hl
      omega
    · have hr : right < left := by omega
      have hh := index_strictly_increases factor phase hf left right hr
      omega

/-- Adjacent demultiplexer phases partition events without duplication. -/
theorem event_phase_unique (factor : Nat) (left right phase otherPhase : Nat)
    (hp : phase < factor) (hq : otherPhase < factor)
    (h : factor * left + phase = factor * right + otherPhase) :
    left = right ∧ phase = otherPhase := by
  have he : left = right := by
    by_cases hl : left < right
    · have hs := scale_monotone factor right (left + 1) (by omega)
      simp only [Nat.mul_succ] at hs
      omega
    · by_cases hr : right < left
      · have hs := scale_monotone factor left (right + 1) (by omega)
        simp only [Nat.mul_succ] at hs
        omega
      · omega
  constructor
  · exact he
  · subst right
    omega

/-- At a positive demux factor, every input event belongs to a delivered lane. -/
theorem every_input_delivered {α : Type u} (factor : Nat) (hf : 0 < factor)
    (first second : α) (input : Nat → α) (clock : Nat) :
    clock % factor < factor ∧
      output factor (clock % factor) (clock % factor) first second input
        (clock / factor + delay (clock % factor)) = ⟨input clock, some clock⟩ := by
  constructor
  · exact Nat.mod_lt clock hf
  · rw [delivery_at]
    have hd := Nat.mod_add_div clock factor
    have hi : factor * (clock / factor) + clock % factor = clock := by omega
    simp only [hi]

theorem no_duplicate_identity {α : Type u} (factor phase lane : Nat) (hf : 0 < factor)
    (first second : α) (input : Nat → α) (left right : Nat)
    (hl : delay lane ≤ left) (hr : delay lane ≤ right)
    (he : (output factor phase lane first second input left).sourceClock =
      (output factor phase lane first second input right).sourceClock) :
    left = right := by
  rw [delivered factor phase lane first second input left hl,
    delivered factor phase lane first second input right hr] at he
  have hi : factor * (left - delay lane) + phase = factor * (right - delay lane) + phase := by
    simpa using he
  have ht := event_index_injective factor phase hf (left - delay lane) (right - delay lane) hi
  omega

theorem delivered_order (factor phase lane left right : Nat) (hf : 0 < factor)
    (hl : delay lane ≤ left) (ht : left < right) :
    factor * (left - delay lane) + phase < factor * (right - delay lane) + phase := by
  exact index_strictly_increases factor phase hf (right - delay lane) (left - delay lane)
    (by omega)

/-- No service/fairness assumption is needed for a total input stream. -/
theorem unbounded_progress {α : Type u} (factor phase lane : Nat) (first second : α)
    (input : Nat → α) (bound : Nat) :
    ∃ tick, bound ≤ tick ∧
      (output factor phase lane first second input tick).sourceClock = some (factor * bound + phase) ∧
      (output factor phase lane first second input tick).value = input (factor * bound + phase) := by
  refine ⟨bound + delay lane, by omega, ?_⟩
  simp [delivery_at]

/-- Optional inputs require exactly the stated input-side presence condition. -/
theorem optional_delivery {α : Type u} (factor phase lane event : Nat)
    (first second : Option α) (input : Nat → Option α) (value : α)
    (hp : input (factor * event + phase) = some value) :
    (output factor phase lane first second input (event + delay lane)).value = some value ∧
      (output factor phase lane first second input (event + delay lane)).sourceClock =
        some (factor * event + phase) := by
  simp [delivery_at, hp]

theorem sync_phase_in_range (interleaved : Bool) (factor lane : Nat)
    (h : lane < syncCount interleaved factor) : syncPhase interleaved lane < factor := by
  cases interleaved <;> simp [syncCount, syncPhase] at * <;> omega

theorem sync_count_even (count : Nat) : syncCount true (2 * count) = count := by
  simp [syncCount]

theorem sync_count_odd (count : Nat) : syncCount true (2 * count + 1) = count := by
  change (2 * count + 1) / 2 = count
  omega

theorem sync_count_zero : syncCount true 0 = 0 ∧ syncCount false 0 = 0 := by
  decide

/-- Data-valid is a Boolean passthrough, not an input to a data delay state. -/
def validGateway (enabled : Bool) (input : Nat → Bool) (tick : Nat) : Option Bool :=
  if enabled then some (input tick) else none

theorem valid_direct (input : Nat → Bool) (tick : Nat) :
    validGateway true input tick = some (input tick) := by
  rfl

theorem valid_disabled (input : Nat → Bool) (tick : Nat) :
    validGateway false input tick = none := by
  rfl

theorem valid_false_does_not_gate {α : Type u} (factor phase lane event : Nat)
    (first second : Option α) (input : Nat → Option α) (value : α)
    (hp : input (factor * event + phase) = some value) :
    (output factor phase lane first second input (event + delay lane)).value = some value ∧
      validGateway true (fun _ => false) (event + delay lane) = some false := by
  constructor
  · exact (optional_delivery factor phase lane event first second input value hp).1
  · rfl

/-- A distinguishing witness for the unequal first/later-lane delays. -/
theorem latency_witness :
    (output 4 0 0 77 88 (fun n => n) 1).sourceClock = none ∧
    (output 4 1 1 77 88 (fun n => n) 1).sourceClock = some 1 ∧
    (output 4 0 0 77 88 (fun n => n) 2).sourceClock = some 0 ∧
    (output 4 1 1 77 88 (fun n => n) 2).sourceClock = some 5 := by
  decide

theorem interleaved_sync_witness :
    (output 4 (syncPhase false 1) 1 false false (fun _ => true) 1).sourceClock = some 1 ∧
    (output 4 (syncPhase true 1) 1 false false (fun _ => true) 1).sourceClock = some 2 ∧
    syncCount true 3 = 1 ∧ syncCount true 1 = 0 := by
  decide

/-- Positivity in the no-duplication theorem is necessary for the interpreter. -/
theorem zero_factor_counterexample {α : Type u} (phase : Nat) (first second : α)
    (input : Nat → α) :
    (output 0 phase 1 first second input 1).sourceClock = some phase ∧
      (output 0 phase 1 first second input 2).sourceClock = some phase := by
  simp [output, initial, execute, advance, observe, sampled]

theorem singleton_factor_delivery {α : Type u} (first second : α)
    (input : Nat → α) (event : Nat) :
    output 1 0 0 first second input (event + 2) = ⟨input event, some event⟩ := by
  simpa [delay] using delivery_at 1 0 0 first second input event

end Casper.Blocks.GenericAdc.Trace
