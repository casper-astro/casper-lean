import Std

/-!
Source-shaped state machine for `casper_library_delays/delay_bram_prog`.
The public circuit interpreter and its wiring bridge are in DelayBramProgStructure.
The independent specification selects the last preceding write to the current
address; it never calls the executable memory or pipeline.
-/
namespace Casper.DelayBramProg

structure Config where
  maxDelay : Nat := 7
  bramLatency : Nat := 4
  deriving DecidableEq, Repr

def depth (p : Config) : Nat := 2 ^ p.maxDelay

theorem depth_pos (p : Config) : 0 < depth p := by
  exact Nat.pow_pos (by decide)

/-- Xilinx fixed-point Constant uses saturation, not the AddSub's wrapping mode. -/
def constantValue (p : Config) : Nat := min (p.bramLatency + 1) (depth p - 1)

structure RawConfig where
  maxDelay : Int
  bramLatency : Int
  deriving DecidableEq, Repr

inductive AdmissionError where
  | negativeAddressExponent
  | negativePipelineLength
  deriving DecidableEq, Repr

/-- Admission to this resolved mathematical model. These are NOT CASPER mask errors:
the pinned static mask contains no validation callback. Width/latency zero are retained
as explicit mathematical boundary cases; vendor eligibility is a separate boundary. -/
def resolve (p : RawConfig) : Except AdmissionError Config :=
  if p.maxDelay < 0 then .error .negativeAddressExponent
  else if p.bramLatency < 0 then .error .negativePipelineLength
  else .ok ⟨p.maxDelay.toNat, p.bramLatency.toNat⟩

theorem resolve_partition (p : RawConfig) :
    (p.maxDelay < 0 ∧ resolve p = .error .negativeAddressExponent) ∨
    (0 ≤ p.maxDelay ∧ p.bramLatency < 0 ∧
      resolve p = .error .negativePipelineLength) ∨
    (0 ≤ p.maxDelay ∧ 0 ≤ p.bramLatency ∧
      resolve p = .ok ⟨p.maxDelay.toNat, p.bramLatency.toNat⟩) := by
  by_cases hw : p.maxDelay < 0
  · exact Or.inl ⟨hw, by simp [resolve, hw]⟩
  · by_cases hl : p.bramLatency < 0
    · exact Or.inr (Or.inl ⟨by omega, hl, by simp [resolve, hw, hl]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [resolve, hw, hl]⟩)

/-- All signed dyadic numeric controls are represented. A stable external fixed-point
format restricts this type to a subset; no unsigned input-port type is assumed. -/
structure Control where
  numerator : Int
  fractionalBits : Nat := 0
  deriving DecidableEq, Repr

def Control.ofInt (n : Int) : Control := ⟨n, 0⟩

/-- Truncate to binary point zero (floor for two's-complement fixed point). Since the
subtracted constant is integral, floor(x-C) = floor(x)-C. -/
def integerPart (c : Control) : Int := c.numerator / (2 ^ c.fractionalBits : Nat)

def adjusted (p : Config) (c : Control) : Nat :=
  ((integerPart c - (constantValue p : Int)) % (depth p : Int)).toNat

theorem constantValue_lt (p : Config) : constantValue p < depth p := by
  have hp := depth_pos p
  have hm := Nat.min_le_right (p.bramLatency + 1) (depth p - 1)
  unfold constantValue
  omega

theorem constantValue_exact (p : Config) (h : p.bramLatency + 1 < depth p) :
    constantValue p = p.bramLatency + 1 := by
  unfold constantValue
  apply Nat.min_eq_left
  omega

theorem constantValue_saturated (p : Config) (h : depth p ≤ p.bramLatency + 1) :
    constantValue p = depth p - 1 := by
  unfold constantValue
  apply Nat.min_eq_right
  omega

theorem adjusted_lt (p : Config) (c : Control) : adjusted p c < depth p := by
  have hp : (0 : Int) < depth p := by
    have := depth_pos p
    omega
  have hn := Int.emod_nonneg (integerPart c - (constantValue p : Int)) (by omega : (depth p : Int) ≠ 0)
  have hb := Int.emod_lt_of_pos (integerPart c - (constantValue p : Int)) hp
  unfold adjusted
  omega

theorem adjusted_ofInt (p : Config) (n : Int) :
    adjusted p (Control.ofInt n) = ((n - (constantValue p : Int)) % (depth p : Int)).toNat := by
  simp [adjusted, integerPart, Control.ofInt]

structure Seed where
  first : Nat := 0
  second : Nat := 0
  deriving DecidableEq, Repr

/-- RAM and RAM output registers are explicitly initialized to zero in the SLX.
The AddSub register initial values are not specified there, so both are parameters. -/
structure State (α : Type u) where
  address : Nat
  first : Nat
  second : Nat
  memory : Nat → α
  pipeline : Nat → α

def initial (zero : α) (seed : Seed) : State α :=
  ⟨0, seed.first, seed.second, fun _ => zero, fun _ => zero⟩

/-- One simultaneous clock: sample old RAM contents, write the same cell, update the
counter with synchronous-reset priority, and shift both control/output pipelines.
Only memory indices below depth and pipeline indices below latency are observable. -/
def step (p : Config) (c : Control) (x : α) (s : State α) : State α where
  address := if s.second ≤ s.address then 0 else (s.address + 1) % depth p
  first := adjusted p c
  second := s.first
  memory := fun a => if a = s.address % depth p then x else s.memory a
  pipeline := fun j => if j = 0 then s.memory (s.address % depth p) else s.pipeline (j - 1)

def execute (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) : Nat → State α
  | 0 => initial zero seed
  | t + 1 => step p (control t) (data t) (execute p zero seed control data t)

def observe (p : Config) (s : State α) : α :=
  if p.bramLatency = 0 then s.memory (s.address % depth p)
  else s.pipeline (p.bramLatency - 1)

def modelOutput (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) : α :=
  observe p (execute p zero seed control data t)

/-! Independent history specification. -/
def limitAt (p : Config) (seed : Seed) (control : Nat → Control) : Nat → Nat
  | 0 => seed.second
  | 1 => seed.first
  | t + 2 => adjusted p (control t)

def addressAt (p : Config) (seed : Seed) (control : Nat → Control) : Nat → Nat
  | 0 => 0
  | t + 1 => if limitAt p seed control t ≤ addressAt p seed control t then 0
      else (addressAt p seed control t + 1) % depth p

def lastVisit (address : Nat → Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | t + 1, a => if address t = a then some t else lastVisit address t a

def origin (address : Nat → Nat) (t : Nat) : Option Nat :=
  lastVisit address t (address t)

def valueOf (zero : α) (data : Nat → α) : Option Nat → α
  | none => zero
  | some t => data t

def readSpec (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) : α :=
  valueOf zero data (origin (addressAt p seed control) t)

def outputOrigin (p : Config) (seed : Seed) (control : Nat → Control) (t : Nat) : Option Nat :=
  if t < p.bramLatency then none else origin (addressAt p seed control) (t - p.bramLatency)

def contractOutput (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) : α :=
  valueOf zero data (outputOrigin p seed control t)

theorem execute_first (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data t).first =
      if t = 0 then seed.first else adjusted p (control (t - 1)) := by
  cases t <;> simp [execute, initial, step]

theorem execute_second (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data t).second = limitAt p seed control t := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t => rfl

theorem execute_address (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data t).address = addressAt p seed control t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [execute, step, addressAt, ih, execute_second]

theorem addressAt_lt (p : Config) (seed : Seed) (control : Nat → Control) (t : Nat) :
    addressAt p seed control t < depth p := by
  cases t with
  | zero => exact depth_pos p
  | succ t =>
    simp only [addressAt]
    split
    · exact depth_pos p
    · exact Nat.mod_lt _ (depth_pos p)

theorem execute_memory (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t a : Nat) :
    (execute p zero seed control data t).memory a =
      valueOf zero data (lastVisit (addressAt p seed control) t a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [execute, step, execute_address,
      Nat.mod_eq_of_lt (addressAt_lt p seed control t), lastVisit]
    by_cases h : addressAt p seed control t = a
    · simp [h, valueOf]
    · simp [h, Ne.symm h, ih]

theorem execute_read (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data t).memory
      ((execute p zero seed control data t).address % depth p) =
      readSpec p zero seed control data t := by
  rw [execute_address, Nat.mod_eq_of_lt (addressAt_lt p seed control t), execute_memory]
  rfl

theorem execute_pipeline (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t j : Nat) :
    (execute p zero seed control data t).pipeline j =
      if j < t then readSpec p zero seed control data (t - (j + 1)) else zero := by
  induction t generalizing j with
  | zero => simp [execute, initial]
  | succ t ih =>
    cases j with
    | zero => simp [execute, step, execute_read]
    | succ j =>
      simp only [execute, step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih]
      by_cases h : j < t
      · have h' : j + 1 < t + 1 := by omega
        have he : t + 1 - (j + 1 + 1) = t - (j + 1) := by omega
        simp [h, h', he]
      · have h' : ¬j + 1 < t + 1 := by omega
        simp [h, h']

/-- Arbitrary histories and arbitrary finite observation times; no desired output,
memory correctness, service, or refinement is assumed. -/
theorem model_contract (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    modelOutput p zero seed control data t = contractOutput p zero seed control data t := by
  unfold modelOutput observe contractOutput outputOrigin
  by_cases hl : p.bramLatency = 0
  · simp [hl, execute_read, readSpec]
  · rw [ite_eq_right hl, execute_pipeline]
    by_cases ht : t < p.bramLatency
    · have hj : ¬p.bramLatency - 1 < t := by omega
      simp [ht, hj, valueOf]
    · have hj : p.bramLatency - 1 < t := by omega
      have he : p.bramLatency - 1 + 1 = p.bramLatency := by omega
      simp [ht, hj, he, readSpec]

theorem initial_state (zero : α) (seed : Seed) :
    (initial zero seed).address = 0 ∧
    (initial zero seed).first = seed.first ∧
    (initial zero seed).second = seed.second ∧
    (∀ a, (initial zero seed).memory a = zero) ∧
    (∀ j, (initial zero seed).pipeline j = zero) := by
  exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem controls_two_cycles (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data (t + 2)).second = adjusted p (control t) := by
  rw [execute_second]
  rfl

theorem synchronous_reset_priority (p : Config) (c : Control) (x : α) (s : State α)
    (h : s.second ≤ s.address) : (step p c x s).address = 0 := by
  simp [step, h]

theorem read_before_write (p : Config) (c : Control) (x : α) (s : State α) :
    (step p c x s).pipeline 0 = s.memory (s.address % depth p) ∧
    (step p c x s).memory (s.address % depth p) = x := by
  simp [step]

theorem no_data_arithmetic (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    modelOutput p zero seed control data t = zero ∨
      ∃ s, outputOrigin p seed control t = some s ∧
        modelOutput p zero seed control data t = data s := by
  rw [model_contract]
  unfold contractOutput
  cases h : outputOrigin p seed control t with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨s, rfl, rfl⟩

end Casper.DelayBramProg
