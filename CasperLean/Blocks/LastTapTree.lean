import Std

/-!
# Register pipelines and the source-shaped fixed-point adder tree

The represented child is the fixed-point, Fabric, dvalid-disabled branch of
`adder_tree_init.m` at mlib_devel a56efef5066d816749dc5829c07173ad4dae4bdf.
Each stage pairs adjacent active lanes and inserts a Delay for an odd singleton.
Both node kinds have the configured latency. Integer addition is the explicit
resolved full-precision primitive semantics; vendor-default resolution remains
an external correspondence boundary.

This file proves the finite-register execution against direct time indexing and
then proves the recursive source-shaped tree against a separately defined sum.
There is no output-contract premise and no bound on the input history length.
-/

namespace CasperLean.LastTap

universe u

namespace Pipeline

def Registers (delay : Nat) (α : Type u) := Fin delay → Option α

def initial : Registers delay α := fun _ => none

def shift (s : Registers delay α) (x : α) : Registers delay α := fun i =>
  if i.val = 0 then some x else s ⟨i.val - 1, by omega⟩

def states (delay : Nat) (input : Nat → α) : Nat → Registers delay α
  | 0 => initial
  | t + 1 => shift (states delay input t) (input t)

def read (s : Registers delay α) (current : α) : Option α :=
  if h : delay = 0 then some current else s ⟨delay - 1, by omega⟩

theorem states_closed (delay : Nat) (input : Nat → α) (t : Nat) (i : Fin delay) :
    states delay input t i =
      if i.val < t then some (input (t - 1 - i.val)) else none := by
  induction t generalizing i with
  | zero => simp [states, initial]
  | succ t ih =>
    by_cases hi : i.val = 0
    · simp [states, shift, hi]
    · simp only [states, shift, hi, ↓reduceIte]
      rw [ih]
      have htest : (i.val - 1 < t) ↔ (i.val < t + 1) := by omega
      have hindex : t - 1 - (i.val - 1) = t + 1 - 1 - i.val := by omega
      simp only [htest, hindex]

theorem read_states (delay : Nat) (input : Nat → α) (t : Nat) :
    read (states delay input t) (input t) =
      if delay ≤ t then some (input (t - delay)) else none := by
  by_cases hd : delay = 0
  · simp [read, hd]
  · simp only [read, hd, ↓reduceDIte]
    rw [states_closed]
    have htest : delay - 1 < t ↔ delay ≤ t := by omega
    have hindex : t - 1 - (delay - 1) = t - delay := by omega
    simp only [htest, hindex]

theorem states_prefix (delay : Nat) (a b : Nat → α) (n : Nat)
    (h : ∀ t, t < n → a t = b t) : states delay a n = states delay b n := by
  funext i
  rw [states_closed, states_closed]
  split
  · rw [h (n - 1 - i.val) (by omega)]
  · rfl

/-- Empty provenance registers decode to the declared physical initial value. -/
def delay (d : Nat) (zero : α) (x : Nat → α) (t : Nat) : α :=
  (read (states d x t) (x t)).getD zero

theorem delay_eq (d : Nat) (zero : α) (x : Nat → α) (t : Nat) :
    delay d zero x t = if d ≤ t then x (t - d) else zero := by
  rw [delay, read_states]
  split <;> rfl

@[simp] theorem delay_zero (zero : α) (x : Nat → α) (t : Nat) :
    delay 0 zero x t = x t := by simp [delay_eq]

@[simp] theorem delay_constant (d : Nat) (zero : α) (t : Nat) :
    delay d zero (fun _ => zero) t = zero := by simp [delay_eq]

theorem delay_add (a b : Nat) (zero : α) (x : Nat → α) (t : Nat) :
    delay a zero (delay b zero x) t = delay (a + b) zero x t := by
  rw [delay_eq]
  by_cases ha : a ≤ t
  · simp only [ha, ↓reduceIte]
    rw [delay_eq, delay_eq]
    have htest : b ≤ t - a ↔ a + b ≤ t := by omega
    have hindex : t - a - b = t - (a + b) := by omega
    simp only [htest, hindex]
  · have hab : ¬ a + b ≤ t := by omega
    simp [ha, delay_eq, hab]

theorem delay_prefix (d : Nat) (zero : α) (a b : Nat → α) (t : Nat)
    (h : ∀ s, s ≤ t → a s = b s) : delay d zero a t = delay d zero b t := by
  rw [delay_eq, delay_eq]
  split
  · exact h _ (by omega)
  · rfl

theorem delay_delivery (d : Nat) (zero : α) (x : Nat → α) (event : Nat) :
    delay d zero x (event + d) = x event := by simp [delay_eq]

end Pipeline

namespace Tree

/-- Number of adjacent-pairing stages, including a delayed odd singleton. -/
def ceilDepth (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else ceilDepth ((n + 1) / 2) + 1
termination_by n
decreasing_by omega

theorem ceilDepth_small (n : Nat) (h : n ≤ 1) : ceilDepth n = 0 := by
  rw [ceilDepth]
  simp only [h, ↓reduceDIte]

theorem ceilDepth_step (n : Nat) (h : ¬ n ≤ 1) :
    ceilDepth n = ceilDepth ((n + 1) / 2) + 1 := by
  rw [ceilDepth]
  simp only [h, ↓reduceDIte]

/-- This recurrence is exactly the least natural ceiling of log base two. -/
theorem ceilDepth_le_iff (n k : Nat) : ceilDepth n ≤ k ↔ n ≤ 2 ^ k := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n ≤ 1
    · rw [ceilDepth_small n hn]
      simp [hn]
    · rw [ceilDepth_step n hn]
      simp [hn]
  | succ k ih =>
    by_cases hn : n ≤ 1
    · rw [ceilDepth_small n hn]
      have hp := Nat.two_pow_pos (k + 1)
      constructor <;> intro h <;> omega
    · rw [ceilDepth_step n hn]
      have heq : (ceilDepth ((n + 1) / 2) + 1 ≤ k + 1) ↔
          ceilDepth ((n + 1) / 2) ≤ k := by omega
      rw [heq, ih, Nat.pow_succ]
      omega

theorem ceilDepth_minimum (n : Nat) :
    n ≤ 2 ^ ceilDepth n ∧ ∀ k, n ≤ 2 ^ k → ceilDepth n ≤ k := by
  constructor
  · exact (ceilDepth_le_iff n (ceilDepth n)).mp (Nat.le_refl _)
  · intro k hk
    exact (ceilDepth_le_iff n k).mpr hk

/-- Independent ordered sum of the first `n` integer lanes. -/
def sumFirst : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, x => x 0 + sumFirst n (fun lane => x (lane + 1))

@[simp] theorem sumFirst_zero (n : Nat) : sumFirst n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFirst, ih]

theorem sumFirst_congr (n : Nat) (x y : Nat → Int)
    (h : ∀ lane, lane < n → x lane = y lane) : sumFirst n x = sumFirst n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [sumFirst]
    rw [h 0 (by omega)]
    congr 1
    apply ih
    intro lane hlane
    exact h (lane + 1) (by omega)

/-- A fully quantified interval bound; no desired tree result is assumed. -/
theorem sumFirst_bounds (n : Nat) (lower upper : Int) (x : Nat → Int)
    (h : ∀ lane, lane < n → lower ≤ x lane ∧ x lane ≤ upper) :
    (n : Int) * lower ≤ sumFirst n x ∧ sumFirst n x ≤ (n : Int) * upper := by
  induction n generalizing x with
  | zero => simp [sumFirst]
  | succ n ih =>
    have hzero := h 0 (by omega)
    have htail := ih (fun lane => x (lane + 1)) (by
      intro lane hlane
      exact h (lane + 1) (by omega))
    simp only [sumFirst, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    constructor <;> omega

theorem sumFirst_radius (n : Nat) (hn : 0 < n) (radius : Int) (x : Nat → Int)
    (h : ∀ lane, lane < n → -radius ≤ x lane ∧ x lane < radius) :
    -((n : Int) * radius) ≤ sumFirst n x ∧ sumFirst n x < (n : Int) * radius := by
  have hb := sumFirst_bounds n (-radius) (radius - 1) x (by
    intro lane hlane
    have hi := h lane hlane
    constructor <;> omega)
  have hlow : (n : Int) * (-radius) = -((n : Int) * radius) := by
    simp [Int.mul_neg]
  have hupp : (n : Int) * (radius - 1) = (n : Int) * radius - (n : Int) := by
    simp [Int.mul_sub]
  rw [hlow, hupp] at hb
  constructor <;> omega

/-- `ceilDepth` extra signed bits suffice for every sum of `n` fitted words. -/
theorem sumFirst_word_bounds (n : Nat) (hn : 0 < n) (width : Nat) (hw : 0 < width)
    (x : Nat → Int)
    (h : ∀ lane, lane < n →
      -(2 : Int) ^ (width - 1) ≤ x lane ∧ x lane < (2 : Int) ^ (width - 1)) :
    -(2 : Int) ^ (width + ceilDepth n - 1) ≤ sumFirst n x ∧
      sumFirst n x < (2 : Int) ^ (width + ceilDepth n - 1) := by
  have hb := sumFirst_radius n hn ((2 : Int) ^ (width - 1)) x h
  have hsize := (ceilDepth_minimum n).1
  have hcast : (n : Int) ≤ ((2 ^ ceilDepth n : Nat) : Int) := by omega
  have hcast' : (n : Int) ≤ (2 : Int) ^ ceilDepth n := by simpa using hcast
  have hr : 0 ≤ (2 : Int) ^ (width - 1) :=
    Int.le_of_lt (Int.pow_pos (by decide))
  have hmul := Int.mul_le_mul_of_nonneg_right hcast' hr
  have hpow : (2 : Int) ^ ceilDepth n * (2 : Int) ^ (width - 1) =
      (2 : Int) ^ (width + ceilDepth n - 1) := by
    rw [← Int.pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  constructor <;> omega

/-- Source stage population: pairs plus at most one delayed singleton. -/
theorem stage_counts (n : Nat) :
    n / 2 + n % 2 = (n + 1) / 2 ∧ n % 2 ≤ 1 := by omega

/-- Every active input lane has an in-range parent and its original pair slot. -/
theorem stage_assignment (n lane : Nat) (h : lane < n) :
    lane / 2 < (n + 1) / 2 ∧
    lane = 2 * (lane / 2) + lane % 2 ∧ lane % 2 < 2 := by omega

/-- Parent and pair slot are unique, so equal payloads cannot hide duplication. -/
theorem stage_assignment_unique (lane parent slot : Nat) (hs : slot < 2)
    (h : lane = 2 * parent + slot) : parent = lane / 2 ∧ slot = lane % 2 := by
  omega

/-- Combinational inputs of a source adder or, for the last odd lane, a Delay. -/
def pair (n : Nat) (x : Nat → Int) (lane : Nat) : Int :=
  x (2 * lane) + if 2 * lane + 1 < n then x (2 * lane + 1) else 0

theorem pair_sum (n : Nat) (x : Nat → Int) :
    sumFirst ((n + 1) / 2) (pair n x) = sumFirst n x := by
  match n with
  | 0 => simp [sumFirst]
  | 1 => simp [sumFirst, pair]
  | n + 2 =>
    have hm : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    rw [hm, sumFirst]
    have htail : (fun lane => pair (n + 2) x (lane + 1)) =
        pair n (fun lane => x (lane + 2)) := by
      funext lane
      simp only [pair]
      have hleft : 2 * (lane + 1) = 2 * lane + 2 := by omega
      simp only [hleft]
      have htest : 2 * lane + 2 + 1 < n + 2 ↔ 2 * lane + 1 < n := by omega
      simp only [htest]
    rw [htail, pair_sum n (fun lane => x (lane + 2))]
    simp [pair, sumFirst, Int.add_assoc, Nat.add_assoc]
termination_by n
decreasing_by omega

/-- Every generated node uses its own finite shift registers at this stage. -/
def stage (n d : Nat) (x : Nat → Nat → Int) (lane t : Nat) : Int :=
  Pipeline.delay d 0 (fun s => pair n (fun i => x i s) lane) t

theorem stage_add (n d : Nat) (x : Nat → Nat → Int) (lane t : Nat)
    (h : 2 * lane + 1 < n) :
    stage n d x lane t =
      Pipeline.delay d 0 (fun s => x (2 * lane) s + x (2 * lane + 1) s) t := by
  simp [stage, pair, h]

theorem stage_singleton (n d : Nat) (x : Nat → Nat → Int) (lane t : Nat)
    (h : ¬ 2 * lane + 1 < n) :
    stage n d x lane t = Pipeline.delay d 0 (x (2 * lane)) t := by
  simp [stage, pair, h]

theorem stage_sum (n d : Nat) (x : Nat → Nat → Int) (t : Nat) :
    sumFirst ((n + 1) / 2) (fun lane => stage n d x lane t) =
      Pipeline.delay d 0 (fun s => sumFirst n (fun lane => x lane s)) t := by
  simp only [stage, Pipeline.delay_eq]
  by_cases hd : d ≤ t
  · simp only [hd, ↓reduceIte]
    exact pair_sum n _
  · simp only [hd, ↓reduceIte]
    exact sumFirst_zero _

/--
Actual adjacent-pairing recurrence. The singleton base case is a wire; each
nontrivial stage consists of full-precision AddSub nodes or a singleton Delay.
The zero-lane branch is a total-model sentinel, outside the supported public domain.
-/
def execute (n d : Nat) (x : Nat → Nat → Int) (t : Nat) : Int :=
  if h : n ≤ 1 then
    if n = 0 then 0 else x 0 t
  else execute ((n + 1) / 2) d (stage n d x) t
termination_by n
decreasing_by omega

theorem execute_step (n d : Nat) (x : Nat → Nat → Int) (t : Nat)
    (h : ¬ n ≤ 1) :
    execute n d x t = execute ((n + 1) / 2) d (stage n d x) t := by
  rw [execute]
  simp only [h, ↓reduceDIte]

/-- All child additions and every per-stage delay compose to an exact delayed sum. -/
theorem execute_delay (n : Nat) (hn : 0 < n) (d : Nat)
    (x : Nat → Nat → Int) (t : Nat) :
    execute n d x t =
      Pipeline.delay (ceilDepth n * d) 0
        (fun s => sumFirst n (fun lane => x lane s)) t := by
  by_cases h : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst n
    simp [execute, ceilDepth, sumFirst]
  · have hm : 0 < (n + 1) / 2 := by omega
    rw [execute_step n d x t h,
      execute_delay ((n + 1) / 2) hm d (stage n d x) t]
    have hf : (fun s => sumFirst ((n + 1) / 2)
        (fun lane => stage n d x lane s)) =
        Pipeline.delay d 0 (fun s => sumFirst n (fun lane => x lane s)) := by
      funext s
      exact stage_sum n d x s
    rw [hf, Pipeline.delay_add, ceilDepth_step n h]
    simp [Nat.add_mul]
termination_by n
decreasing_by omega

/-- Complete child contract: arbitrary positive size, latency, lanes and clocks. -/
theorem execute_correct (n : Nat) (hn : 0 < n) (d : Nat)
    (x : Nat → Nat → Int) (t : Nat) :
    execute n d x t =
      if ceilDepth n * d ≤ t then
        sumFirst n (fun lane => x lane (t - ceilDepth n * d))
      else 0 := by
  rw [execute_delay n hn d x t, Pipeline.delay_eq]

theorem execute_delivery (n : Nat) (hn : 0 < n) (d : Nat)
    (x : Nat → Nat → Int) (event : Nat) :
    execute n d x (event + ceilDepth n * d) =
      sumFirst n (fun lane => x lane event) := by
  rw [execute_delay n hn d x _]
  exact Pipeline.delay_delivery _ _ _ _

theorem execute_startup (n : Nat) (hn : 0 < n) (d : Nat)
    (x : Nat → Nat → Int) (t : Nat) (h : t < ceilDepth n * d) :
    execute n d x t = 0 := by
  rw [execute_correct n hn d x t]
  simp [show ¬ ceilDepth n * d ≤ t by omega]

theorem execute_one (d : Nat) (x : Nat → Nat → Int) (t : Nat) :
    execute 1 d x t = x 0 t := by simp [execute]

theorem execute_combinational (n : Nat) (hn : 0 < n)
    (x : Nat → Nat → Int) (t : Nat) :
    execute n 0 x t = sumFirst n (fun lane => x lane t) := by
  simp [execute_correct n hn]

/-- Every finite prefix agrees with the same unbounded register execution. -/
theorem execute_prefix (n : Nat) (hn : 0 < n) (d : Nat)
    (x y : Nat → Nat → Int) (t : Nat)
    (h : ∀ lane s, lane < n → s ≤ t → x lane s = y lane s) :
    execute n d x t = execute n d y t := by
  rw [execute_correct n hn d x t, execute_correct n hn d y t]
  split
  · apply sumFirst_congr
    intro lane hlane
    exact h lane _ hlane (by omega)
  · rfl

/-- The odd singleton receives the second stage's service, not an early bypass. -/
theorem odd_lane_witness :
    execute 3 1 (fun lane t => if lane = 2 ∧ t = 0 then 7 else 0) 1 = 0 ∧
    execute 3 1 (fun lane t => if lane = 2 ∧ t = 0 then 7 else 0) 2 = 7 := by
  simp [execute_correct 3 (by decide), ceilDepth, sumFirst]

theorem zero_latency_witness :
    execute 3 0 (fun lane _ => if lane = 0 then 5 else if lane = 1 then -2 else 4) 0 = 7 := by
  rw [execute_combinational 3 (by decide)]
  decide

end Tree

end CasperLean.LastTap
