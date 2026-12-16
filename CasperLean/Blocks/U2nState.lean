import CasperLean.Mathlib

/-!
Finite, zero-initialized register banks underlying the represented u2n circuit.
Clock edges always advance the bank. `none` is a missing input word, not a clock
enable; it is admitted and shifted just like a present word. Initialization of
non-memory primitive pipelines is a declared resolved-model convention.
-/
namespace Casper.U2n

abbrev Signal := Nat → Option Nat

/-- The denotation of a fixed delay, with present zero during initial fill. -/
def delaySignal (d : Nat) (x : Signal) (t : Nat) : Option Nat :=
  if t < d then some 0 else x (t - d)

/-- Physical register positions, numbered from the input toward the output. -/
abbrev Registers (d : Nat) := Fin d → Option Nat

def initialRegisters (d : Nat) : Registers d := fun _ => some 0

/-- All registers sample the preceding pre-edge state simultaneously. -/
def shiftRegisters {d : Nat} (s : Registers d) (v : Option Nat)
    (i : Fin d) : Option Nat :=
  if h : i.val = 0 then v else s ⟨i.val - 1, by omega⟩

/-- Operational execution is a recursive fold of actual finite register states. -/
def runRegisters (d : Nat) (x : Signal) : Nat → Registers d
  | 0 => initialRegisters d
  | t + 1 => shiftRegisters (runRegisters d x t) (x t)

@[simp] theorem runRegisters_initial (d : Nat) (x : Signal) :
    runRegisters d x 0 = initialRegisters d := rfl

theorem runRegisters_step (d : Nat) (x : Signal) (t : Nat) :
    runRegisters d x (t + 1) = shiftRegisters (runRegisters d x t) (x t) := rfl

/-- Every register's closed-form history, for arbitrary time, size and input.
The theorem is proved from the recursive state transition, not assumed of it. -/
theorem register_history (d : Nat) (x : Signal) (t : Nat) (i : Fin d) :
    runRegisters d x t i = if t ≤ i.val then some 0 else x (t - 1 - i.val) := by
  induction t generalizing i with
  | zero => simp [runRegisters, initialRegisters]
  | succ t ih =>
    rw [runRegisters]
    by_cases hi : i.val = 0
    · simp [shiftRegisters, hi]
    · simp only [shiftRegisters, dif_neg hi]
      rw [ih]
      dsimp only
      by_cases ht : t + 1 ≤ i.val
      · have hp : t ≤ i.val - 1 := by omega
        simp [ht, hp]
      · have hp : ¬ t ≤ i.val - 1 := by omega
        simp only [if_neg ht, if_neg hp]
        congr 1
        omega

/-- The zero-size register vector has no positions and is uniquely determined. -/
theorem registers_zero_unique (s : Registers 0) : s = initialRegisters 0 := by
  funext i
  exact Fin.elim0 i

@[simp] theorem delaySignal_zero (x : Signal) (t : Nat) :
    delaySignal 0 x t = x t := by
  simp [delaySignal]

theorem delaySignal_before (d : Nat) (x : Signal) (t : Nat) (ht : t < d) :
    delaySignal d x t = some 0 := by
  simp [delaySignal, ht]

theorem delaySignal_after (d : Nat) (x : Signal) (t : Nat) (ht : d ≤ t) :
    delaySignal d x t = x (t - d) := by
  simp [delaySignal, show ¬t < d by omega]

/-- Every input clock is delivered at its exact clock offset, including `none`. -/
theorem delaySignal_delivery (d : Nat) (x : Signal) (t : Nat) :
    delaySignal d x (t + d) = x t := by
  rw [delaySignal_after d x (t + d) (by omega)]
  congr 1
  omega

theorem delaySignal_initial (d : Nat) (x : Signal) :
    delaySignal d x 0 = if d = 0 then x 0 else some 0 := by
  by_cases hd : d = 0
  · simp [hd]
  · have hp : 0 < d := by omega
    simp [delaySignal, hd, hp]

theorem delaySignal_initial_pos (d : Nat) (x : Signal) (hd : 0 < d) :
    delaySignal d x 0 = some 0 := by
  exact delaySignal_before d x 0 hd

/-- One new register and one new clock leave the same preceding-stage sample. -/
theorem delaySignal_step (d : Nat) (x : Signal) (t : Nat) :
    delaySignal (d + 1) x (t + 1) = delaySignal d x t := by
  by_cases ht : t < d
  · have hs : t + 1 < d + 1 := by omega
    simp [delaySignal, ht, hs]
  · have hs : ¬t + 1 < d + 1 := by omega
    simp only [delaySignal, if_neg ht, if_neg hs]
    congr 1
    omega

/-- The denotational delay output is the terminal register of the operational
finite state machine, including every startup time and every absent input. -/
theorem delaySignal_eq_registers (d : Nat) (hd : 0 < d) (x : Signal) (t : Nat) :
    delaySignal d x t = runRegisters d x t ⟨d - 1, by omega⟩ := by
  rw [register_history]
  dsimp only
  by_cases ht : t < d
  · have hi : t ≤ d - 1 := by omega
    simp [delaySignal, ht, hi]
  · have hi : ¬t ≤ d - 1 := by omega
    simp only [delaySignal, if_neg ht, if_neg hi]
    congr 1
    omega

/-- Composition adds clock latency, with exactly the same present-zero fill. -/
theorem delaySignal_add (a b : Nat) (x : Signal) (t : Nat) :
    delaySignal (a + b) x t = delaySignal a (delaySignal b x) t := by
  simp only [delaySignal]
  by_cases ha : t < a
  · have hab : t < a + b := by omega
    simp [ha, hab]
  · by_cases hab : t < a + b
    · have hb : t - a < b := by omega
      simp [ha, hab, hb]
    · have hb : ¬t - a < b := by omega
      simp only [if_neg ha, if_neg hab, if_neg hb]
      congr 1
      omega

theorem delaySignal_comp (a b : Nat) (x : Signal) :
    delaySignal a (delaySignal b x) = delaySignal (a + b) x := by
  funext t
  exact (delaySignal_add a b x t).symm

/-- State at clock `t` only uses input clocks strictly before `t`. -/
theorem runRegisters_congr_prefix (d : Nat) (x y : Signal) (t : Nat)
    (h : ∀ k < t, x k = y k) : runRegisters d x t = runRegisters d y t := by
  funext i
  rw [register_history, register_history]
  by_cases ht : t ≤ i.val
  · simp [ht]
  · simp only [if_neg ht]
    exact h (t - 1 - i.val) (by omega)

/-- Different infinite extensions of the same finite history have identical
operational states everywhere through the history's endpoint. -/
theorem runRegisters_prefix_consistency (d : Nat) (x y : Signal) (T t : Nat)
    (ht : t ≤ T) (h : ∀ k < T, x k = y k) :
    runRegisters d x t = runRegisters d y t := by
  apply runRegisters_congr_prefix
  intro k hk
  exact h k (by omega)

/-- Delayed outputs through `T` depend only on input values through `T`.
The non-strict bound also covers the zero-delay bypass. -/
theorem delaySignal_prefix_consistency (d : Nat) (x y : Signal) (T t : Nat)
    (ht : t ≤ T) (h : ∀ k ≤ T, x k = y k) :
    delaySignal d x t = delaySignal d y t := by
  by_cases hd : t < d
  · simp [delaySignal, hd]
  · simp only [delaySignal, if_neg hd]
    exact h (t - d) (by omega)

/-- A finite history is represented by its exact prefix with absent extension. -/
def prefixSignal (x : Signal) (T : Nat) : Signal :=
  fun t => if t < T then x t else none

theorem runRegisters_prefix_execution (d : Nat) (x : Signal) (T t : Nat)
    (ht : t ≤ T) : runRegisters d (prefixSignal x T) t = runRegisters d x t := by
  apply runRegisters_prefix_consistency d _ _ T t ht
  intro k hk
  simp [prefixSignal, hk]

theorem delaySignal_prefix_execution (d : Nat) (x : Signal) (T t : Nat)
    (ht : t < T) : delaySignal d (prefixSignal x T) t = delaySignal d x t := by
  apply delaySignal_prefix_consistency d _ _ t t (by omega)
  intro k hk
  simp [prefixSignal, show k < T by omega]

/-- An ordinary write-enabled memory transition. In u2n the enable is the
literal Boolean zero; this definition exposes that internal obligation. -/
def memoryWrite {α β : Type} [DecidableEq α] (image : α → β) (enabled : Bool)
    (address : α) (value : β) : α → β :=
  if enabled then fun query => if query = address then value else image query else image

@[simp] theorem memoryWrite_disabled {α β : Type} [DecidableEq α]
    (image : α → β) (address : α) (value : β) :
    memoryWrite image false address value = image := rfl

def runMemory {α β : Type} [DecidableEq α] (image : α → β)
    (enabled : Nat → Bool) (address : Nat → α) (value : Nat → β) : Nat → α → β
  | 0 => image
  | t + 1 => memoryWrite (runMemory image enabled address value t)
      (enabled t) (address t) (value t)

/-- The hardwired-zero write port leaves the entire memory invariant for all
time, independent of addresses or data, without assuming any output contract. -/
theorem runMemory_readOnly {α β : Type} [DecidableEq α]
    (image : α → β) (address : Nat → α) (value : Nat → β) (t : Nat) :
    runMemory image (fun _ => false) address value t = image := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change memoryWrite (runMemory image (fun _ => false) address value t)
      false (address t) (value t) = image
    rw [memoryWrite_disabled, ih]

theorem runMemory_readOnly_read {α β : Type} [DecidableEq α]
    (image : α → β) (address : Nat → α) (value : Nat → β) (t : Nat) (query : α) :
    runMemory image (fun _ => false) address value t query = image query := by
  rw [runMemory_readOnly]

end Casper.U2n
