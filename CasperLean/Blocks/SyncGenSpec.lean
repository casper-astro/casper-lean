/-
  Independent clocked specification of sync_gen.

  The three delivered controls are unsigned 32-bit words.  The selected
  threshold is unsigned after initialization. Selector LSB zero chooses the
  unsigned constant, and selector LSB value one chooses the entire unsigned variable
  word.  The comparator tests `threshold <= counter` and registers through a
  flip-flop inhibiting strict overshoots during counter reset, so constant
  periods and two-step manual resets remain bit-identical while dynamic
  reductions of `sync_period_var` below the running counter wrap immediately.
  Both manual sync and the final output are rising-edge observations.

  This module contains no netlist, primitive evaluator, or circuit runner.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Bool.Basic
import Lean.Elab.Tactic.Omega

namespace Casper.Blocks.SyncGen

def modulus : Nat := 2 ^ 32

abbrev Word := Fin modulus

def unsignedMin : Int := 0
def unsignedMax : Int := 4294967295

/-- The integer presented by the model's unsigned 32-bit Constant primitive. -/
def saturate32 (raw : Int) : Int := max unsignedMin (min unsignedMax raw)

/-- Controls delivered to the fabric on one clock. -/
structure Inputs where
  sync : Word
  syncPeriodSel : Word
  syncPeriodVar : Word
  deriving DecidableEq, Repr

def lsb (w : Word) : Bool := decide (w.val % 2 = 1)

/-- Mux data input zero is the constant; data input one is the variable word. -/
def threshold (raw : Int) (x : Inputs) : Int :=
  if lsb x.syncPeriodSel then (x.syncPeriodVar.val : Int) else saturate32 raw

def thresholds (raw : Int) (xs : Nat → Inputs) (t : Nat) : Int :=
  threshold raw (xs t)

/-- A delay with the typed-zero startup convention used by the primitive model. -/
def previous (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => a t

def rise (a : Nat → Bool) (t : Nat) : Bool := a t && !(previous a t)

/-- The executable drawing delays the full sync word.  Its LSB bridge yields
this input-side Boolean event stream. -/
def manualEdges (xs : Nat → Inputs) (t : Nat) : Bool :=
  rise (fun u => lsb (xs u).sync) t

/-- The two arithmetic/control registers of the independent recurrence. -/
structure Regs where
  q : Nat
  bcmp : Bool
  deriving DecidableEq, Repr

def initialRegs : Regs := ⟨0, false⟩

/-- Counter reset has priority over increment; During reset only exact matches propagate. -/
def tick (threshold : Int) (manual : Bool) (s : Regs) : Regs :=
  let reset := s.bcmp || manual
  { q := if reset then 0 else (s.q + 1) % modulus
    bcmp := !(reset && decide (threshold < (s.q : Int))) && decide (threshold ≤ (s.q : Int)) }

def regs (threshold : Nat → Int) (manual : Nat → Bool) : Nat → Regs
  | 0 => initialRegs
  | t + 1 => tick (threshold t) (manual t) (regs threshold manual t)

def resetAt (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) : Bool :=
  (regs threshold manual t).bcmp || manual t

def pulse (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) : Bool :=
  rise (resetAt threshold manual) t

def specRegs (raw : Int) (xs : Nat → Inputs) (t : Nat) : Regs :=
  regs (thresholds raw xs) (manualEdges xs) t

def specReset (raw : Int) (xs : Nat → Inputs) (t : Nat) : Bool :=
  resetAt (thresholds raw xs) (manualEdges xs) t

def specPulse (raw : Int) (xs : Nat → Inputs) (t : Nat) : Bool :=
  pulse (thresholds raw xs) (manualEdges xs) t

theorem modulus_pos : 0 < modulus := by decide
theorem modulus_gt_one : 1 < modulus := by decide

theorem saturate32_lower (raw : Int) : unsignedMin ≤ saturate32 raw := by
  unfold saturate32
  exact le_max_left unsignedMin (min unsignedMax raw)

theorem saturate32_upper (raw : Int) : saturate32 raw ≤ unsignedMax := by
  unfold saturate32
  exact max_le (show unsignedMin ≤ unsignedMax by decide) (min_le_left unsignedMax raw)

theorem saturate32_exact (raw : Int)
    (lower : unsignedMin ≤ raw) (upper : raw ≤ unsignedMax) :
    saturate32 raw = raw := by
  simp [saturate32, min_eq_right upper, max_eq_right lower]

theorem saturate32_low (raw : Int) (low : raw ≤ unsignedMin) :
    saturate32 raw = unsignedMin := by
  have upper : raw ≤ unsignedMax := le_trans low (by decide)
  simp [saturate32, min_eq_right upper, max_eq_left low]

theorem saturate32_high (raw : Int) (high : unsignedMax ≤ raw) :
    saturate32 raw = unsignedMax := by
  simp [saturate32, min_eq_left high, max_eq_right (show unsignedMin ≤ unsignedMax by decide)]

theorem threshold_fixed (raw : Int) (x : Inputs) (sel : lsb x.syncPeriodSel = false) :
    threshold raw x = saturate32 raw := by simp [threshold, sel]

theorem threshold_variable (raw : Int) (x : Inputs) (sel : lsb x.syncPeriodSel = true) :
    threshold raw x = (x.syncPeriodVar.val : Int) := by simp [threshold, sel]

@[simp] theorem previous_zero (a : Nat → Bool) : previous a 0 = false := rfl
@[simp] theorem previous_succ (a : Nat → Bool) (t : Nat) :
    previous a (t + 1) = a t := rfl

@[simp] theorem rise_zero (a : Nat → Bool) : rise a 0 = a 0 := by
  simp [rise, previous]

theorem rise_succ (a : Nat → Bool) (t : Nat) :
    rise a (t + 1) = (a (t + 1) && !(a t)) := rfl

@[simp] theorem regs_zero (threshold : Nat → Int) (manual : Nat → Bool) :
    regs threshold manual 0 = initialRegs := rfl

theorem regs_succ (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    regs threshold manual (t + 1) =
      tick (threshold t) (manual t) (regs threshold manual t) := rfl

theorem q_succ (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    (regs threshold manual (t + 1)).q =
      if resetAt threshold manual t then 0
      else ((regs threshold manual t).q + 1) % modulus := rfl

theorem bcmp_succ (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    (regs threshold manual (t + 1)).bcmp =
      (!(resetAt threshold manual t && decide (threshold t < ((regs threshold manual t).q : Int))) &&
        decide (threshold t ≤ ((regs threshold manual t).q : Int))) := rfl

theorem q_bound (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    (regs threshold manual t).q < modulus := by
  cases t with
  | zero => exact modulus_pos
  | succ t =>
      rw [q_succ]
      split
      · exact modulus_pos
      · exact Nat.mod_lt _ modulus_pos

@[simp] theorem resetAt_zero (threshold : Nat → Int) (manual : Nat → Bool) :
    resetAt threshold manual 0 = manual 0 := by
  simp [resetAt, regs, initialRegs]

@[simp] theorem pulse_zero (threshold : Nat → Int) (manual : Nat → Bool) :
    pulse threshold manual 0 = manual 0 := by
  simp [pulse]

theorem pulse_iff (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    pulse threshold manual t = true ↔
      resetAt threshold manual t = true ∧ previous (resetAt threshold manual) t = false := by
  simp [pulse, rise]

theorem reset_priority (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat)
    (reset : resetAt threshold manual t = true) :
    (regs threshold manual (t + 1)).q = 0 := by
  simp [q_succ, reset]

theorem no_consecutive_pulses (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat)
    (high : pulse threshold manual t = true) :
    pulse threshold manual (t + 1) = false := by
  have reset := (pulse_iff threshold manual t).mp high |>.1
  simp [pulse, rise, previous, reset]

@[simp] theorem spec_initial_pulse (raw : Int) (xs : Nat → Inputs) :
    specPulse raw xs 0 = lsb (xs 0).sync := by
  simp [specPulse, manualEdges]

theorem spec_counter_bound (raw : Int) (xs : Nat → Inputs) (t : Nat) :
    (specRegs raw xs t).q < modulus := q_bound _ _ _

end Casper.Blocks.SyncGen
