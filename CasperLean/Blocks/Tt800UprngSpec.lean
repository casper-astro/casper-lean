import CasperLean.Blocks.Tt800Uprng

/-! Independent public history specification.

The abstract generator stores only its injection sequence. Its recurrence uses
lags 17 and 24; it does not execute the circuit registers, `step`, or `run`.
Control histories are defined separately from source state. `referenceState`
is a representation relation giving each physical register its history value.
-/
namespace Casper.Blocks.Tt800Uprng

def delayValue {α : Type} (zero : α) (f : Nat → α) (delay time : Nat) : α :=
  if delay ≤ time then f (time - delay) else zero

def historyBank {α : Type} {n : Nat} (zero : α) (f : Nat → α)
    (offset time : Nat) : Fin n → α :=
  fun i => delayValue zero f (offset + (i.val + 1)) time

def risingSpec (input : Nat → Input) (t : Nat) : Bool :=
  (input t).ld && !(delayValue false (fun n => (input n).ld) 1 t)

def bootstrapSpec (t : Nat) : Bool := decide (0 < t ∧ t ≤ 25)

def extensionSpec (input : Nat → Input) : Nat → Bool
  | 0 => false
  | t + 1 =>
      if delayValue false (risingSpec input) 24 t then false
      else if risingSpec input t then true else extensionSpec input t

def enableSpec (input : Nat → Input) : Nat → Bool
  | 0 => false
  | t + 1 => bootstrapSpec t || (input t).ld || extensionSpec input t

/-- The primitive seed recurrence; loading is level-sensitive on every clock. -/
def lfsrSpec (initialSeed : Word) (input : Nat → Input) : Nat → Word
  | 0 => initialSeed
  | t + 1 => if (input t).ld then (input t).seed
             else fibonacci (lfsrSpec initialSeed input t)

def feedbackValue (w : Nat → Word) (t : Nat) : Word :=
  (delayValue 0 w 17 t ^^^ (delayValue 0 w 24 t >>> 1)) ^^^
    selectedTwist (delayValue 0 w 24 t)

/-- Abstract 25-word recurrence, with arbitrary reseeding histories.
The lag-17 argument is the 7-ahead term of the 25-word recurrence. -/
def injectionSpec (initialSeed : Word) (input : Nat → Input) (time : Nat) : Word :=
  match time with
  | 0 => 0
  | t + 1 =>
      if enableSpec input t then lfsrSpec initialSeed input t
      else
        let ahead := if 17 ≤ t then injectionSpec initialSeed input (t - 17) else 0
        let old := if 24 ≤ t then injectionSpec initialSeed input (t - 24) else 0
        (ahead ^^^ (old >>> 1)) ^^^ selectedTwist old
termination_by time
decreasing_by all_goals omega

def outputSpec (initialSeed : Word) (input : Nat → Input) (t : Nat) : Word :=
  temper (delayValue 0 (injectionSpec initialSeed input) 26 t)

/-- Clock identity of the generator sample at the public output.
`none` labels initial pipeline fill only; there is no physical valid port. -/
def outputOrigin (t : Nat) : Option Nat :=
  if 26 ≤ t then some (t - 26) else none

def referenceState (initialSeed : Word) (input : Nat → Input) (t : Nat) : State where
  lfsr := lfsrSpec initialSeed input t
  previousLd := delayValue false (fun n => (input n).ld) 1 t
  bootstrapDelay := historyBank false (fun _ => true) 0 t
  bootstrap := bootstrapSpec t
  edgeDelay := historyBank false (risingSpec input) 0 t
  extension := extensionSpec input t
  seedEnable := enableSpec input t
  injected := injectionSpec initialSeed input t
  delay15 := historyBank 0 (injectionSpec initialSeed input) 0 t
  delay7 := historyBank 0 (injectionSpec initialSeed input) 15 t
  tapDelay := delayValue 0 (injectionSpec initialSeed input) 16 t
  shifted := delayValue 0 (injectionSpec initialSeed input) 23 t >>> 1
  twistMux := selectedTwist (delayValue 0 (injectionSpec initialSeed input) 23 t)
  feedback := feedbackValue (injectionSpec initialSeed input) t
  temperDelay := delayValue 0 (injectionSpec initialSeed input) 23 t
  temperAnd := (delayValue 0 (injectionSpec initialSeed input) 23 t <<< 7) &&& temperMaskB
  temperFirstReg := temperFirst (delayValue 0 (injectionSpec initialSeed input) 24 t)
  temperSecondDelay := temperFirst (delayValue 0 (injectionSpec initialSeed input) 25 t)
  temperSecondAnd := (temperFirst (delayValue 0 (injectionSpec initialSeed input) 25 t) <<< 15) &&& temperMaskC
  u := outputSpec initialSeed input t

@[simp] theorem delayValue_zero {α : Type} (zero : α) (f : Nat → α) (t : Nat) :
    delayValue zero f 0 t = f t := by simp [delayValue]

@[simp] theorem delayValue_succ {α : Type} (zero : α) (f : Nat → α) (d t : Nat) :
    delayValue zero f (d + 1) (t + 1) = delayValue zero f d t := by
  simp [delayValue]

theorem delayValue_startup {α : Type} (zero : α) (f : Nat → α)
    (d t : Nat) (h : t < d) : delayValue zero f d t = zero := by
  simp [delayValue, Nat.not_le.mpr h]

theorem delayValue_delivery {α : Type} (zero : α) (f : Nat → α) (d t : Nat) :
    delayValue zero f d (t + d) = f t := by simp [delayValue]

theorem historyBank_initial {α : Type} {n : Nat} (zero : α) (f : Nat → α)
    (offset : Nat) : historyBank (n := n) zero f offset 0 = fun _ => zero := by
  funext i
  apply delayValue_startup
  omega

theorem shiftBank_history {α : Type} {n : Nat} (zero : α) (f : Nat → α)
    (offset t : Nat) :
    shiftBank (delayValue zero f offset t) (historyBank (n := n) zero f offset t) =
      historyBank zero f offset (t + 1) := by
  funext i
  simp only [shiftBank, historyBank]
  split
  next h =>
    simp only [h, Nat.zero_add]
    exact (delayValue_succ zero f offset t).symm
  next h =>
    have hi : i.val - 1 + 1 = i.val := by omega
    simp only [hi]
    rw [← Nat.add_assoc, delayValue_succ]

theorem bootstrapSpec_initial : bootstrapSpec 0 = false := by decide

theorem bootstrapSpec_step (t : Nat) :
    boolRegister true true (delayValue false (fun _ => true) 25 t) (bootstrapSpec t) =
      bootstrapSpec (t + 1) := by
  by_cases h : 25 ≤ t <;>
    simp [boolRegister, delayValue, h, bootstrapSpec] <;> omega

theorem lfsrSpec_load (initialSeed : Word) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    lfsrSpec initialSeed input (t + 1) = (input t).seed := by simp [lfsrSpec, h]

theorem lfsrSpec_advance (initialSeed : Word) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = false) :
    lfsrSpec initialSeed input (t + 1) = fibonacci (lfsrSpec initialSeed input t) := by
  simp [lfsrSpec, h]

theorem injectionSpec_initial (initialSeed : Word) (input : Nat → Input) :
    injectionSpec initialSeed input 0 = 0 := by rw [injectionSpec]

theorem injectionSpec_step (initialSeed : Word) (input : Nat → Input) (t : Nat) :
    injectionSpec initialSeed input (t + 1) =
      if enableSpec input t then lfsrSpec initialSeed input t
      else feedbackValue (injectionSpec initialSeed input) t := by
  rw [injectionSpec]
  rfl

theorem enabled_after_load (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) : enableSpec input (t + 1) = true := by
  simp [enableSpec, h]

end Casper.Blocks.Tt800Uprng
