import CasperLean.Contracts.VaccControl

namespace Casper.Contracts.Vacc

/-- Eight-register feedback state: the selected source's two adder clocks and
six clocks of read-first memory feedback. This is a grounded block model;
source/vendor-to-model implementation correspondence is a separate obligation. -/
abbrev State := Fin 8 → BitVec 16

def injected (q : State) (x : BitVec 12) (clear : Bool) : BitVec 16 :=
  BitVec.ofInt 16 x.toInt + if clear then 0 else q 7

def step (q : State) (x : BitVec 12) (clear : Bool) : State :=
  fun i => if h : i.val=0 then injected q x clear else q ⟨i.val-1,by omega⟩

def run (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) : Nat → State
  | 0 => initial
  | t+1 => step (run input newAcc initial t) (input t) (valid (controlRun newAcc t))

def output (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) (t : Nat) : BitVec 16 :=
  (run input newAcc initial t) 7

/-- Exact arbitrary-history finite-word feedback law, proved from actual state. -/
theorem feedback_equation (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) (t : Nat) :
    output input newAcc initial (t+8) = BitVec.ofInt 16 (input t).toInt +
      if valid (controlRun newAcc t) then 0 else output input newAcc initial t := by rfl

/-- Before feedback fills, every output is the initialized zero word. -/
theorem output_startup (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) :
    ∀ t : Fin 8, output input newAcc initial t.val=initial ⟨7-t.val,by omega⟩ := by
  intro t
  fin_cases t <;> rfl

/-- Independent integer sum at stride eight, reset by control at the same input
clock. Its arithmetic does not use finite accumulator state. -/
def history (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) (t : Nat) : Int :=
  if h : t<8 then (initial ⟨7-t,by omega⟩).toInt else
    (input (t-8)).toInt +
      if valid (controlRun newAcc (t-8)) then 0 else history input newAcc initial (t-8)
termination_by t

/-- Every clock, including reset/retrigger and startup, has exact modular value. -/
theorem arbitrary_history (input : Nat → BitVec 12) (newAcc : Nat → Bool) (initial : State) (t : Nat) :
    output input newAcc initial t = BitVec.ofInt 16 (history input newAcc initial t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t<8
    · rw [history,dite_eq_left ht]
      simpa using output_startup input newAcc initial ⟨t,ht⟩
    · have heq : t=(t-8)+8 := by omega
      rw [history,dite_eq_right ht]
      conv_lhs => rw [heq,feedback_equation]
      cases hv : valid (controlRun newAcc (t-8)) <;>
        simp [hv,ih (t-8) (by omega),BitVec.ofInt_add]

end Casper.Contracts.Vacc
