import CasperLean.Contracts.CmacWindow

namespace Casper.Contracts.Cmac

/-- Literal control register topology of the selected CMAC: two sync registers,
a3-bit resettable counter, and one registered equality comparison. -/
structure Control where
  count : BitVec 3
  sync0 : Bool
  sync1 : Bool
  reset : Bool
  deriving DecidableEq, Repr

def coldControl : Control := ⟨0,false,false,false⟩

def controlStep (q : Control) (sync : Bool) : Control :=
  ⟨if q.sync1 then 0 else q.count+1,sync,q.sync0,decide (q.count=0)⟩

def controlRun (sync : Nat → Bool) : Nat → Control
  | 0 => coldControl
  | t+1 => controlStep (controlRun sync t) (sync t)

/-- Every sync history, not just the qualified cold pulse, follows the exact
source control recurrence. Sync does not reset the counter until two registers. -/
theorem control_equations (sync : Nat → Bool) (t : Nat) :
    (controlRun sync (t+1)).count =
      (if (controlRun sync t).sync1 then 0 else (controlRun sync t).count+1) ∧
    (controlRun sync (t+1)).reset = decide ((controlRun sync t).count=0) := by
  exact ⟨rfl,rfl⟩

theorem sync_two_clocks (sync : Nat → Bool) (t : Nat) :
    (controlRun sync (t+2)).sync1 = sync t := by rfl

/-- The existing emitted fixture uses its single cold sync at clock9. -/
def coldSync (t : Nat) : Bool := decide (t=9)

theorem cold_counter_base : (controlRun coldSync 12).count = 0 := by decide +kernel

theorem cold_sync_finished (n : Nat) : (controlRun coldSync (12+n)).sync1 = false := by
  rw [show 12+n=(10+n)+2 by omega,sync_two_clocks]
  have h : 10+n ≠ 9 := by omega
  simp [coldSync,h]

/-- Full unbounded periodic control state, derived from the initialized counter
and delayed sync rather than assuming a schedule. -/
theorem cold_counter_phase (n : Nat) :
    (controlRun coldSync (12+n)).count = BitVec.ofNat 3 n := by
  induction n with
  | zero => exact cold_counter_base
  | succ n ih =>
    rw [show 12+(n+1)=(12+n)+1 by omega,controlRun,controlStep]
    simp only [cold_sync_finished,Bool.false_eq_true,ite_false,ih]
    exact BitVec.ofNat_add_ofNat n 1

theorem cold_reset_phase (n : Nat) :
    (controlRun coldSync (13+n)).reset = decide (n%8=0) := by
  rw [show 13+n=(12+n)+1 by omega,controlRun,controlStep]
  simp only [cold_counter_phase]
  congr 1
  apply propext
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    simpa using hh
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa using h

/-- The accumulator starts a new eight-product window at13+8f. -/
theorem cold_reset_true (f : Nat) :
    (controlRun coldSync (13+8*f)).reset = true := by
  rw [cold_reset_phase]
  simp

/-- All seven intervening steps are additions, including arbitrary data words. -/
theorem cold_reset_quiet (f j : Nat) (hj : 0<j ∧ j<8) :
    (controlRun coldSync (13+8*f+j)).reset = false := by
  rw [show 13+8*f+j=13+(8*f+j) by omega,cold_reset_phase]
  have h : j%8 ≠ 0 := by omega
  simp [h]

/-- The public mux selects the just-completed window eight clocks after its
starting reset, before resetting the accumulator with that clock's product. -/
theorem completed_reset (f : Nat) :
    (controlRun coldSync (21+8*f)).reset = true := by
  rw [show 21+8*f=13+8*(f+1) by omega]
  exact cold_reset_true (f+1)

end Casper.Contracts.Cmac
