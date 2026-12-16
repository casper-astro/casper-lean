import CasperLean.Contracts.CmacWindow

namespace Casper.Contracts.Vacc

/-- Selected pulse extender: count saturates at eight by disabling increment.
A rising new_acc resets the counter, with reset taking priority. -/
structure Control where
  count : BitVec 4
  previous : Bool
  deriving DecidableEq, Repr

def valid (q : Control) : Bool := decide (q.count.toNat < 8)

def controlStep (q : Control) (newAcc : Bool) : Control :=
  ⟨if newAcc && !q.previous then 0 else if valid q then q.count+1 else q.count,
    newAcc⟩

def controlRun (newAcc : Nat → Bool) : Nat → Control
  | 0 => ⟨0,false⟩
  | t+1 => controlStep (controlRun newAcc t) (newAcc t)

/-- Arbitrary-history control contract; reset priority is explicit. -/
theorem control_equations (newAcc : Nat → Bool) (t : Nat) :
    (controlRun newAcc (t+1)).previous = newAcc t ∧
    (controlRun newAcc (t+1)).count =
      if newAcc t && !(controlRun newAcc t).previous then 0
      else if valid (controlRun newAcc t) then (controlRun newAcc t).count+1
      else (controlRun newAcc t).count := by exact ⟨rfl,rfl⟩

/-- The source initializes count zero, so valid is already high before a trigger. -/
theorem startup_valid (newAcc : Nat → Bool) : valid (controlRun newAcc 0) = true := rfl

def scheduled (t : Nat) : Bool := decide (9≤t ∧ (t-9)%32=0)

theorem scheduled_periodic (t : Nat) (ht : 9≤t) : scheduled (t+32)=scheduled t := by
  have h32 : 9≤t+32 := by omega
  have hd : t+32-9=(t-9)+32 := by omega
  simp [scheduled,ht,h32,hd]

theorem control_periodic (t : Nat) :
    controlRun scheduled (42+t) = controlRun scheduled (10+t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have hin : scheduled (42+t) = scheduled (10+t) := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        scheduled_periodic (10+t) (by omega)
    simp [controlRun,ih,hin,Nat.add_assoc]

theorem control_epoch (f j : Nat) :
    controlRun scheduled (10+32*f+j) = controlRun scheduled (10+j) := by
  induction f with
  | zero => simp
  | succ f ih =>
    have h := control_periodic (32*f+j)
    have h1 : 10+32*(f+1)+j = 42+(32*f+j) := by omega
    have h2 : 10+(32*f+j) = 10+32*f+j := by omega
    rw [h1,h,h2,ih]

theorem phase_table : ∀ j : Fin 32,
    valid (controlRun scheduled (10+j.val)) = decide (j.val<8) := by decide +kernel

/-- Exact valid schedule, proved for all epochs rather than a finite trace. -/
theorem valid_epoch (f : Nat) (j : Fin 32) :
    valid (controlRun scheduled (10+32*f+j.val)) = decide (j.val<8) := by
  rw [control_epoch]
  exact phase_table j

end Casper.Contracts.Vacc
