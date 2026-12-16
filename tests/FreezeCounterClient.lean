import CasperLean.Candidates

open Casper.HW Casper.Blocks.FreezeCounter

-- One public import exposes the total word contract and the independent
-- arbitrary-history contract, without private elaboration context.
example (w : Nat) (inp : Nat → Nat → Option TV) (p t : Nat) :
    execute w inp p t = Contract w (inp 1) (inp 2) p t :=
  execute_contract w inp p t

example (w : Nat) (en rst : Nat → Bool) (p t : Nat) :
    execute w (inputs en rst) p t = BooleanContract w en rst p t :=
  boolean_contract w en rst p t

example (w : Nat) (en rst : Nat → Bool) (t : Nat) (hr : rst t = true) :
    execute w (inputs en rst) 2 t = some (bit false) ∧
    execute w (inputs en rst) 1 (t+1) = some (word w 0) ∧
    execute w (inputs en rst) 3 (t+1) = some (bit false) :=
  reset_priority w en rst t hr

example (w k : Nat) (hk : k < capacity w) :
    execute w (inputs (fun _ => true) (fun _ => false)) 1 k = some (word w k) :=
  (productive_execution w k hk).1

-- Completion intentionally exposes zero, not the last address.
example : execute 5 (inputs (fun _ => true) (fun _ => false)) 1 32 = some (word 5 0) :=
  (completion_execution 5).1

example : execute 0 (inputs (fun _ => true) (fun _ => false)) 2 0 = some (bit true) :=
  zero_width_execution.1

example (w : Nat) (en rst : Nat → Bool) (start : Nat)
    (nr : ∀ k, start ≤ k → rst k = false)
    (service : ∀ bound, ∃ k, bound ≤ k ∧ en k = true) :
    ∃ t, start ≤ t ∧ execute w (inputs en rst) 3 t = some (bit true) :=
  eventual_completion w en rst start nr service

example (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (last : (epochClocks en rst t).length + 1 = 2^w)
    (he : en t = true) (hr : rst t = false) :
    execute w (inputs en rst) 1 (t+1) = some (word w 0) ∧
    execute w (inputs en rst) 2 (t+1) = some (bit false) ∧
    execute w (inputs en rst) 3 (t+1) = some (bit true) :=
  (last_write_boundary w en rst t last he hr).2.2.2

example (w : Nat) (en rst : Nat → Bool) (t u : Nat)
    (hd : execute w (inputs en rst) 3 t = some (bit true))
    (htu : t ≤ u) (nr : ∀ j, t ≤ j → j < u → rst j = false) :
    execute w (inputs en rst) 1 u = some (word w 0) :=
  ((completed_epoch w en rst t hd).2.2 u htu nr).1

example : execute 5 (inputs (fun _ => true) (fun _ => false)) 1 31 = some (word 5 31) :=
  (default_pass 31).1
