import Std

/-! Both descramblers qualify the existing delayed read pulse with a sticky
register driven by the matching sync output (D = EN = sync_out, init = 0).
These histories are indexed at RAM request time. The circuit proofs account
for the one or two pipeline registers before the physical gate. -/
namespace Casper.XengDescrambleGate

def pending (start sync : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => if start t then false else if sync t then true else pending start sync t

def armed (start sync : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => armed start sync t || (start t && pending start sync t)

theorem before_sync (start sync : Nat → Bool) (t : Nat)
    (quiet : ∀ k < t, sync k = false) :
    armed start sync t = false ∧ pending start sync t = false := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨a, p⟩ := ih (fun k hk => quiet k (by omega))
    simp [armed, pending, a, p, quiet t (by omega)]

theorem stays_armed (start sync : Nat → Bool) (t n : Nat)
    (h : armed start sync t = true) : armed start sync (t + n) = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp [armed, ih]

theorem after_start (start sync : Nat → Bool) (t n : Nat)
    (hs : start t = true) (hp : pending start sync t = true) :
    armed start sync (t + 1 + n) = true := by
  apply stays_armed
  simp [armed, hs, hp]

end Casper.XengDescrambleGate
