import CasperLean.Fixed.SyncDelay.Mask

namespace Casper.Fixed.SyncDelay

/-- The right-shift loop, including its accumulator. For a nonnegative integer
    a shift right by one is quotient by two. -/
def shiftLoop (remaining width : Nat) : Nat :=
  if remaining > 0 then shiftLoop (remaining / 2) (width + 1) else width
termination_by remaining
decreasing_by omega

/-- Exponent of the normalized two-output log2 decomposition, with zero separate. -/
def exponent (d : Nat) := if d = 0 then 0 else d.log2 + 1

theorem shiftLoop_exact (d w : Nat) : shiftLoop d w = w + exponent d := by
  induction d using Nat.strongRecOn generalizing w with
  | ind d ih =>
    rw [shiftLoop]
    by_cases hz : d = 0
    · simp [hz, exponent]
    rw [ite_eq_left (by omega), ih (d / 2) (by omega)]
    unfold exponent
    rw [Nat.log2_def d]
    split <;> split <;> omega

theorem normalized_exponent (d e : Nat) (hd : 0 < d) :
    exponent d = e + 1 ↔ 2^e ≤ d ∧ d < 2^(e+1) := by
  unfold exponent
  rw [ite_eq_right (by omega), Nat.succ.injEq, Nat.log2_eq_iff (by omega)]

def bitWidth (c : Config) : Nat :=
  if c.delayLen > 0 then
    max 2 (match c.storage with
      | .integer => shiftLoop c.delayLen 0
      | .floating => exponent c.delayLen)
  else 2

theorem exact_width (c : Config) : bitWidth c = max 2 (c.delayLen.log2 + 1) := by
  rcases c with ⟨k, d, en, prog⟩
  cases k <;> cases d <;> simp [bitWidth, shiftLoop_exact, exponent, Nat.log2_zero]

/-- CASPER-355. Minimality as well as capacity, for both numeric paths. -/
theorem width_le_iff (c : Config) (b : Nat) :
    bitWidth c ≤ b ↔ 2 ≤ b ∧ c.delayLen < 2^b := by
  rw [exact_width]
  by_cases h : c.delayLen = 0
  · have hp : 0 < 2^b := Nat.pow_pos (by decide)
    rw [h, Nat.log2_zero]
    omega
  rw [← Nat.log2_lt h]
  omega

theorem load_capacity (c : Config) : 2 ≤ bitWidth c ∧ c.delayLen < 2 ^ bitWidth c :=
  (width_le_iff c _).mp (Nat.le_refl _)

theorem power_boundary (k : Storage) (en prog : Bool) (n : Nat) (h : 2 ≤ n) :
    bitWidth ⟨k, 2^n, en, prog⟩ = n+1 := by
  rw [exact_width]
  change max 2 ((2^n : Nat).log2 + 1) = n+1
  rw [Nat.log2_two_pow]
  omega

/-- The unchanged SLX takes a computed ceil(log2(DelayLen+1)) from its host.
    If that computation returns n on a power of two, the load is out of range. -/
def savedWidth (hostCeil : Nat) := max 2 hostCeil

/-- SID 237 applies the two-bit floor even for host results zero and one. -/
theorem saved_width_exact (host : Nat) : savedWidth host = max 2 host := rfl

theorem saved_rounding_gap (k : Storage) (n : Nat) (h : 2 ≤ n) :
    ¬ (2^n < 2^savedWidth n : Prop) ∧
    2^n < 2^bitWidth ⟨k, 2^n, false, false⟩ := by
  rw [power_boundary k false false n h, show savedWidth n = n by unfold savedWidth; omega]
  exact ⟨Nat.lt_irrefl _, Nat.pow_lt_pow_right (by decide) (by omega)⟩

end Casper.Fixed.SyncDelay
