import Std

/-! Exact natural-number realization of the source's ceil(log2(n)) widths. -/

namespace Casper.AddrBramVacc

/-- Least exponent whose power of two can contain `n` positions. -/
def nextPowerWidth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

def nextPowerPeriod (n : Nat) : Nat := 2 ^ nextPowerWidth n

theorem nextPowerPeriod_positive (n : Nat) : 0 < nextPowerPeriod n :=
  Nat.two_pow_pos _

theorem nextPowerPeriod_ge (n : Nat) : n ≤ nextPowerPeriod n := by
  unfold nextPowerPeriod nextPowerWidth
  by_cases h : n ≤ 1
  · simpa only [ite_eq_left h, Nat.pow_zero] using h
  · simp only [h, ↓reduceIte]
    have hp : n - 1 < 2 ^ ((n - 1).log2 + 1) := Nat.lt_log2_self
    omega

theorem nextPowerWidth_minimal (n k : Nat) (h : n ≤ 2 ^ k) : nextPowerWidth n ≤ k := by
  unfold nextPowerWidth
  by_cases hn : n ≤ 1
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hp : n - 1 ≠ 0 := by omega
    have hlt : n - 1 < 2 ^ k := by omega
    have hl : (n - 1).log2 < k := (Nat.log2_lt hp).mpr hlt
    omega

/-- This least-power characterization is the resolved integer meaning of ceil(log2(n)). -/
theorem nextPowerWidth_exact (n : Nat) :
    n ≤ 2 ^ nextPowerWidth n ∧ ∀ k, k < nextPowerWidth n → 2 ^ k < n := by
  constructor
  · exact nextPowerPeriod_ge n
  · intro k hk
    by_cases h : 2 ^ k < n
    · exact h
    · have hn : n ≤ 2 ^ k := by omega
      have hw := nextPowerWidth_minimal n k hn
      omega

theorem pulseCounterPeriod_gt (span : Nat) : span < nextPowerPeriod (span + 1) := by
  have h := nextPowerPeriod_ge (span + 1)
  omega

theorem pulseCounter_storage_exact (span count : Nat) (hcount : count ≤ span) :
    count % nextPowerPeriod (span + 1) = count := by
  have hp := pulseCounterPeriod_gt span
  exact Nat.mod_eq_of_lt (by omega)

/-- The natural pulse counter transition is exactly its finite-width wrapping transition. -/
theorem pulseCounter_next_storage_exact (span count : Nat) (rising armed : Bool)
    (hcount : count ≤ span) :
    (if rising then 0 else if armed && decide (count ≠ span) then count + 1 else count) %
        nextPowerPeriod (span + 1) =
      (if rising then 0 else if armed && decide (count ≠ span) then count + 1 else count) := by
  apply pulseCounter_storage_exact
  split
  · omega
  · split
    · rename_i hgate
      simp at hgate
      omega
    · exact hcount

theorem nextPowerWidth_examples :
    nextPowerWidth 7 = 3 ∧ nextPowerWidth 8 = 3 ∧ nextPowerWidth 16 = 4 ∧
    nextPowerPeriod 7 = 8 ∧ nextPowerPeriod 16 = 16 := by decide

end Casper.AddrBramVacc
