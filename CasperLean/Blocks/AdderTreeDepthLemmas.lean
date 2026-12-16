/- Stage-count arithmetic for the actual pairwise adder-tree generator. -/
import CasperLean.Blocks.AdderTree

namespace Casper.Blocks

/-- The generator's logarithm formula is the least exponent covering the inputs. -/
theorem ceilLog2_eq_clog (n : ℕ) : ceilLog2 n = Nat.clog 2 n := by
  by_cases hn : n ≤ 1
  · simp [ceilLog2,hn,Nat.clog_of_right_le_one hn]
  · have hp : n-1 ≠ 0 := by omega
    have hlo := Nat.pow_log_le_self 2 hp
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (n-1)
    simp only [ceilLog2,hn,↓reduceIte,Nat.log2_eq_log_two]
    apply Nat.le_antisymm
    · have h : 2^(Nat.log 2 (n-1)) < n := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2:ℕ))).mpr h
      omega
    · apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr
      omega

/-- Pairing and carrying the odd operand reduces tree depth by one. -/
theorem ceilLog2_half (n : ℕ) (hn : 1 < n) :
    ceilLog2 n = ceilLog2 (n/2+n%2) + 1 := by
  rw [ceilLog2_eq_clog,ceilLog2_eq_clog,
    Nat.clog_of_one_lt (by decide : 1 < (2:ℕ)) hn]
  congr 2
  omega

theorem adderTree_nextCount_pos (n : ℕ) (hn : 0 < n) : 0 < n/2+n%2 := by omega

theorem adderTree_nextCount_lt (n : ℕ) (hn : 1 < n) : n/2+n%2 < n := by omega

theorem ceilLog2_le_iff (n k : ℕ) : ceilLog2 n ≤ k ↔ n ≤ 2^k := by
  rw [ceilLog2_eq_clog,Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))]

end Casper.Blocks
