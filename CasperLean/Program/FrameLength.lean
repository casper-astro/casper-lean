import CasperLean.Mathlib
namespace Casper.Program
/-- Number of accepted words in a completed, nonempty frame, including its end. -/
def lengthError (n : ℕ) : Bool := decide ((n-1)%8 != 3)

theorem length_ok_iff (n : ℕ) (hn : 0<n) : lengthError n=false ↔ n%8=4 := by
  simp [lengthError];omega

theorem length_ok_bounded (n : ℕ) (h : 0<n ∧ n≤8) : lengthError n=false ↔ n=4 := by
  rw [length_ok_iff n h.1];omega

theorem length_alias : lengthError 12=false := by decide
end Casper.Program
