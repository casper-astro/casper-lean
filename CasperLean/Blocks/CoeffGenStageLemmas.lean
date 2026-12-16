/- Arithmetic facts for the FFT stage's in-order coefficient sequence. -/
import CasperLean.Blocks.CoeffGenTableGenerator

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source FFT stage requests consecutive coefficients, starting at zero. -/
def coeffGenStageCoeffs (stage : ℕ) : List ℤ :=
  (List.range (2^(stage-1))).map fun i : ℕ => (i : ℤ)

/-- General consecutive coefficient vector, useful before the stage's power-of-two substitution. -/
def coeffGenConsecutive (n : ℕ) : List ℤ := (List.range n).map fun i : ℕ => (i : ℤ)

@[simp] theorem coeffGenConsecutive_length (n : ℕ) : (coeffGenConsecutive n).length = n := by
  simp [coeffGenConsecutive]

@[simp] theorem coeffGenConsecutive_get (n i : ℕ) (hi : i<n) :
    (coeffGenConsecutive n)[i]! = (i : ℤ) := by
  unfold coeffGenConsecutive
  rw [getElem!_pos _ i (by simpa using hi)]
  simp only [List.getElem_map,List.getElem_range]

/-- The source tests equal successive differences; this verifies the actual finite list test. -/
theorem coeffGenConsecutive_inorder (n : ℕ) :
    (List.range (n-3)).all (fun i0 =>
      id (coeffGenConsecutive n)[i0+1+1]! - id (coeffGenConsecutive n)[i0+1]! ==
        id (coeffGenConsecutive n)[i0+1]! - id (coeffGenConsecutive n)[i0+1-1]!) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i<n-3 := List.mem_range.mp hi
  have h0 : i+1-1=i := by omega
  have h1 : i+1<n := by omega
  have h2 : i+1+1<n := by omega
  have h3 : i<n := by omega
  simp only [id,h0,coeffGenConsecutive_get n _ h1,coeffGenConsecutive_get n _ h2,
    coeffGenConsecutive_get n _ h3,beq_iff_eq]
  omega

/-- First, second, and last entries give the initializer's exact phase and denominator. -/
theorem coeffGenConsecutive_phase (n : ℕ) (hn : 2≤n) :
    (coeffGenConsecutive n)[0]! = 0 ∧ (coeffGenConsecutive n)[1]! = 1 ∧
    (coeffGenConsecutive n)[n-1]! = (n-1 : ℕ) ∧
    (coeffGenConsecutive n)[n-1]! +
      ((coeffGenConsecutive n)[1]! - (coeffGenConsecutive n)[0]!) -
        (coeffGenConsecutive n)[0]! = (n : ℤ) := by
  simp only [coeffGenConsecutive_get n 0 (by omega),coeffGenConsecutive_get n 1 (by omega),
    coeffGenConsecutive_get n (n-1) (by omega),Nat.cast_zero,Nat.cast_one,true_and]
  omega

@[simp] theorem coeffGenStageCoeffs_eq (stage : ℕ) :
    coeffGenStageCoeffs stage = coeffGenConsecutive (2^(stage-1)) := rfl

/-- For stage≥2 the vector is nonempty and has at least two entries. -/
theorem coeffGenStageCoeffs_length (stage : ℕ) (hs : 2 ≤ stage) :
    (coeffGenStageCoeffs stage).length = 2^(stage-1) ∧ 2≤(coeffGenStageCoeffs stage).length := by
  simp only [coeffGenStageCoeffs_eq,coeffGenConsecutive_length]
  constructor
  · trivial
  · have hpow : (2:ℕ)^1 ≤ 2^(stage-1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow

/-- The stage's cycle is twice its coefficient count, so its actual table fraction is one. -/
theorem coeffGenStage_multiple (fft stage : ℕ) (hs : 1 ≤ stage) (hf : stage ≤ fft) :
    (((2^(fft-(fft-stage)) : ℤ) : ℚ) / ((2^(stage-1) : ℕ) : ℚ)) = 2 := by
  have hsub : fft-(fft-stage)=stage := by omega
  have hs' : stage=stage-1+1 := by omega
  rw [hsub,hs',pow_succ]
  push_cast
  have hp : (2:ℚ)^(stage-1) ≠ 0 := by positivity
  field_simp


/-- The source's rational power-of-two check accepts every positive power. -/
theorem coeffGen_log2Pow2_pow (k : ℕ) : log2Pow2 ((2^k : ℕ) : ℚ) = some (k : ℤ) := by
  have ht : ((2:ℤ)^k).toNat = (2:ℕ)^k := by norm_cast
  simp [log2Pow2,ht,Nat.log2_two_pow]

/-- Exactly two is the source's stage fraction of one bit. -/
theorem coeffGen_log2Pow2_two : log2Pow2 (2 : ℚ) = some 1 := by
  norm_num [log2Pow2]

end Casper.Blocks
