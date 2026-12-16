/- Exact separation of shifted FFT coefficient error and quantization allowance. -/
import CasperLean.FFT.BiplexShiftedCoefficientBudget
import CasperLean.FFT.FftBiplexShiftedRangeClosedForm

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed Finset

/-- The actual stage budget sum consists of its rounding/endpoint allowance
and the generated coefficient discrepancies weighted by predecessor ranges.
The two non-table stages are accounted for separately; no ROM estimate is
assumed. The table sum indexes exactly stages three through N. -/
theorem biplexShiftedStageBudget_sum (p : BiplexCoreP) (r : ℝ) (N : ℕ) (hN : 2≤N) :
    (∑ k ∈ range N, biplexShiftedStageBudget p r (k+1))=
      ((3*(N : ℝ)-1)/2)*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)+
      (1/2 : ℝ)*∑ k ∈ range (N-2),
        biplexShiftedCoefficientMax p (k+3)*biplexShiftedRange p r (k+2) := by
  induction N,hN using Nat.le_induction with
  | base => norm_num [sum_range_succ,biplexShiftedStageBudget]; ring
  | succ n hn ih =>
    rw [sum_range_succ,ih,show n+1-2=(n-2)+1 by omega,sum_range_succ]
    simp only [biplexShiftedStageBudget,show n+1≠1 by omega,show n+1≠2 by omega,
      ↓reduceIte,show n+1-1=n by omega,show n-2+3=n+1 by omega,
      show n-2+2=n by omega,Nat.cast_add,Nat.cast_one]
    ring

/-- Closed sum of the actual conservative predecessor range allowances at
all table stages. This is an algebraic recurrence identity, not a bound on
an ideal unit-magnitude coefficient. -/
theorem biplexShiftedRange_table_sum (p : BiplexCoreP) (r : ℝ) (m : ℕ) :
    (∑ k ∈ range m, biplexShiftedRange p r (k+2))=
      (9/2 : ℝ)*((3/2 : ℝ)^m-1)*(r+3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ))-
      3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)*(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,biplexShiftedRange_closed]
    simp only [pow_succ,Nat.cast_add,Nat.cast_one]
    ring

private theorem bst_range_nonneg (p : BiplexCoreP) (r : ℝ) (hr : 0≤r) (k : ℕ) :
    0≤biplexShiftedRange p r k := by
  induction k with
  | zero => simpa [biplexShiftedRange] using hr
  | succ k ih => simp only [biplexShiftedRange]; positivity

/-- A scalar certificate on the actual finite generated coefficient maxima
bounds the complete stage sum. The discrepancy premise remains on those
real source words, not on an assumed stage-output or ideal-ROM equality. -/
theorem biplexShiftedStageBudget_sum_le (p : BiplexCoreP) (r δ : ℝ)
    (hr : 0≤r) (N : ℕ) (hN : 2≤N)
    (hδ : ∀ stage : ℕ, 3 ≤ stage → stage ≤ N → biplexShiftedCoefficientMax p stage≤δ) :
    (∑ k ∈ range N, biplexShiftedStageBudget p r (k+1))≤
      ((3*(N : ℝ)-1)/2)*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)+
      (δ/2)*((9/2 : ℝ)*((3/2 : ℝ)^(N-2)-1)*
        (r+3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ))-
          3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)*((N-2 : ℕ) : ℝ)) := by
  have hs : (∑ k ∈ range (N-2),
      biplexShiftedCoefficientMax p (k+3)*biplexShiftedRange p r (k+2))≤
      δ*∑ k ∈ range (N-2), biplexShiftedRange p r (k+2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    exact mul_le_mul_of_nonneg_right (hδ (k+3) (by omega) (by omega))
      (bst_range_nonneg p r hr (k+2))
  rw [biplexShiftedRange_table_sum] at hs
  rw [biplexShiftedStageBudget_sum p r N hN]
  nlinarith

end Casper.FFT
