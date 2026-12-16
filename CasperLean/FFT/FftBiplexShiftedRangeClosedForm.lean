/- Closed scalar guards for the conservative fully shifted source range.
No coefficient approximation or observed internal-value premise is introduced. -/
import CasperLean.FFT.FftBiplexShiftedRangeConditions

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact solution of the source-format magnitude allowance recurrence. The
factor 3/2 comes from the conservative stored-coefficient norm bound of two,
not from an asserted ideal unit-magnitude coefficient. -/
theorem biplexShiftedRange_closed (p : BiplexCoreP) (r : ℝ) (k : ℕ) :
    biplexShiftedRange p r k=
      (3/2 : ℝ)^k*(r+3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ))-
        3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ) := by
  induction k with
  | zero => simp [biplexShiftedRange]
  | succ k ih => rw [biplexShiftedRange,ih,pow_succ]; ring

/-- Maximum terminal predecessor allowance satisfying both actual table and
output-converter guards. It can be negative for a format with insufficient
headroom; no feasibility is silently assumed. -/
noncomputable def biplexShiftedTerminalLimit (p : BiplexCoreP) : ℝ :=
  min (biplexMixedTableInputLimit p 2)
    (((2*((2 : ℤ)^(p.inputBitWidth-1)-2) : ℝ)*
      ((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)-
      ((2 : ℚ)^(-biplexCoreBinPt p) : ℝ))/3)

/-- Explicit permitted initial complex magnitude for the terminal source
format guards. This is a conservative range radius, not a numerical FFT
approximation error bound. -/
noncomputable def biplexShiftedInputRadius (p : BiplexCoreP) : ℝ :=
  (biplexShiftedTerminalLimit p+3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ))/
    (3/2 : ℝ)^(p.FFTSize-1)-3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)

/-- The explicit input radius is precisely the terminal recurrence bound. -/
theorem biplexShiftedRange_le_radius_iff (p : BiplexCoreP) (r : ℝ) :
    r≤biplexShiftedInputRadius p ↔
      biplexShiftedRange p r (p.FFTSize-1)≤biplexShiftedTerminalLimit p := by
  have ha : 0<(3/2 : ℝ)^(p.FFTSize-1) := pow_pos (by norm_num) _
  rw [biplexShiftedInputRadius,le_sub_iff_add_le,le_div_iff₀ ha,biplexShiftedRange_closed]
  constructor <;> intro h <;> nlinarith

/-- A nonnegative input bound below this explicit radius generates the full
terminal safe-format certificate. The original positive-width guard remains
explicit, and all coefficient/data clocks stay in the consuming range proof. -/
theorem biplexShiftedRangeSafe_iff_radius (p : BiplexCoreP) (r : ℝ) :
    BiplexShiftedRangeSafe p r ↔
      0≤r ∧ 1<p.inputBitWidth ∧ r≤biplexShiftedInputRadius p := by
  rw [biplexShiftedRange_le_radius_iff]
  constructor
  · intro h
    refine ⟨h.input_nonneg,h.width,?_⟩
    unfold biplexShiftedTerminalLimit
    apply le_min h.table
    have ho := h.output
    push_cast at ho ⊢
    nlinarith
  · rintro ⟨hr,hw,hlim⟩
    unfold biplexShiftedTerminalLimit at hlim
    have h := le_min_iff.mp hlim
    refine ⟨hr,hw,h.1,?_⟩
    have ho := h.2
    push_cast at ho ⊢
    nlinarith

/-- The conservative radius admits even a zero-radius input exactly when the
accumulated one-LSB allowances fit the source terminal threshold. -/
theorem biplexShiftedInputRadius_nonneg_iff (p : BiplexCoreP) :
    0≤biplexShiftedInputRadius p ↔
      3*((2 : ℚ)^(-biplexCoreBinPt p) : ℝ)*((3/2 : ℝ)^(p.FFTSize-1)-1)≤
        biplexShiftedTerminalLimit p := by
  rw [biplexShiftedRange_le_radius_iff,biplexShiftedRange_closed]
  ring_nf

end Casper.FFT
