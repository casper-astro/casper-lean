/- The source stage-two saturating negator differs from exact rotation only at
its signed minimum endpoint. No coefficient or ideal-ROM identity is used. -/
import CasperLean.FFT.BiplexComplexTwoFields

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact endpoint selected by the source saturating negator. -/
theorem biplexTwoNegate_endpoint (w : ℕ) (z : ℤ) (hz : BiplexSignedRange w z) :
    fit .saturate true w (-z) = if z = -(2:ℤ)^(w-1) then (2:ℤ)^(w-1)-1 else -z := by
  obtain ⟨hlo,hhi⟩ := hz
  have hpos : (0:ℤ)<2^(w-1) := by positivity
  simp only [fit,lo,hi,↓reduceIte]
  split_ifs <;> omega

/-- Saturation displaces exact negation by minus one integer unit only at
minimum negative input. -/
theorem biplexTwoNegate_displacement (w : ℕ) (z : ℤ) (hz : BiplexSignedRange w z) :
    fit .saturate true w (-z)+z = if z = -(2:ℤ)^(w-1) then -1 else 0 := by
  rw [biplexTwoNegate_endpoint w z hz]
  split_ifs <;> omega

/-- Physical displacement in the retained source binary point. -/
def biplexTwoNegateError (w : ℕ) (bp z : ℤ) : ℚ :=
  biplexDyadic bp (fit .saturate true w (-z)+z)

theorem biplexTwoNegateError_endpoint (w : ℕ) (bp z : ℤ) (hz : BiplexSignedRange w z) :
    biplexTwoNegateError w bp z =
      if z = -(2:ℤ)^(w-1) then -(2:ℚ)^(-bp) else 0 := by
  unfold biplexTwoNegateError
  rw [biplexTwoNegate_displacement w z hz]
  split_ifs <;> simp [biplexDyadic]

theorem biplexTwoNegateError_bound (w : ℕ) (bp z : ℤ) (hz : BiplexSignedRange w z) :
    |biplexTwoNegateError w bp z| ≤ (2:ℚ)^(-bp) := by
  rw [biplexTwoNegateError_endpoint w bp z hz]
  split_ifs
  · simp
  · simp only [abs_zero]
    positivity

theorem biplexTwoNegate_dyadic (w : ℕ) (bp z : ℤ) :
    biplexDyadic bp (fit .saturate true w (-z)) =
      -biplexDyadic bp z + biplexTwoNegateError w bp z := by
  simp [biplexTwoNegateError,biplexDyadic]
  ring

end Casper.FFT
