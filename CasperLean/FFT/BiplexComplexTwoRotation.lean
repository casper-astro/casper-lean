/- Complex decoding of the actual stage-two packed rotation. -/
import CasperLean.FFT.BiplexComplexTwoNumerical

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The special coefficient selected by the actual stage-two mux. -/
def biplexTwoCoefficient (select : ℕ) : ℂ := if select=0 then 1 else -Complex.I

/-- Exact saturation displacement of the rotated imaginary component. -/
def biplexTwoRotationError (p : TwiddleP) (select word lane : ℕ) : ℂ :=
  if select=0 then 0 else biplexRatComplex 0
    (biplexTwoNegateError p.inputBitWidth p.binPtIn
      (ofBits true p.inputBitWidth (field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane))))

/-- This is a machine identity, including the minimum-negative endpoint. -/
theorem biplexStageTwoNow_complex (p : TwiddleP) (select word lane : ℕ)
    (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn
        (biplexStageTwoNow p select word).bits lane =
      biplexTwoCoefficient select * biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn word lane +
        biplexTwoRotationError p select word lane := by
  have hr := biplexStageTwoNow_real_field p select word lane hl
  have hi := biplexStageTwoNow_imag_field p select word lane hl
  unfold biplexPackedComplex biplexComponent
  rw [hr,hi]
  by_cases hs : select=0
  · simp [hs,biplexTwoCoefficient,biplexTwoRotationError]
  · simp only [hs,↓reduceIte,biplexDecode_fit .saturate _ _ hw]
    have hd := biplexTwoNegate_dyadic p.inputBitWidth p.binPtIn
      (ofBits true p.inputBitWidth (field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane)))
    apply Complex.ext
    · simp [biplexTwoCoefficient,biplexTwoRotationError,hs,biplexRatComplex]
    · simpa [biplexTwoCoefficient,biplexTwoRotationError,hs,biplexRatComplex] using
        congrArg (fun r : ℚ => (r:ℝ)) hd

/-- The source rotation contributes at most one imaginary least-significant bit.
No overflow premise is required because the actual source negator saturates. -/
theorem biplexTwoRotationError_bound (p : TwiddleP) (select word lane : ℕ)
    (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    ‖biplexTwoRotationError p select word lane‖ ≤ ((2:ℚ)^(-p.binPtIn):ℝ) := by
  have hf := field_lt (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane)
  have hfield : field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane)<2^p.inputBitWidth := by
    simpa [List.getD, List.getElem?_replicate, show 2*lane<2*p.nInputs by omega] using hf
  have hz := ofBits_signed_bounds p.inputBitWidth _ hw hfield
  have he := biplexTwoNegateError_bound p.inputBitWidth p.binPtIn _ hz
  by_cases hs : select=0
  · simp only [biplexTwoRotationError,hs,↓reduceIte,norm_zero]
    positivity
  · simpa [biplexTwoRotationError,hs] using
      biplexRatComplex_norm_box 0 _ 0 ((2:ℚ)^(-p.binPtIn)) (by simp) he

end Casper.FFT
