/- Explicit numerical conditions and residual bounds for the local source converters. -/
import CasperLean.FFT.BiplexDecodedRecurrence

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact integer entering the final converter, after dynamic normalization if used. -/
def biplexOutputInput (p : ButterflyP) (shift : ℕ) (z : ℤ) : ℤ :=
  if p.bitgrowth then z else if p.hardcodeShifts then z else biplexNormInteger p (shift=1) z

def biplexOutputInputBp (p : ButterflyP) : ℤ :=
  if p.bitgrowth then p.binPtIn else if p.hardcodeShifts then butterflyStaticShiftBp p else p.binPtIn+1

def biplexOutputWidth (p : ButterflyP) : ℕ := p.inputBitWidth+if p.bitgrowth then 1 else 0

/-- Precisely the remaining final-converter no-overflow obligation. -/
def BiplexOutputRepresentable (p : ButterflyP) (q : BusConvertQuant) (shift : ℕ) (z : ℤ) : Prop :=
  BiplexSignedRange (biplexOutputWidth p)
    (requant q.mode (biplexOutputInput p shift z) (biplexOutputInputBp p) p.binPtIn)

/-- One formula for the actual residual of all three source output modes. -/
theorem biplexOutputResidual_eq (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) (shift : ℕ) (z : ℤ) :
    biplexOutputResidual p q o shift z=
      biplexDyadic p.binPtIn
        (biplexDecoded o q.mode (biplexOutputWidth p) (biplexOutputInputBp p) p.binPtIn (biplexOutputInput p shift z))-
      biplexDyadic (biplexOutputInputBp p) (biplexOutputInput p shift z) := by
  rw [biplexDyadic_error]
  unfold biplexOutputResidual biplexOutputWidth biplexOutputInputBp biplexOutputInput
  split_ifs <;> simp_all

/-- Once the explicit final range is established, truncation costs less than
one output LSB. This is a bound on the actual local output residual. -/
theorem biplexOutputResidual_truncate (p : ButterflyP) (o : Ovf) (shift : ℕ) (z : ℤ)
    (hw : 0<p.inputBitWidth) (hr : BiplexOutputRepresentable p .truncate shift z) :
    -(2:ℚ)^(-p.binPtIn)<biplexOutputResidual p .truncate o shift z ∧
      biplexOutputResidual p .truncate o shift z≤0 := by
  rw [biplexOutputResidual_eq]
  exact biplexDyadic_truncate_error o _ _ _ _
    (by unfold biplexOutputWidth; omega) hr

/-- The actual nontruncating output quantizer costs at most half an output LSB
when the specified source integer is representable after requantization. -/
theorem biplexOutputResidual_nearest (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (hq : q.mode≠.truncate) (shift : ℕ) (z : ℤ) (hw : 0<p.inputBitWidth)
    (hr : BiplexOutputRepresentable p q shift z) :
    -(2:ℚ)^(-p.binPtIn)/2≤biplexOutputResidual p q o shift z ∧
      biplexOutputResidual p q o shift z≤(2:ℚ)^(-p.binPtIn)/2 := by
  rw [biplexOutputResidual_eq]
  exact biplexDyadic_nearest_error o q.mode hq _ _ _ _
    (by unfold biplexOutputWidth; omega) hr

/-- Representability and actual dyadic divisibility remove the final residual. -/
theorem biplexOutputResidual_zero (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ) (z : ℤ) (hw : 0<p.inputBitWidth)
    (hr : BiplexOutputRepresentable p q shift z)
    (hd : biplexQuantDen (biplexOutputInputBp p) p.binPtIn ∣ biplexOutputInput p shift z) :
    biplexOutputResidual p q o shift z=0 := by
  rw [biplexOutputResidual_eq]
  rw [biplexDyadic_encoded_exact o q.mode _ _ _ _ (by unfold biplexOutputWidth; omega) hr hd]
  exact sub_self _

/-- Table conversion has the same explicit no-overflow boundary; its full-width
complex product has already been proved exact, so only this converter needs it. -/
theorem biplexTableResidual_truncate (p : TwiddleP) (o : Ovf) (coefficient b i : ℕ)
    (hr : BiplexSignedRange (p.inputBitWidth+1)
      (requant .truncate (biplexTableInteger p coefficient b i) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn)) :
    -(2:ℚ)^(-p.binPtIn)<biplexTableResidual p .truncate o coefficient b i ∧
      biplexTableResidual p .truncate o coefficient b i≤0 := by
  unfold biplexTableResidual
  rw [←biplexDyadic_error]
  exact biplexDyadic_truncate_error o _ _ _ _ (by omega) hr

theorem biplexTableResidual_nearest (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (hq : q.mode≠.truncate) (coefficient b i : ℕ)
    (hr : BiplexSignedRange (p.inputBitWidth+1)
      (requant q.mode (biplexTableInteger p coefficient b i) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn)) :
    -(2:ℚ)^(-p.binPtIn)/2≤biplexTableResidual p q o coefficient b i ∧
      biplexTableResidual p q o coefficient b i≤(2:ℚ)^(-p.binPtIn)/2 := by
  unfold biplexTableResidual
  rw [←biplexDyadic_error]
  exact biplexDyadic_nearest_error o q.mode hq _ _ _ _ (by omega) hr

end Casper.FFT
