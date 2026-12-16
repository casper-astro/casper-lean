/- Actual local output conversion, in integer and physical fixed-point units. -/
import CasperLean.FFT.BiplexDecodedArithmetic

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source component before its final output conversion, for either unregistered
normalization path. The static packed mask has no effect on declared fields. -/
theorem biplexScaledConvert_decoded (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (wo : ℕ) (bi : ℤ) (down : Bool) (a b port i : ℕ)
    (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true wo (field (List.replicate (4*p.nInputs) wo)
      (biplexConvertNow
        (List.replicate (4*p.nInputs) (busConvertUniformLane (butterflyArithmeticBWidth p+1)
          wo bi p.binPtIn true true q o))
        (if down then biplexConcatNow p a b%2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
          else biplexConcatNow p a b)).bits (port*(2*p.nInputs)+i))=
      biplexDecoded o q.mode wo bi p.binPtIn (biplexArithmeticInteger p a b port i) := by
  have hj : port*(2*p.nInputs)+i<4*p.nInputs := by interval_cases port <;> omega
  rw [biplexUniform_decoded _ _ _ _ _ _ _ _ _ hj]
  have hfield (w : ℕ) : field (List.replicate (4*p.nInputs) w)
      (if down then biplexConcatNow p a b%2^(4*p.nInputs*w) else biplexConcatNow p a b)
      (port*(2*p.nInputs)+i)=field (List.replicate (4*p.nInputs) w)
        (biplexConcatNow p a b) (port*(2*p.nInputs)+i) := by
    cases down
    · rfl
    · exact biplexField_mask _ _ _ _ hj
  rw [hfield,biplexConcatNow_decoded p a b port i hw hp hi]

/-- Actual growth output: the wider-B source sum is converted to iw+1. -/
theorem biplexGrowthNow_decoded (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b port i : ℕ) (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true (p.inputBitWidth+1)
      (field (List.replicate (4*p.nInputs) (p.inputBitWidth+1))
        (biplexGrowthNow p q o a b).bits (port*(2*p.nInputs)+i))=
      biplexDecoded o q.mode (p.inputBitWidth+1) p.binPtIn p.binPtIn
        (biplexArithmeticInteger p a b port i) := by
  exact biplexScaledConvert_decoded p q o (p.inputBitWidth+1) p.binPtIn false a b port i hw hp hi

/-- Actual hardcoded downshift is a binary-point change before conversion. -/
theorem biplexStaticNow_decoded (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b port i : ℕ) (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true p.inputBitWidth (field (List.replicate (4*p.nInputs) p.inputBitWidth)
      (biplexStaticNow p q o a b).bits (port*(2*p.nInputs)+i))=
      biplexDecoded o q.mode p.inputBitWidth (butterflyStaticShiftBp p) p.binPtIn
        (biplexArithmeticInteger p a b port i) := by
  exact biplexScaledConvert_decoded p q o p.inputBitWidth (butterflyStaticShiftBp p)
    p.downshift a b port i hw hp hi

/-- The growth output is the exact rational sum/difference plus the actual
output conversion residual. This residual still includes overflow. -/
theorem biplexGrowthNow_dyadic (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b port i : ℕ) (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    biplexDyadic p.binPtIn (ofBits true (p.inputBitWidth+1)
      (field (List.replicate (4*p.nInputs) (p.inputBitWidth+1))
        (biplexGrowthNow p q o a b).bits (port*(2*p.nInputs)+i)))=
      let z := biplexArithmeticInteger p a b port i
      biplexDyadic p.binPtIn z+
        biplexRationalError o q.mode (p.inputBitWidth+1) p.binPtIn p.binPtIn z*(2:ℚ)^(-p.binPtIn) := by
  dsimp only
  rw [biplexGrowthNow_decoded p q o a b port i hw hp hi]
  have h := biplexDyadic_error o q.mode (p.inputBitWidth+1) p.binPtIn p.binPtIn
    (biplexArithmeticInteger p a b port i)
  linarith

/-- Static output has exactly the source BP scaling and conversion residual. -/
theorem biplexStaticNow_dyadic (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b port i : ℕ) (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    biplexDyadic p.binPtIn (ofBits true p.inputBitWidth
      (field (List.replicate (4*p.nInputs) p.inputBitWidth)
        (biplexStaticNow p q o a b).bits (port*(2*p.nInputs)+i)))=
      let z := biplexArithmeticInteger p a b port i
      biplexDyadic (butterflyStaticShiftBp p) z+
        biplexRationalError o q.mode p.inputBitWidth (butterflyStaticShiftBp p) p.binPtIn z*(2:ℚ)^(-p.binPtIn) := by
  dsimp only
  rw [biplexStaticNow_decoded p q o a b port i hw hp hi]
  have h := biplexDyadic_error o q.mode p.inputBitWidth (butterflyStaticShiftBp p) p.binPtIn
    (biplexArithmeticInteger p a b port i)
  linarith

end Casper.FFT
