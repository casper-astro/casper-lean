/- Per-component rational recurrence of the actual sample-local butterfly. -/
import CasperLean.FFT.BiplexDecodedNormalization

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The physical output's signed component width. -/
def biplexLocalComponentWidth (p : FftStageNP) : ℕ :=
  p.inputBitWidth+if p.bitgrowth then 1 else 0

/-- Decode a real or imaginary component of one actual local output port. -/
def biplexLocalDecoded (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port i : ℕ) : ℚ :=
  biplexDyadic (fftStageNBinPt p) (ofBits true (biplexLocalComponentWidth p)
    (field (List.replicate (2*p.nInputs) (biplexLocalComponentWidth p))
      (biplexLocalNow p q o index shift a b port).bits i))

/-- Source downshift choice, at the already-proved physical shift sample. -/
def biplexOutputDown (p : ButterflyP) (shift : ℕ) : Bool :=
  if p.bitgrowth then false else if p.hardcodeShifts then p.downshift else shift=1

/-- Exact final converter residual in physical units. It includes both overflow
and quantization; dynamic normalization is proved exact separately. -/
def biplexOutputResidual (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ) (z : ℤ) : ℚ :=
  (if p.bitgrowth then biplexRationalError o q.mode (p.inputBitWidth+1) p.binPtIn p.binPtIn z
   else if p.hardcodeShifts then biplexRationalError o q.mode p.inputBitWidth
     (butterflyStaticShiftBp p) p.binPtIn z
   else biplexRationalError o q.mode p.inputBitWidth (p.binPtIn+1) p.binPtIn
     (biplexNormInteger p (shift=1) z))*(2:ℚ)^(-p.binPtIn)

/-- Dynamic output is the selected rational sum/difference plus only its real
final-converter residual: normalization itself is exact at the widened width. -/
theorem biplexDynamicNow_dyadic (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift a b port i : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth)
    (hp : port<2) (hi : i<2*p.nInputs) :
    biplexDyadic p.binPtIn (ofBits true p.inputBitWidth
      (field (List.replicate (4*p.nInputs) p.inputBitWidth)
        (biplexDynamicNow p q o shift a b).bits (port*(2*p.nInputs)+i)))=
      let z := biplexArithmeticInteger p a b port i
      biplexDyadic (p.binPtIn+if shift=1 then 1 else 0) z+
        biplexRationalError o q.mode p.inputBitWidth (p.binPtIn+1) p.binPtIn
          (biplexNormInteger p (shift=1) z)*(2:ℚ)^(-p.binPtIn) := by
  dsimp only
  rw [biplexDynamicNow_decoded p q o shift a b port i hs hw hp hi]
  have h := biplexDyadic_error o q.mode p.inputBitWidth (p.binPtIn+1) p.binPtIn
    (biplexNormInteger p (shift=1) (biplexArithmeticInteger p a b port i))
  rw [biplexNormInteger_dyadic p _ _ (biplexArithmeticInteger_range p a b port i hw hi)] at h
  simpa [add_comm] using (eq_add_of_sub_eq h)

/-- The actual local recurrence decoded at a physical port. All three source
modes are covered; B still contains the genuine stage-one/stage-two/table
operation, and shift is the real sampled control, not a frame-constant proxy. -/
theorem biplexLocalNow_dyadic (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port i : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth)
    (hp : port<2) (hi : i<2*p.nInputs) :
    biplexLocalDecoded p q o index shift a b port i=
      let bf := fftStageNButterfly p
      let z := biplexArithmeticInteger bf a (biplexLocalB p q o index b) port i
      biplexDyadic (bf.binPtIn+if biplexOutputDown bf shift then 1 else 0) z+
        biplexOutputResidual bf q o shift z := by
  dsimp only
  unfold biplexLocalDecoded biplexLocalNow
  dsimp only
  change biplexDyadic _ (ofBits true _ (field (List.replicate (2*p.nInputs) (biplexLocalComponentWidth p))
    (field [2*p.nInputs*biplexLocalComponentWidth p,2*p.nInputs*biplexLocalComponentWidth p] _ port) i))=_
  rw [biplexField_field_half _ _ _ _ _ hp hi]
  have hn : 2*(2*p.nInputs)=4*p.nInputs := by omega
  rw [hn]
  by_cases hg : p.bitgrowth=true
  · simpa [biplexLocalComponentWidth,biplexOutputDown,biplexOutputResidual,
      fftStageNButterfly,hg] using
      biplexGrowthNow_dyadic (fftStageNButterfly p) q o a (biplexLocalB p q o index b) port i hw hp hi
  · by_cases hh : p.hardcodeShifts=true
    · simpa [biplexLocalComponentWidth,biplexOutputDown,biplexOutputResidual,
        fftStageNButterfly,hg,hh,butterflyStaticShiftBp] using
        biplexStaticNow_dyadic (fftStageNButterfly p) q o a (biplexLocalB p q o index b) port i hw hp hi
    · simpa [biplexLocalComponentWidth,biplexOutputDown,biplexOutputResidual,
        fftStageNButterfly,hg,hh] using
        biplexDynamicNow_dyadic (fftStageNButterfly p) q o shift a (biplexLocalB p q o index b) port i hs hw hp hi

end Casper.FFT
