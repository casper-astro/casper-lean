/- Algebraic recurrence of the actual local machine output, with source residuals. -/
import CasperLean.FFT.BiplexDecodedTable

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Signed fixed-point value of a declared packed component. -/
def biplexComponent (n w : ℕ) (bp : ℤ) (x i : ℕ) : ℚ :=
  biplexDyadic bp (ofBits true w (field (List.replicate n w) x i))

/-- Exact rational scaling produced by a single source downshift. -/
def biplexShiftScale (down : Bool) : ℚ := if down then 1/2 else 1

theorem biplexDyadic_down (bp : ℤ) (down : Bool) (z : ℤ) :
    biplexDyadic (bp+if down then 1 else 0) z=biplexShiftScale down*biplexDyadic bp z := by
  cases down
  · simp [biplexShiftScale]
  · simp only [↓reduceIte,biplexShiftScale]
    unfold biplexDyadic
    rw [neg_add_rev,zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    norm_num
    ring

/-- The full-precision source add/sub is exact rational addition/subtraction. -/
theorem biplexArithmeticInteger_algebra (p : ButterflyP) (a b port i : ℕ) :
    biplexDyadic p.binPtIn (biplexArithmeticInteger p a b port i)=
      let A := biplexComponent (2*p.nInputs) p.inputBitWidth p.binPtIn a i
      let B := biplexComponent (2*p.nInputs) (butterflyArithmeticBWidth p) p.binPtIn b i
      if port=0 then A+B else A-B := by
  unfold biplexArithmeticInteger biplexComponent
  split_ifs <;> simp [biplexDyadic_add,biplexDyadic_sub]

/-- Actual decoded local butterfly equals its source-scaled rational sum or
difference and its exact final conversion residual. B has its genuine wider
format and real stage-specific twiddle operation. -/
theorem biplexLocalNow_algebra (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port i : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth)
    (hp : port<2) (hi : i<2*p.nInputs) :
    biplexLocalDecoded p q o index shift a b port i=
      let bf := fftStageNButterfly p
      let Bword := biplexLocalB p q o index b
      let A := biplexComponent (2*p.nInputs) p.inputBitWidth (fftStageNBinPt p) a i
      let B := biplexComponent (2*p.nInputs) (butterflyArithmeticBWidth bf) (fftStageNBinPt p) Bword i
      biplexShiftScale (biplexOutputDown bf shift)*(if port=0 then A+B else A-B)+
        biplexOutputResidual bf q o shift (biplexArithmeticInteger bf a Bword port i) := by
  rw [biplexLocalNow_dyadic p q o index shift a b port i hs hw hp hi]
  dsimp only
  rw [biplexDyadic_down,biplexArithmeticInteger_algebra]
  rfl

/-- Stock distributed table stage: the actual local recurrence uses rational
complex multiplication by its stored ROM coefficient, table-conversion error,
source-selected scaling and output-conversion error. No ideal-root identity,
no-overflow premise or constant-shift assumption is imposed. -/
theorem biplexLocalNow_table_algebra (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf) (index shift a b port lane c : ℕ)
    (hs : shift<2) (hp : port<2) (hl : lane<p.nInputs) (hc : c<2) :
    biplexLocalDecoded p q o index shift a b port (2*lane+c)=
      let bf := fftStageNButterfly p
      let tp := butterflyTwiddleParams bf
      let coefficient := (biplexTableFrameCoefficient tp p.FFTStage index).bits
      let A := biplexComponent (2*p.nInputs) p.inputBitWidth (fftStageNBinPt p) a (2*lane+c)
      let product := biplexTableProductComponent tp coefficient b lane c
      let tableError := biplexTableResidual tp q o coefficient b (2*lane+c)
      biplexShiftScale (biplexOutputDown bf shift)*
        (if port=0 then A+(product+tableError) else A-(product+tableError))+
      biplexOutputResidual bf q o shift
        (biplexArithmeticInteger bf a (biplexLocalB p q o index b) port (2*lane+c)) := by
  rw [biplexLocalNow_algebra p q o index shift a b port _ hs d.input_width_pos hp (by omega)]
  dsimp only
  have htype := butterflyGeneralTable_type (fftStageNButterfly p) p.FFTStage (fsdTable_butterfly_domain p d)
  have hwidth : butterflyArithmeticBWidth (fftStageNButterfly p)=p.inputBitWidth+1 := by
    rw [butterflyArithmeticBWidth,htype]
    rfl
  have hstage1 : p.FFTStage≠1 := by have := d.stage_lower; omega
  have hstage2 : p.FFTStage≠2 := by have := d.stage_lower; omega
  have hB := biplexTableNow_component (butterflyTwiddleParams (fftStageNButterfly p)) q o
    d.input_width_pos (by change 0<p.coeffBitWidth; rw [d.coeff_width]; omega)
    (biplexTableFrameCoefficient (butterflyTwiddleParams (fftStageNButterfly p)) p.FFTStage index).bits
    b lane c hl hc
  have hcomponent : biplexComponent (2*p.nInputs) (butterflyArithmeticBWidth (fftStageNButterfly p))
      (fftStageNBinPt p) (biplexLocalB p q o index b) (2*lane+c)=
      biplexTableProductComponent (butterflyTwiddleParams (fftStageNButterfly p))
        (biplexTableFrameCoefficient (butterflyTwiddleParams (fftStageNButterfly p)) p.FFTStage index).bits b lane c+
      biplexTableResidual (butterflyTwiddleParams (fftStageNButterfly p)) q o
        (biplexTableFrameCoefficient (butterflyTwiddleParams (fftStageNButterfly p)) p.FFTStage index).bits b (2*lane+c) := by
    rw [hwidth]
    simpa [biplexComponent,biplexLocalB,hstage1,hstage2,butterflyTwiddleParams,fftStageNButterfly] using hB
  rw [hcomponent]

end Casper.FFT
