/- Exact decoded arithmetic for the recorded-ROM eight-point last stage. -/
import CasperLean.FFT.FftBiplexEightResolvedNumeric

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def fftBiplexEightNumericButterflyP : ButterflyP :=
  fftStageNButterfly (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) 3)

def fftBiplexEightNumericTwiddleP : TwiddleP :=
  butterflyTwiddleParams fftBiplexEightNumericButterflyP

def fftBiplexEightResolvedB (index b : ℕ) : ℕ :=
  (biplexTableNow fftBiplexEightNumericTwiddleP .roundInf .saturate
    (fftBiplexEightResolvedCoefficientWord index) b).bits

def fftBiplexEightResolvedOutputError (index a b port : ℕ) : ℂ :=
  biplexRatComplex
    (biplexOutputResidual fftBiplexEightNumericButterflyP .roundInf .saturate 0
      (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
        (fftBiplexEightResolvedB index b) port 0))
    (biplexOutputResidual fftBiplexEightNumericButterflyP .roundInf .saturate 0
      (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
        (fftBiplexEightResolvedB index b) port 1))

/-- Exact real or imaginary arithmetic, including the genuine output
converter residual. All operands may contain arbitrary raw bits. -/
theorem fftBiplexEightResolvedStage3_component (index a b port i : ℕ)
    (hp : port < 2) (hi : i < 2) :
    biplexComponent 2 18 17 (fftBiplexEightResolvedStage3 index a b port) i =
      (1 / 2 : ℚ) *
        (if port = 0 then
          biplexComponent 2 18 17 a i + biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i
         else biplexComponent 2 18 17 a i - biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i) +
      biplexOutputResidual fftBiplexEightNumericButterflyP .roundInf .saturate 0
        (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
          (fftBiplexEightResolvedB index b) port i) := by
  have h := biplexStaticNow_dyadic fftBiplexEightNumericButterflyP .roundInf .saturate
    a (fftBiplexEightResolvedB index b) port i (by decide) hp (by change i < 2; exact hi)
  dsimp only at h
  change biplexDyadic 17 (ofBits true 18
    (field (List.replicate 4 18)
      (biplexStaticNow fftBiplexEightNumericButterflyP .roundInf .saturate
        a (fftBiplexEightResolvedB index b)).bits (port * 2 + i))) =
    biplexDyadic (17 + if true then 1 else 0)
      (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
        (fftBiplexEightResolvedB index b) port i) +
    biplexOutputResidual fftBiplexEightNumericButterflyP .roundInf .saturate 0
      (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
        (fftBiplexEightResolvedB index b) port i) at h
  have ha := biplexArithmeticInteger_algebra fftBiplexEightNumericButterflyP a
    (fftBiplexEightResolvedB index b) port i
  change biplexDyadic 17 (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
      (fftBiplexEightResolvedB index b) port i) =
    (if port = 0 then biplexComponent 2 18 17 a i +
      biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i
     else biplexComponent 2 18 17 a i -
      biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i) at ha
  rw [biplexDyadic_down, ha] at h
  change biplexDyadic 17 (ofBits true 18
    (field (List.replicate 4 18)
      (biplexStaticNow fftBiplexEightNumericButterflyP .roundInf .saturate
        a (fftBiplexEightResolvedB index b)).bits (port * 2 + i))) =
    (1 / 2 : ℚ) *
      (if port = 0 then biplexComponent 2 18 17 a i +
        biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i
       else biplexComponent 2 18 17 a i -
        biplexComponent 2 19 17 (fftBiplexEightResolvedB index b) i) +
    biplexOutputResidual fftBiplexEightNumericButterflyP .roundInf .saturate 0
      (biplexArithmeticInteger fftBiplexEightNumericButterflyP a
        (fftBiplexEightResolvedB index b) port i) at h
  change biplexDyadic 17 (ofBits true 18
    (field (List.replicate 2 18) (field [36, 36]
      (biplexStaticNow fftBiplexEightNumericButterflyP .roundInf .saturate
        a (fftBiplexEightResolvedB index b)).bits port) i)) = _
  rw [show ([36, 36] : List ℕ) = [2*18, 2*18] by decide,
    biplexField_field_half 2 18 _ port i hp hi]
  exact h

def fftBiplexEightResolvedTableError (index b : ℕ) : ℂ :=
  biplexTableErrorComplex fftBiplexEightNumericTwiddleP .roundInf .saturate
    (fftBiplexEightResolvedCoefficientWord index) b 0

/-- The resolved table stage retains full-precision complex multiplication
and the two actual conversion residuals. -/
theorem fftBiplexEightResolvedB_algebra (index b : ℕ) :
    biplexPackedComplex 1 19 17 (fftBiplexEightResolvedB index b) 0 =
      fftBiplexEightResolvedCoefficient index * fftBiplexEightDecode b +
        fftBiplexEightResolvedTableError index b := by
  have h := biplexTableNow_complex fftBiplexEightNumericTwiddleP .roundInf .saturate
    (fftBiplexEightResolvedCoefficientWord index) b 0
    (by change fftBiplexEightResolvedCoefficientWord index < 2^36
        exact fftBiplexEightResolvedCoefficientWord_fitted index)
    (by decide) (by decide) (by decide)
  exact h

/-- The last-stage bit operation decodes to the source half-scaled complex
sum or difference, with actual table and final conversion errors. -/
theorem fftBiplexEightResolvedStage3_algebra (index a b port : ℕ) (hp : port < 2) :
    fftBiplexEightDecode (fftBiplexEightResolvedStage3 index a b port) =
      (1 / 2 : ℂ) *
        (if port = 0 then fftBiplexEightDecode a +
          (fftBiplexEightResolvedCoefficient index * fftBiplexEightDecode b +
            fftBiplexEightResolvedTableError index b)
         else fftBiplexEightDecode a -
          (fftBiplexEightResolvedCoefficient index * fftBiplexEightDecode b +
            fftBiplexEightResolvedTableError index b)) +
      fftBiplexEightResolvedOutputError index a b port := by
  have h0 := fftBiplexEightResolvedStage3_component index a b port 0 hp (by omega)
  have h1 := fftBiplexEightResolvedStage3_component index a b port 1 hp (by omega)
  have hstatic : fftBiplexEightDecode (fftBiplexEightResolvedStage3 index a b port) =
      (1 / 2 : ℂ) *
        (if port = 0 then fftBiplexEightDecode a +
            biplexPackedComplex 1 19 17 (fftBiplexEightResolvedB index b) 0
         else fftBiplexEightDecode a -
            biplexPackedComplex 1 19 17 (fftBiplexEightResolvedB index b) 0) +
        fftBiplexEightResolvedOutputError index a b port := by
    apply Complex.ext
    · simp only [fftBiplexEightDecode, biplexPackedComplex, biplexRatComplex,
        fftBiplexEightResolvedOutputError, Complex.add_re, Complex.mul_re]
      split_ifs with h
      · simp only [h, ↓reduceIte] at h0
        simpa [h] using congrArg (fun z : ℚ => (z : ℝ)) h0
      · simp only [h, ↓reduceIte] at h0
        simpa [h] using congrArg (fun z : ℚ => (z : ℝ)) h0
    · simp only [fftBiplexEightDecode, biplexPackedComplex, biplexRatComplex,
        fftBiplexEightResolvedOutputError, Complex.add_im, Complex.mul_im]
      split_ifs with h
      · simp only [h, ↓reduceIte] at h1
        simpa [h] using congrArg (fun z : ℚ => (z : ℝ)) h1
      · simp only [h, ↓reduceIte] at h1
        simpa [h] using congrArg (fun z : ℚ => (z : ℝ)) h1
  rw [hstatic, fftBiplexEightResolvedB_algebra]

def fftBiplexEightResolvedPairA (x y : ℕ → ℕ) (t0 index : ℕ) : ℕ :=
  let c := fftBiplexCoreParams fftBiplexEightP
  biplexLocalPairA (biplexCoreStageParams c 3)
    (biplexMixedLocalTrace c .roundInf .saturate x y (fun _ => 0) t0 2) index

def fftBiplexEightResolvedPairB (x y : ℕ → ℕ) (t0 index : ℕ) : ℕ :=
  let c := fftBiplexCoreParams fftBiplexEightP
  biplexLocalPairB (biplexCoreStageParams c 3)
    (biplexMixedLocalTrace c .roundInf .saturate x y (fun _ => 0) t0 2) index


end Casper.FFT
