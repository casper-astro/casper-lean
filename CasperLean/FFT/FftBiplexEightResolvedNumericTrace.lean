/- Source-pair trace and decoded arithmetic with the recorded ROM image. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericAlgebra
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxHeartbeats 100000 in
theorem fftBiplexEightResolved_decode3 (z : ℕ) :
    biplexDecodeComplex (fftBiplexCoreParams fftBiplexEightP) 0 3 z = fftBiplexEightDecode z := by rfl
set_option maxHeartbeats 100000 in
theorem fftBiplexEightResolved_trace3 (x y : ℕ → ℕ) (t0 index port : ℕ) :
  fftBiplexEightResolvedLocalTrace x y t0 3 index port =
  fftBiplexEightResolvedStage3 index (fftBiplexEightResolvedPairA x y t0 index)
    (fftBiplexEightResolvedPairB x y t0 index) port := by
  simp only [fftBiplexEightResolvedLocalTrace, fftBiplexEightResolvedPairA,
    fftBiplexEightResolvedPairB, ↓reduceIte]
set_option maxHeartbeats 100000 in
theorem fftBiplexEightResolved_observed3 (x y : ℕ → ℕ) (t0 index port : ℕ) :
    fftBiplexEightResolvedObserved x y t0 3 index port =
      fftBiplexEightDecode (fftBiplexEightResolvedStage3 index
        (fftBiplexEightResolvedPairA x y t0 index)
        (fftBiplexEightResolvedPairB x y t0 index) port) := by
  simp only [fftBiplexEightResolvedObserved, fftBiplexEightResolved_decode3, fftBiplexEightResolved_trace3]
set_option maxHeartbeats 200000 in
theorem fftBiplexEightResolvedObserved_step (x y : ℕ → ℕ) (t0 index port : ℕ) (hp : port < 2) :
    let a := biplexSwap 1 index 0
    let b := biplexSwap 1 index 1
    let A := fftBiplexEightResolvedObserved x y t0 2 a.1 a.2
    let B := fftBiplexEightResolvedObserved x y t0 2 b.1 b.2
    let T := fftBiplexEightResolvedTableError index (fftBiplexEightResolvedPairB x y t0 index)
    let O := fftBiplexEightResolvedOutputError index (fftBiplexEightResolvedPairA x y t0 index)
      (fftBiplexEightResolvedPairB x y t0 index) port
    fftBiplexEightResolvedObserved x y t0 3 index port =
      (1 / 2 : ℂ) * (if port = 0 then A + (fftBiplexEightResolvedCoefficient index * B + T)
        else A - (fftBiplexEightResolvedCoefficient index * B + T)) + O := by
  have ha : fftBiplexEightDecode (fftBiplexEightResolvedPairA x y t0 index) =
      fftBiplexEightResolvedObserved x y t0 2
        (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2 := by
    rw [fftBiplexEightResolvedObserved_before _ _ _ 2 _ _ (by omega)]
    exact biplexMixedComplexPairA (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      x y (fun _ => 0) t0 0 2 index (by decide) (by decide)
  have hb : fftBiplexEightDecode (fftBiplexEightResolvedPairB x y t0 index) =
      fftBiplexEightResolvedObserved x y t0 2
        (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2 := by
    rw [fftBiplexEightResolvedObserved_before _ _ _ 2 _ _ (by omega)]
    exact biplexMixedComplexPairB (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      x y (fun _ => 0) t0 0 2 index (by decide) (by decide)
  simp only [fftBiplexEightResolved_observed3, fftBiplexEightResolvedStage3_algebra _ _ _ _ hp, ha, hb]
end Casper.FFT
