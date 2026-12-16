/- Bit-exact last stage with an explicitly resolved eight-point ROM image.
The first two stages are the original local source recurrence. This definition
does not identify the recorded image with the Float-generated source image. -/
import CasperLean.FFT.FftBiplexEightResolvedCoefficientAccuracy
import CasperLean.FFT.FftBiplexEightInputHeadroom

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source's table multiply, conversion, and hardcoded downshift applied
to one pair of packed operands and the explicit resolved coefficient. -/
def fftBiplexEightResolvedStage3 (index a b port : ℕ) : ℕ :=
  let sp := biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) 3
  let bf := fftStageNButterfly sp
  let tp := butterflyTwiddleParams bf
  let B := (biplexTableNow tp .roundInf .saturate
    (fftBiplexEightResolvedCoefficientWord index) b).bits
  Casper.field [fsnOutputWidth sp, fsnOutputWidth sp]
    (biplexStaticNow bf .roundInf .saturate a B).bits port

/-- Replace only the third stage of the existing bit-level local trace. The
definition at other stage indices is the original trace; the DFT below uses
only stages zero through three. -/
def fftBiplexEightResolvedLocalTrace (x y : ℕ → ℕ) (t0 k index port : ℕ) : ℕ :=
  let c := fftBiplexCoreParams fftBiplexEightP
  let previous := biplexMixedLocalTrace c .roundInf .saturate x y (fun _ => 0) t0 2
  let sp := biplexCoreStageParams c 3
  if k = 3 then
    fftBiplexEightResolvedStage3 index (biplexLocalPairA sp previous index)
      (biplexLocalPairB sp previous index) port
  else biplexMixedLocalTrace c .roundInf .saturate x y (fun _ => 0) t0 k index port

/-- Decode the resolved trace at each stage's source component format. -/
def fftBiplexEightResolvedObserved (x y : ℕ → ℕ) (t0 k index port : ℕ) : ℂ :=
  biplexDecodeComplex (fftBiplexCoreParams fftBiplexEightP) 0 k
    (fftBiplexEightResolvedLocalTrace x y t0 k index port)

theorem fftBiplexEightResolvedLocalTrace_before (x y : ℕ → ℕ) (t0 k index port : ℕ)
    (hk : k ≠ 3) :
    fftBiplexEightResolvedLocalTrace x y t0 k index port =
      biplexMixedLocalTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
        x y (fun _ => 0) t0 k index port := by
  simp [fftBiplexEightResolvedLocalTrace, hk]

theorem fftBiplexEightResolvedObserved_before (x y : ℕ → ℕ) (t0 k index port : ℕ)
    (hk : k ≠ 3) :
    fftBiplexEightResolvedObserved x y t0 k index port =
      biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
        .roundInf .saturate x y (fun _ => 0) t0 0 k index port := by
  simp [fftBiplexEightResolvedObserved, fftBiplexEightResolvedLocalTrace_before _ _ _ _ _ _ hk,
    biplexMixedObservedComplex]

end Casper.FFT
