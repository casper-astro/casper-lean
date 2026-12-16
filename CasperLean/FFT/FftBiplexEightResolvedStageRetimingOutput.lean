/- Apply the source-frame retiming to the proved typed butterfly stream. -/
import CasperLean.FFT.FftBiplexEightResolvedStageRetiming
import CasperLean.FFT.FftBiplexEightResolvedButterflyValues

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The typed butterfly data stream has the exact local recorded-ROM result
at every complete post-reset source index. -/
theorem fftBiplexEightResolvedButterflyData_frame (a b : ℕ → TV)
    (marker index port : ℕ) :
    let L := tgTableLatency fftBiplexEightResolvedTwiddleP
    let bf := fftBiplexEightResolvedButterflyP
    fftBiplexEightResolvedButterflyData a b (syncImpulse marker)
      (marker+1+index+L+butterflyPassAddL bf+bf.convLatency) port =
      fftBiplexEightResolvedStage3 index (a (marker+1+index)).bits
        (b (marker+1+index)).bits port := by
  exact fftBiplexEightResolved_butterfly_frame a b marker index port

/-- The source commutator, recorded coefficient and fixed-width butterfly
produce exactly the source local operation at its real stage output clock. -/
theorem fftBiplexEightResolvedStageData_frame_expr (x y : ℕ → ℕ)
    (t0 index port : ℕ) :
    let sp := fftBiplexEightResolvedStageP
    let previous := fun i r => if r = 0 then x (t0+1+i) else y (t0+1+i)
    fftBiplexEightResolvedButterflyData (fsdPackedA sp x y (syncImpulse t0))
      (fsdPackedB sp x y (syncImpulse t0)) (fsdSync sp (syncImpulse t0))
      (fsdFrameStart sp t0+index+fsnSyncLatency sp) port =
      fftBiplexEightResolvedStage3 index (biplexLocalPairA sp previous index)
        (biplexLocalPairB sp previous index) port := by
  exact fftBiplexEightResolved_commutator_butterfly_frame x y t0 index port

end Casper.FFT
