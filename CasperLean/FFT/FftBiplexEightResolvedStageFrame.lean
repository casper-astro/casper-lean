/- Actual resolved stage output at its source frame clock. -/
import CasperLean.FFT.FftBiplexEightResolvedStageValues
import CasperLean.FFT.FftBiplexEightResolvedStageRetimingOutput

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Under the actual finite input prefix, the real stage runner produces the
recorded-ROM local result from the source commutator's paired words. -/
theorem fftBiplexEightResolvedStage_run_frame
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (t0 index port : ℕ)
    (hp : port < 2)
    (H : FftStageNSyncDistPrefix fftBiplexEightResolvedStageP ins T x y (syncImpulse t0))
    (ht : fsdFrameStart fftBiplexEightResolvedStageP t0 + index +
      fsnSyncLatency fftBiplexEightResolvedStageP ≤ T) :
    let sp := fftBiplexEightResolvedStageP
    let previous := fun i r => if r = 0 then x (t0+1+i) else y (t0+1+i)
    ((fftBiplexEightResolvedStage.run ins T)[port]?.bind
      (·[fsdFrameStart sp t0+index+fsnSyncLatency sp]?)).getD none =
      some ⟨{w:=36},fftBiplexEightResolvedStage3 index
        (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) port⟩ := by
  have h := fftBiplexEightResolvedStage_data ins T
    (fsdFrameStart fftBiplexEightResolvedStageP t0+index+
      fsnSyncLatency fftBiplexEightResolvedStageP) port x y (syncImpulse t0) ht hp H
  simpa only [fftBiplexEightResolvedStageData,
    fftBiplexEightResolvedStageData_frame_expr] using h

end Casper.FFT
