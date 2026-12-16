/- Complete source-frame retiming through the recorded coefficient image. -/
import CasperLean.FFT.FftBiplexEightResolvedStageRetimingCore
import CasperLean.FFT.FftBiplexEightResolvedTwiddleTiming

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- After the coefficient and butterfly pipelines fill, a single isolated
frame sample uses the recorded coefficient for that exact source index. -/
theorem fftBiplexEightResolved_butterfly_frame (a b : ℕ → TV)
    (marker index port : ℕ) :
    let L := tgTableLatency fftBiplexEightResolvedTwiddleP
    let bf := fftBiplexEightResolvedButterflyP
    Casper.field [36,36]
      (butterflyStaticShiftData bf .roundInf .saturate
        (delayed L 0 (fun s => (a s).bits))
        (fun s => (fftBiplexEightResolvedTwiddleOutput b (syncImpulse marker) s).bits)
        (marker+1+index+L+butterflyPassAddL bf+bf.convLatency)).bits port =
      fftBiplexEightResolvedStage3 index (a (marker+1+index)).bits
        (b (marker+1+index)).bits port := by
  have h := congrArg TV.bits (fftBiplexEightResolvedTwiddleOutput_frame b marker index)
  exact fftBiplexEightResolved_static_stage3 a b
    (fftBiplexEightResolvedTwiddleOutput b (syncImpulse marker)) (marker+1+index) index port h

/-- On the complete post-reset frame, actual source commutator words and
the resolved table/butterfly operations agree with the local recurrence. -/
theorem fftBiplexEightResolved_commutator_butterfly_frame
    (x y : ℕ → ℕ) (t0 index port : ℕ) :
    let sp := fftBiplexEightResolvedStageP
    let bf := fftBiplexEightResolvedButterflyP
    let L := tgTableLatency fftBiplexEightResolvedTwiddleP
    let a := fsdPackedA sp x y (syncImpulse t0)
    let b := fsdPackedB sp x y (syncImpulse t0)
    let rst := fsdSync sp (syncImpulse t0)
    let previous := fun i r => if r = 0 then x (t0+1+i) else y (t0+1+i)
    Casper.field [36,36]
      (butterflyStaticShiftData bf .roundInf .saturate
        (delayed L 0 (fun s => (a s).bits))
        (fun s => (fftBiplexEightResolvedTwiddleOutput b rst s).bits)
        (fsdFrameStart sp t0+index+fsnSyncLatency sp)).bits port =
      fftBiplexEightResolvedStage3 index (biplexLocalPairA sp previous index)
        (biplexLocalPairB sp previous index) port := by
  let sp := fftBiplexEightResolvedStageP
  let a := fsdPackedA sp x y (syncImpulse t0)
  let b := fsdPackedB sp x y (syncImpulse t0)
  let marker := fsdFrameStart sp t0 - 1
  have hm : marker + 1 = fsdFrameStart sp t0 := by
    dsimp [marker, fsdFrameStart]
  have hlat : fsnSyncLatency sp = tgTableLatency fftBiplexEightResolvedTwiddleP +
      butterflyPassAddL fftBiplexEightResolvedButterflyP +
        fftBiplexEightResolvedButterflyP.convLatency := by decide
  have h := fftBiplexEightResolved_butterfly_frame a b marker index port
  have hp := fftBiplexEightResolved_commutator_pair t0 index x y
  dsimp only at hp
  rw [hm] at h
  dsimp only
  rw [fftBiplexEightResolved_commutator_sync]
  dsimp only [a, b] at h
  rw [hp.1, hp.2] at h
  simpa only [sp, hlat, Nat.add_assoc] using h

end Casper.FFT
