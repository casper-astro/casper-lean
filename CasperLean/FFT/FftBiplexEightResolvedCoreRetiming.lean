/- Retiming the unchanged first two stages into the resolved third stage. -/
import CasperLean.FFT.FftBiplexEightResolvedCoreFrame
import CasperLean.FFT.FftBiplexEightResolvedStageRetimingOutput
import CasperLean.FFT.FftBiplexEightResolvedOuter
import CasperLean.FFT.FftBiplexEightResolvedStageValues

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem resolvedCore_clock (t0 index : ℕ) :
    fftBiplexEightCoreMarker t0+1+index =
      fsdFrameStart fftBiplexEightResolvedStageP
        (t0+biplexCoreSyncLatency (fftBiplexCoreParams fftBiplexEightP) 2)+index+
        fsnSyncLatency fftBiplexEightResolvedStageP := by
  have h := biplexLocal_frame_clock (fftBiplexCoreParams fftBiplexEightP) t0 2 index (by decide)
  simpa only [fftBiplexEightCoreMarker,biplexMachineFrameStart,
    fftBiplexEightResolvedStageP,Nat.reduceAdd] using h

private theorem resolvedCore_previous (x : Bool → ℕ → ℕ) (t0 i r : ℕ) (hr : r<2) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let previous := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2
    (if r=0 then previous.a (t0+biplexCoreSyncLatency c 2+1+i)
      else previous.b (t0+biplexCoreSyncLatency c 2+1+i)) =
      biplexMixedLocalTrace c .roundInf .saturate (x false) (x true)
        (fun _ => 0) t0 2 i r := by
  exact biplexMixedCoreRetimed_eq_local (fftBiplexCoreParams fftBiplexEightP)
    fftBiplexEight_core_domain .roundInf .saturate (x false) (x true)
    (fun _ => 0) t0 2 i r (by decide) hr

private theorem resolvedCore_pair_congr (sp : FftStageNP) (p q : ℕ → ℕ → ℕ) (index : ℕ)
    (h0 : ∀ i, p i 0 = q i 0) (h1 : ∀ i, p i 1 = q i 1) :
    biplexLocalPairA sp p index = biplexLocalPairA sp q index ∧
    biplexLocalPairB sp p index = biplexLocalPairB sp q index := by
  constructor
  · simp only [biplexLocalPairA, h0, h1]
  · simp only [biplexLocalPairB, h0, h1]

private theorem resolvedCore_pairs (x : Bool → ℕ → ℕ) (t0 index : ℕ) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let previous := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2
    let marker := t0+biplexCoreSyncLatency c 2
    let paired := fun i r => if r=0 then previous.a (marker+1+i) else previous.b (marker+1+i)
    let loc := biplexMixedLocalTrace c .roundInf .saturate (x false) (x true) (fun _ => 0) t0 2
    biplexLocalPairA fftBiplexEightResolvedStageP paired index =
      biplexLocalPairA fftBiplexEightResolvedStageP loc index ∧
    biplexLocalPairB fftBiplexEightResolvedStageP paired index =
      biplexLocalPairB fftBiplexEightResolvedStageP loc index := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let previous := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
    (fun _ => 0) (syncImpulse t0) 2
  let marker := t0+biplexCoreSyncLatency c 2
  let paired := fun i r => if r=0 then previous.a (marker+1+i) else previous.b (marker+1+i)
  let loc := biplexMixedLocalTrace c .roundInf .saturate (x false) (x true) (fun _ => 0) t0 2
  apply resolvedCore_pair_congr _ paired loc index
  · intro i
    exact resolvedCore_previous x t0 i 0 (by decide)
  · intro i
    exact resolvedCore_previous x t0 i 1 (by decide)

/-- The real timed third-stage data operation on the actual stage-two trace
    equals the recorded-ROM local recurrence at the parent core frame clock. -/
theorem fftBiplexEightResolvedCore_stage_data_frame
    (x : Bool → ℕ → ℕ) (t0 index port : ℕ) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let previous := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2
    fftBiplexEightResolvedStageData previous.a previous.b previous.sync
      (fftBiplexEightCoreMarker t0+1+index) port =
      fftBiplexEightResolvedLocalTrace (x false) (x true) t0 3 index port := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let previous := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
    (fun _ => 0) (syncImpulse t0) 2
  let marker := t0+biplexCoreSyncLatency c 2
  let paired := fun i r => if r=0 then previous.a (marker+1+i) else previous.b (marker+1+i)
  let loc := biplexMixedLocalTrace c .roundInf .saturate (x false) (x true) (fun _ => 0) t0 2
  have hsync : previous.sync = syncImpulse marker :=
    biplexCore_sync_trace_impulse c .roundInf .saturate (x false) (x true) (fun _ => 0) t0 2
  have hframe := fftBiplexEightResolvedStageData_frame_expr previous.a previous.b marker index port
  have hpairs := resolvedCore_pairs x t0 index
  change biplexLocalPairA fftBiplexEightResolvedStageP paired index =
      biplexLocalPairA fftBiplexEightResolvedStageP loc index ∧
    biplexLocalPairB fftBiplexEightResolvedStageP paired index =
      biplexLocalPairB fftBiplexEightResolvedStageP loc index at hpairs
  calc
    fftBiplexEightResolvedStageData previous.a previous.b previous.sync
        (fftBiplexEightCoreMarker t0+1+index) port =
      fftBiplexEightResolvedStage3 index
        (biplexLocalPairA fftBiplexEightResolvedStageP paired index)
        (biplexLocalPairB fftBiplexEightResolvedStageP paired index) port := by
          simpa only [fftBiplexEightResolvedStageData,hsync,resolvedCore_clock,paired] using hframe
    _ = fftBiplexEightResolvedStage3 index
        (biplexLocalPairA fftBiplexEightResolvedStageP loc index)
        (biplexLocalPairB fftBiplexEightResolvedStageP loc index) port := by rw [hpairs.1,hpairs.2]
    _ = fftBiplexEightResolvedLocalTrace (x false) (x true) t0 3 index port := by
      symm
      exact fftBiplexEightResolved_trace3 (x false) (x true) t0 index port

end Casper.FFT
