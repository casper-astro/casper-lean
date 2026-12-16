/- Actual resolved core streams and local frame at the physical wrapper input. -/
import CasperLean.FFT.FftBiplexEightResolvedCoreFrame
import CasperLean.FFT.FftBiplexEightResolvedStageFrame
import CasperLean.FFT.FftBiplexEightResolvedCoreRetiming
import CasperLean.FFT.FftBiplexEightResolvedOuter
import CasperLean.Blocks.FftBiplexInitCoreValues

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The source-bound outer core ports sample the actual resolved final child,
with sync on port zero and the two data words on ports one and two. -/
theorem fftBiplexEightResolved_core_child_sample
    (ins : Array FbrStream) (T q t : ℕ) (hq : q<3) :
    ((fbrAt (fbsCore fftBiplexEightP fftBiplexEightResolvedCore ins T) T q)[t]?).getD none =
      ((fftBiplexEightResolvedStage.run
        (fftBiplexEightResolvedStageInputs (fbrCoreInputs fftBiplexEightP ins T) T) T)[
          if q=0 then 3 else q-1]?.bind (·[t]?)).getD none := by
  rw [fbsCore_child_sample fftBiplexEightP fftBiplexEightResolvedCore ins T q t
      (by change q<4; omega),
    fftBiplexEightResolved_core_sem]
  have hs := fftBiplexEightResolved_stage_three_outputs (fbrCoreInputs fftBiplexEightP ins T) T
  interval_cases q <;> simp [bcsAt,run_sample_default,hs]

/-- The actual first-two-stage source cascade gives the resolved child its
complete finite typed prefix and genuine delayed Boolean reset. -/
theorem fftBiplexEightResolved_stage_three_physical_prefix
    (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let sig := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2
    FftStageNSyncPrefix fftBiplexEightResolvedStageP
      (fftBiplexEightResolvedStageInputs
        (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T) T
      sig.a sig.b (syncImpulse (t0+biplexCoreSyncLatency c 2)) := by
  have h := fftBiplexEightResolved_stage_three_prefix
    (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T {w:=3}
    (x false) (x true) (fun _ => 0) (syncImpulse t0)
    (fftBiplexEightResolved_physical_core_prefix x T t0) fftBiplexEight_shift_domain
  rw [biplexCore_sync_trace_impulse] at h
  exact h

theorem fftBiplexEightResolved_stage_three_dist_prefix
    (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let sig := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2
    FftStageNSyncDistPrefix fftBiplexEightResolvedStageP
      (fftBiplexEightResolvedStageInputs
        (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T) T
      sig.a sig.b (syncImpulse (t0+biplexCoreSyncLatency c 2)) := by
  have H := fftBiplexEightResolved_stage_three_physical_prefix x T t0
  exact ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit (by decide)⟩

/-- All-cycle resolved output word from the actual first-two-stage signal
functions. The final stage's source RAM, converter and fixed shift remain in
`StageData`; this definition is independent of the run horizon. -/
def fftBiplexEightResolvedCoreData (x : Bool → ℕ → ℕ) (t0 t port : ℕ) : ℕ :=
  let c := fftBiplexCoreParams fftBiplexEightP
  let sig := biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
    (fun _ => 0) (syncImpulse t0) 2
  fftBiplexEightResolvedStageData sig.a sig.b
    (syncImpulse (t0+biplexCoreSyncLatency c 2)) t port

/-- Actual source-bound core data at every finite-prefix clock, including
startup and clocks with arbitrary raw physical input words. -/
theorem fftBiplexEightResolved_core_data
    (x : Bool → ℕ → ℕ) (T t0 t port : ℕ) (ht : t≤T) (hp : port<2) :
    ((fbrAt (fbsCore fftBiplexEightP fftBiplexEightResolvedCore
      (fftBiplexEightInputs x T t0) T) T (port+1))[t]?).getD none =
      some ⟨{w:=36},fftBiplexEightResolvedCoreData x t0 t port⟩ := by
  rw [fftBiplexEightResolved_core_child_sample _ T (port+1) t (by omega)]
  have H := fftBiplexEightResolved_stage_three_dist_prefix x T t0
  have hv := fftBiplexEightResolvedStage_data
    (fftBiplexEightResolvedStageInputs
      (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T)
    T t port
    (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      (x false) (x true) (fun _ => 0) (syncImpulse t0) 2).a
    (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      (x false) (x true) (fun _ => 0) (syncImpulse t0) 2).b
    (syncImpulse (t0+biplexCoreSyncLatency (fftBiplexCoreParams fftBiplexEightP) 2))
    ht hp H
  simpa [fftBiplexEightResolvedCoreData,show port+1≠0 by omega,
    Nat.add_sub_cancel_right] using hv

/-- Actual source-bound core sync is the isolated pulse at the complete
three-stage source latency, at every clock in the finite execution. -/
theorem fftBiplexEightResolved_core_sync
    (x : Bool → ℕ → ℕ) (T t0 t : ℕ) (ht : t≤T) :
    ((fbrAt (fbsCore fftBiplexEightP fftBiplexEightResolvedCore
      (fftBiplexEightInputs x T t0) T) T 0)[t]?).getD none =
      some (syncTV (syncImpulse (fftBiplexEightCoreMarker t0) t)) := by
  rw [fftBiplexEightResolved_core_child_sample _ T 0 t (by omega)]
  have H := fftBiplexEightResolved_stage_three_dist_prefix x T t0
  have hs := fftBiplexEightResolvedStage_sync
    (fftBiplexEightResolvedStageInputs
      (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T)
    T t
    (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      (x false) (x true) (fun _ => 0) (syncImpulse t0) 2).a
    (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
      (x false) (x true) (fun _ => 0) (syncImpulse t0) 2).b
    (syncImpulse (t0+biplexCoreSyncLatency (fftBiplexCoreParams fftBiplexEightP) 2))
    ht H
  rw [fsnSync_impulse] at hs
  convert hs using 1 <;>
    simp [fftBiplexEightCoreMarker,biplexCoreSyncLatency,fsnStageLatency,
      fftBiplexEightResolvedStageP,Nat.add_assoc]

/-- The real source-bound core supplies all finite-prefix data and sync streams
required by the unchanged physical unscrambler, and its complete natural-frame
local values come from the actual first two stages and the declared ROM stage. -/
def fftBiplexEightResolved_core_prefix
    (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    FftBiplexEightResolvedCorePrefix fftBiplexEightResolvedCore
      (fftBiplexEightInputs x T t0) T t0 (x false) (x true) where
  a := fun t => fftBiplexEightResolvedCoreData x t0 t 0
  b := fun t => fftBiplexEightResolvedCoreData x t0 t 1
  aPresent := by
    intro s hs
    exact fftBiplexEightResolved_core_data x T t0 s 0 hs (by decide)
  bPresent := by
    intro s hs
    exact fftBiplexEightResolved_core_data x T t0 s 1 hs (by decide)
  syncPresent := by
    intro s hs
    exact fftBiplexEightResolved_core_sync x T t0 s hs
  aFrame := by
    intro index ht
    have h := fftBiplexEightResolvedCore_stage_data_frame x t0 index 0
    dsimp only at h
    rw [biplexCore_sync_trace_impulse] at h
    simpa only [fftBiplexEightResolvedCoreData] using h
  bFrame := by
    intro index ht
    have h := fftBiplexEightResolvedCore_stage_data_frame x t0 index 1
    dsimp only at h
    rw [biplexCore_sync_trace_impulse] at h
    simpa only [fftBiplexEightResolvedCoreData] using h

end Casper.FFT
