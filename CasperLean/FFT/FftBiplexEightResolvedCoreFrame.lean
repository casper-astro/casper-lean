/- Actual original first-two-stage values feeding the resolved final stage. -/
import CasperLean.FFT.FftBiplexEightResolvedCore
import CasperLean.FFT.BiplexMixedTrace

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The real selected stage-two frame sample is exactly the original mixed
source recurrence. No assumption about the resolved final ROM is used here. -/
theorem fftBiplexEightResolved_stage_two_frame
    (x : Bool → ℕ → ℕ) (T t0 index port : ℕ) (hp : port<2)
    (ht : biplexMachineFrameStart (fftBiplexCoreParams fftBiplexEightP) t0 2+index≤T) :
    let c := fftBiplexCoreParams fftBiplexEightP
    let t := biplexMachineFrameStart c t0 2+index
    ((bcsStageOutputs c fftBiplexEightResolvedChild
      (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T 2)[port]?.bind
        (·[t]?)).getD none =
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c 3)},
        biplexMixedLocalTrace c .roundInf .saturate (x false) (x true)
          (fun _ => 0) t0 2 index port⟩ := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let ins := fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T
  let t := biplexMachineFrameStart c t0 2+index
  have H := fftBiplexEightResolved_physical_core_prefix x T t0
  have hv := biplexCore_sync_stage_values c fftBiplexEight_core_domain
    .roundInf .saturate rfl rfl ins T {w:=3} (x false) (x true)
    (fun _ => 0) (syncImpulse t0) H fftBiplexEight_shift_domain 2 t
    (by omega) (by decide) ht
  have hl := biplexMixedCoreRetimed_eq_local c fftBiplexEight_core_domain
    .roundInf .saturate (x false) (x true) (fun _ => 0) t0 2 index port
    (by decide) hp
  change (if port=0 then
    (biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2).a t
    else (biplexCoreSyncTrace c .roundInf .saturate (x false) (x true)
      (fun _ => 0) (syncImpulse t0) 2).b t) =
      biplexMixedLocalTrace c .roundInf .saturate (x false) (x true)
        (fun _ => 0) t0 2 index port at hl
  dsimp only
  rw [fftBiplexEightResolved_stage_two]
  have hport : port=0 ∨ port=1 := by omega
  rcases hport with h0 | h1
  · subst port
    rw [hv.1]
    simp only [↓reduceIte] at hl
    rw [hl]
  · subst port
    rw [hv.2.1]
    simp only [Nat.one_ne_zero,↓reduceIte] at hl
    rw [hl]

/-- All-cycle Boolean marker after the unchanged first two stages, including
the clocks before its isolated pulse. -/
theorem fftBiplexEightResolved_stage_two_sync
    (x : Bool → ℕ → ℕ) (T t0 t : ℕ) (ht : t≤T) :
    ((bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild
      (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T 2)[3]?.bind
        (·[t]?)).getD none =
      some (syncTV (syncImpulse
        (t0+biplexCoreSyncLatency (fftBiplexCoreParams fftBiplexEightP) 2) t)) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let ins := fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T
  have H := fftBiplexEightResolved_physical_core_prefix x T t0
  have hv := biplexCore_sync_stage_values c fftBiplexEight_core_domain
    .roundInf .saturate rfl rfl ins T {w:=3} (x false) (x true)
    (fun _ => 0) (syncImpulse t0) H fftBiplexEight_shift_domain 2 t
    (by omega) (by decide) ht
  rw [fftBiplexEightResolved_stage_two,hv.2.2.2,
    biplexCore_sync_trace_impulse]

end Casper.FFT
