/- Exact stage-three source phase at the resolved coefficient sample clock. -/
import CasperLean.FFT.FftBiplexEightResolvedCoeffGen
import CasperLean.FFT.FftBiplexEightResolvedCoefficientAccuracy
import CasperLean.FFT.BiplexSource

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem coeffPhase_sync_enable (w : ℕ) (rst : ℕ → Bool) (t : ℕ) :
    twiddleStageTwoPhase w false rst (fun _ => true) t =
      twiddleStageTwoPhase w false rst (fun _ => false) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [twiddleStageTwoPhase,ih]

theorem coeffGenStageAddress_sync_enable (p : CoeffGenP) (stage : ℕ)
    (ha : p.async=false) (rst : ℕ → Bool) (t : ℕ) :
    coeffGenStageAddress p stage rst (fun _ => true) t =
      coeffGenStageAddress p stage rst (fun _ => false) t := by
  simp [coeffGenStageAddress,ha,coeffPhase_sync_enable]

/-- At stage-three depth one, the source counter and reverse block present the
    declared ROM in physical 0,2,1,3 order, repeating every four samples. -/
theorem fftBiplexEightResolved_coeff_address (marker index : ℕ) :
    coeffGenStageAddress fftBiplexEightResolvedCoeffP 3
      (syncImpulse marker) (fun _ => true) (marker+1+index) =
      reverseBits 2 (index%4) := by
  rw [coeffGenStageAddress_sync_enable fftBiplexEightResolvedCoeffP 3
    (by decide) (syncImpulse marker) (marker+1+index)]
  have h := biplexSource_coefficient_address fftBiplexEightResolvedCoeffP
    3 marker index (by decide)
  simpa [fftBiplexEightResolvedCoeffP,fftBiplexEightResolvedTwiddleP,
    fftBiplexEightResolvedButterflyP,fftBiplexEightResolvedStageP,
    fftBiplexCoreParams,fftBiplexEightP,biplexCoreStageParams,
    fftStageNButterfly,butterflyTwiddleParams,twiddleGeneralCoeffParams] using h

/-- Actual coefficient-generator output at its selected source clock equals
    the same declared packed word used by the numerical accuracy certificate. -/
theorem fftBiplexEightResolved_coeff_sem_frame_word
    (ins : Array CGTableStream) (T marker index : ℕ)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some (syncTV (syncImpulse marker s)))
    (fuel : ℕ)
    (ht : marker+1+index+coeffGenStageLatency fftBiplexEightResolvedCoeffP 3≤T) :
    ((Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T)[0]?.bind
        (·[marker+1+index+coeffGenStageLatency fftBiplexEightResolvedCoeffP 3]?)).getD none =
      some ⟨{w:=36},fftBiplexEightResolvedCoefficientWord index⟩ := by
  have hl : coeffGenStageLatency fftBiplexEightResolvedCoeffP 3 ≤
      marker+1+index+coeffGenStageLatency fftBiplexEightResolvedCoeffP 3 := by omega
  rw [fftBiplexEightResolved_coeff_sem_after ins T (syncImpulse marker) hr fuel
      (marker+1+index+coeffGenStageLatency fftBiplexEightResolvedCoeffP 3) ht hl]
  rw [show marker+1+index+coeffGenStageLatency fftBiplexEightResolvedCoeffP 3-
      coeffGenStageLatency fftBiplexEightResolvedCoeffP 3=marker+1+index by omega,
    fftBiplexEightResolved_coeff_address marker index]
  rfl

end Casper.FFT
