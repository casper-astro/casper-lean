/- Sample-local stage-two rotation, with the actual delayed reset and saturation. -/
import CasperLean.FFT.BiplexLocalPrimitives
import CasperLean.Blocks.TwiddleStageTwoOutput

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original interleaving and saturating negative-real path. -/
def biplexStageTwoNow (p : TwiddleP) (select word : ℕ) : TV :=
  mungeOutput (List.replicate (2*p.nInputs) p.inputBitWidth) (complexConjOutputOrder p.nInputs)
    .unsigned 0
    (if select=0 then
      complexConjHalf p.nInputs p.inputBitWidth word 0 * 2^(p.nInputs*p.inputBitWidth) +
        complexConjHalf p.nInputs p.inputBitWidth word 1
     else complexConjHalf p.nInputs p.inputBitWidth word 1 * 2^(p.nInputs*p.inputBitWidth) +
       twiddleStageTwoNegNow p (fun _ => word) 0)

theorem biplexStageTwo_neg_sample (p : TwiddleP) (x : ℕ → ℕ) (t : ℕ) :
    twiddleStageTwoNegNow p x t=twiddleStageTwoNegNow p (fun _ => x t) 0 := by
  simp [twiddleStageTwoNegNow,busNegateOutput,busNegateLaneValue,delayed,Function.comp_def]

/-- The delayed reset still leads the first selected data sample by one cycle. -/
theorem biplexStageTwo_select_frame (p : TwiddleP) (ha : p.async=false) (marker index : ℕ) :
    twiddleStageTwoSelect p (syncImpulse marker) (fun _ => false)
      (marker+1+index+p.bramLatency)=
      (index%2^(p.FFTSize-1))/2^(p.FFTSize-2)%2 := by
  unfold twiddleStageTwoSelect twiddleStageTwoRunPhase
  rw [ha,fsdFrame_delayed_impulse]
  have he : delayed p.bramLatency false (fun _ => false)=(fun _ => false) := by
    funext t
    simp [delayed]
  rw [he,fsdFrame_phase_impulse]
  simp only [show ¬marker+1+index+p.bramLatency≤ marker+p.bramLatency by omega,↓reduceIte]
  rw [show marker+1+index+p.bramLatency-(marker+p.bramLatency+1)=index by omega]

/-- At the full child latency, data and the true half-period selector have the
same original frame index. This retains the source saturating negation. -/
theorem biplexStageTwo_sample_frame (p : TwiddleP) (ha : p.async=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (x : ℕ → ℕ) (marker index : ℕ) :
    twiddleStageTwoData p x (syncImpulse marker) (fun _ => false)
      (marker+1+index+twiddleStageTwoLatency p)=
      biplexStageTwoNow p ((index%2^(p.FFTSize-1))/2^(p.FFTSize-2)%2) (x (marker+1+index)) := by
  rw [twiddleStageTwoData_after p x _ _ hm hl _ (by omega)]
  have htime : marker+1+index+twiddleStageTwoLatency p-twiddleStageTwoMca p=
      marker+1+index+p.bramLatency := by unfold twiddleStageTwoLatency; omega
  rw [htime,biplexStageTwo_select_frame p ha]
  simp only [Nat.add_sub_cancel_right,biplexStageTwo_neg_sample,biplexStageTwoNow]

end Casper.FFT
