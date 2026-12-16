/- Generated actual counter theta is composed into the accepted complete selected
represented twiddle interface. Source-mask agreement is derived below; global
CE high is distinct from the old optional functional async enable history. -/
import CasperLean.Migration.M2025a.CapturedCounter
import CasperLean.Migration.M2025a.TwiddleStartup

namespace Casper.Migration.M2025a.TwiddleCounter
open Casper.Fixed Casper.Blocks Casper.FFT Casper.Migration.M2025a
open TwiddleArithmetic ProductComposition ComplexProduct

/-- The old resolved stage3 plan is the existing source-generated plan, not a
new hand-written table substituted for a failed source computation. -/
theorem stage_plan_input :
    coeffGenTablePlan (coeffGenStageParams fftBiplexEightResolvedCoeffP 3) =
      .ok fftBiplexEightResolvedPlan := by
  have he : coeffGenStageParams fftBiplexEightResolvedCoeffP 3 = fftBiplexEightResolvedCoeffP := by rfl
  rw [he]; exact fftBiplexEightResolved_plan.1

theorem stage_mask :
    fftBiplexEightResolvedPlan.tableBits=2 ∧ fftBiplexEightResolvedPlan.inorder=true ∧
    (coeffGenStageParams fftBiplexEightResolvedCoeffP 3).stepPeriod=0 ∧
    (coeffGenStageParams fftBiplexEightResolvedCoeffP 3).async=false := by
  have h := coeffGenStage_plan_indices fftBiplexEightResolvedCoeffP 3 (by decide +kernel)
    (by decide +kernel) fftBiplexEightResolvedPlan stage_plan_input
  exact ⟨h.2,h.1,by decide +kernel,by decide +kernel⟩

theorem generated_theta_source (sync ce en : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    (CounterCapture.generatedTheta sync ce rise t).val =
      coeffGenStageTheta fftBiplexEightResolvedCoeffP 3 fftBiplexEightResolvedPlan sync en t := by
  rw [CounterCapture.generatedTheta_eq]
  exact Counter2.address_source (coeffGenStageContext fftBiplexEightResolvedCoeffP 3 fftBiplexEightResolvedPlan)
    stage_mask.1 stage_mask.2.2.1 stage_mask.2.2.2 stage_mask.2.1 sync ce en rise clock0 ceHigh t

def sourceTheta (sync en : Nat → Bool) (t : Nat) : Fin 4 :=
  ⟨coeffGenStageTheta fftBiplexEightResolvedCoeffP 3 fftBiplexEightResolvedPlan sync en t,by
    simpa using coeffGenStage_theta_fits fftBiplexEightResolvedCoeffP 3 (by decide +kernel)
      (by decide +kernel) fftBiplexEightResolvedPlan stage_plan_input sync en t⟩

theorem generated_history_source (sync ce en : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) :
    CounterCapture.generatedTheta sync ce rise = sourceTheta sync en := by
  funext t; apply Fin.ext; exact generated_theta_source sync ce en rise clock0 ceHigh t

def publicBwo (sync ce : Nat → Bool) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Nat :=
  bwo (CounterCapture.generatedTheta sync ce rise) b rise clock0 t

/-- No arbitrary theta input remains: the actual captured counter/reset/reverse
cone supplies it and is related to the old stage3 source address. -/
theorem all_ports_after10 (sync ce en : Nat → Bool) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true)
    (t : Nat) (ht : 10≤t) :
    publicBwo sync ce b rise clock0 t = Casper.concat
      [(quantized (realInteger (sourceTheta sync en) b (t-10)),19),
       (quantized (imaginaryInteger (sourceTheta sync en) b (t-10)),19)] ∧
    (∀ bit : Fin 36, PublicSideband.run a sync rise t ⟨bit.val,by omega⟩ = bitAt (a (t-10)).val bit.val) ∧
    PublicSideband.run a sync rise t ⟨36,by decide⟩ = (sync (t-10)).toNat := by
  unfold publicBwo
  rw [generated_history_source sync ce en rise clock0 ceHigh]
  exact TwiddleArithmetic.all_ports_after10 (sourceTheta sync en) a b sync rise clock0 t ht

theorem all_ports_startup (sync ce : Nat → Bool) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (_ceHigh : ∀ t, ce t=true) (t : Nat) (ht : t<10) :
    publicBwo sync ce b rise clock0 t=0 ∧ PublicSideband.run a sync rise t=(fun _ => 0) := by
  exact TwiddleStartup.all_ports_zero (CounterCapture.generatedTheta sync ce rise) a b sync rise clock0 t ht

/-- The sync marker describes the pre-transition sample at s, while phase zero
from that synchronous reset first describes input sample s+1 and output s+11. -/
theorem reset_alignment (sync ce : Nat → Bool) (a : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true)
    (s : Nat) (hs : sync s=true) :
    PublicSideband.run a sync rise (s+10) ⟨36,by decide⟩=1 ∧
    (CounterCapture.generatedTheta sync ce rise (s+1)).val=0 := by
  constructor
  · simpa [hs] using PublicSideband.sync_after a sync rise clock0 (s+10) (by omega)
  · rw [CounterCapture.generatedTheta_eq]
    exact (Counter2.reset_phase_zero sync ce rise clock0 ceHigh s hs).2

def zeroPhaseCoefficient (q : Bool) : Int :=
  ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords q 0)

theorem reset_data_after11 (sync ce : Nat → Bool) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true)
    (s : Nat) (hs : sync s=true) :
    publicBwo sync ce b rise clock0 (s+11) = Casper.concat
      [(quantized (zeroPhaseCoefficient false * dataInteger .real b (s+1) -
          zeroPhaseCoefficient true * dataInteger .imaginary b (s+1)),19),
       (quantized (zeroPhaseCoefficient true * dataInteger .real b (s+1) +
          zeroPhaseCoefficient false * dataInteger .imaginary b (s+1)),19)] := by
  have h := TwiddleArithmetic.all_ports_after10 (CounterCapture.generatedTheta sync ce rise)
    (fun _ => ⟨0,by decide⟩) b sync rise clock0 (s+11) (by omega)
  have hz : (CounterCapture.generatedTheta sync ce rise (s+1)).val=0 := by
    rw [CounterCapture.generatedTheta_eq]
    exact (Counter2.reset_phase_zero sync ce rise clock0 ceHigh s hs).2
  simpa only [publicBwo,realInteger,imaginaryInteger,coefficientInteger,
    show s+11-10=s+1 by omega,hz,zeroPhaseCoefficient] using h.1

#print axioms stage_mask
#print axioms generated_theta_source
#print axioms all_ports_after10
#print axioms all_ports_startup
#print axioms reset_alignment
#print axioms reset_data_after11
end Casper.Migration.M2025a.TwiddleCounter
