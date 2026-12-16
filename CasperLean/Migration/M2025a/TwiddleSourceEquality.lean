/- Direct retained-source-function equality for the complete selected represented
counter-driven twiddle. Fin inputs derive every needed width/fit fact. Raw HDL,
frontend/extraction and primitive/vendor semantics remain external boundaries. -/
import CasperLean.Migration.M2025a.TwiddleSourceAlgebra

namespace Casper.Migration.M2025a.TwiddleSource
open Casper.Fixed Casper.Blocks Casper.FFT Casper.HW
open Casper.Migration.M2025a SignedProduct ProductComposition TwiddleArithmetic
open TwiddleSourceAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def typed (x : Nat → Fin (2^36)) (t : Nat) : TV := ⟨{w:=36},(x t).val⟩

theorem coefficient_source (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    (fftBiplexEightResolvedCoefficientTimed sync t).bits =
      (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 t).val := by
  let theta := TwiddleCounter.sourceTheta sync (fun _ => true)
  have htheta : (fun s => (theta s).val) =
      coeffGenStageAddress fftBiplexEightResolvedCoeffP 3 sync (fun _ => true) := by
    funext s
    exact coeffGenStage_theta_eq fftBiplexEightResolvedCoeffP 3 (by decide +kernel)
      (by decide +kernel) fftBiplexEightResolvedPlan TwiddleCounter.stage_plan_input sync (fun _ => true) s
  change _=(coefficientWord theta rise clock0 t).val
  simp only [coefficientWord,Stage3Packing.coefficient36,Stage3Packing.coefficientPieces,
    TwiddlePacking.coefficientAt,Fin.val_mk,Casper.concat,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  rw [CoefficientNet.run_source false theta rise clock0 t,CoefficientNet.run_source true theta rise clock0 t,htheta]
  rfl

theorem table_after6 (sync : Nat → Bool) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 6≤t) :
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate
      (fftBiplexEightResolvedCoefficientTimed sync t).bits (b (t-6)).val).bits =
      Casper.concat [(quantized (realInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-6)),19),
        (quantized (imaginaryInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-6)),19)] := by
  rw [coefficient_source sync rise clock0 t,table_now]
  have hr : component false (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 t)
      (b (t-6)) = realInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-6) := by
    simp only [component,Bool.false_eq_true,ite_false,select_coefficient,phasePort]
    rw [CoefficientNet.after false _ rise clock0 t ht,CoefficientNet.after true _ rise clock0 t ht]
    rfl
  have hi : component true (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 t)
      (b (t-6)) = imaginaryInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-6) := by
    simp only [component,ite_true,select_coefficient,phasePort]
    rw [CoefficientNet.after false _ rise clock0 t ht,CoefficientNet.after true _ rise clock0 t ht]
    rfl
  rw [hr,hi]

theorem source_after10 (sync : Nat → Bool) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) :
    (fftBiplexEightResolvedTwiddleOutput (typed b) sync t).bits =
      Casper.concat [(quantized (realInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-10)),19),
        (quantized (imaginaryInteger (TwiddleCounter.sourceTheta sync (fun _ => true)) b (t-10)),19)] := by
  have h := congrArg TV.bits (fftBiplexEightResolvedTwiddleOutput_sample (typed b) sync (t-10))
  have he : t-10+tgTableLatency fftBiplexEightResolvedTwiddleP=t := by change t-10+10=t; omega
  rw [he] at h
  rw [h]
  rw [show tgTableCoeffLatency fftBiplexEightResolvedTwiddleP=6 by decide +kernel]
  have hv := table_after6 sync b rise clock0 (t-10+6) (by omega)
  simpa only [show t-10+6-6=t-10 by omega,typed] using hv

theorem product_zero (a : Fin (2^36)) : productBits a ⟨0,by decide⟩=0 := by
  simp [productBits,component,select,Casper.field,ofBits,toBits,Casper.concat]

theorem source_product_startup (sync : Nat → Bool) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<9) :
    (fftBiplexEightResolvedProduct (typed b) sync t).bits=0 := by
  by_cases h3 : t<3
  · unfold fftBiplexEightResolvedProduct
    rw [busMultTwiddleOutput_startup _ _ _ _ t (by change t<3; exact h3)]
  · have he : t=(t-3)+fftBiplexEightResolvedTwiddleP.multLatency+
        fftBiplexEightResolvedTwiddleP.addLatency := by change t=t-3+2+1; omega
    rw [he,fftBiplexEightResolvedProduct_sample]
    have hz : delayed (tgTableCoeffLatency fftBiplexEightResolvedTwiddleP) 0
        (fun s => (typed b s).bits) (t-3)=0 := by
      change delayed 6 0 _ (t-3)=0
      simp [delayed,show ¬6≤t-3 by omega]
    rw [hz,coefficient_source sync rise clock0 (t-3)]
    change (biplexMultNow [lane]
      (replicatedBits 1 36 (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 (t-3)).val) 0).bits=0
    rw [show replicatedBits 1 36
      (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 (t-3)).val=
      (coefficientWord (TwiddleCounter.sourceTheta sync (fun _ => true)) rise clock0 (t-3)).val by
        simp [replicatedBits,Casper.concat]]
    exact (mult_now _ ⟨0,by decide⟩).trans (product_zero _)

theorem converter_zero : (biplexConvertNow converter 0).bits=0 := by decide +kernel

theorem source_startup (sync : Nat → Bool) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<10) :
    (fftBiplexEightResolvedTwiddleOutput (typed b) sync t).bits=0 := by
  cases t with
  | zero =>
    unfold fftBiplexEightResolvedTwiddleOutput
    rw [busConvertOutput_startup _ _ _ 0 (by change 0<1; decide)]
  | succ s =>
    unfold fftBiplexEightResolvedTwiddleOutput
    change (busConvertOutput converter 1 (fun t => (fftBiplexEightResolvedProduct (typed b) sync t).bits) (s+1)).bits=0
    rw [biplexConvert_sample,source_product_startup sync b rise clock0 s (by omega)]
    exact converter_zero

/-- Direct BWO word equality on every clock, including all ten startup clocks.
No output/pin equality or no-overflow/fit premise is supplied. -/
theorem bwo_source (sync ce : Nat → Bool) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    TwiddleCounter.publicBwo sync ce b rise clock0 t =
      (fftBiplexEightResolvedTwiddleOutput (typed b) sync t).bits := by
  by_cases ht : 10≤t
  · have hn := (TwiddleCounter.all_ports_after10 sync ce (fun _ => true)
      (fun _ => ⟨0,by decide⟩) b rise clock0 ceHigh t ht).1
    exact hn.trans (source_after10 sync b rise clock0 t ht).symm
  · rw [(TwiddleCounter.all_ports_startup sync ce (fun _ => ⟨0,by decide⟩) b rise clock0 ceHigh t (by omega)).1,
      source_startup sync b rise clock0 t (by omega)]

#print axioms coefficient_source
#print axioms table_after6
#print axioms source_after10
#print axioms source_product_startup
#print axioms source_startup
#print axioms bwo_source
end Casper.Migration.M2025a.TwiddleSource
