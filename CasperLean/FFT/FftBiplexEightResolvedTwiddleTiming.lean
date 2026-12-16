/- Exact coefficient/data alignment after the actual resolved pipeline. -/
import CasperLean.FFT.FftBiplexEightResolvedTwiddleValues
import CasperLean.FFT.FftBiplexEightResolvedCoeffPhase
import CasperLean.FFT.BiplexLocalTable
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP

theorem fftBiplexEightResolvedCoefficientTimed_frame (marker index : ℕ) :
    fftBiplexEightResolvedCoefficientTimed (syncImpulse marker)
      (marker+1+index+tgTableCoeffLatency P)=
      ⟨{w:=36},fftBiplexEightResolvedCoefficientWord index⟩ := by
  unfold fftBiplexEightResolvedCoefficientTimed
  rw [coeffGenStageResolvedCanonicalValue_after fftBiplexEightResolvedCoeffP 3
    true fftBiplexEightResolvedWords (syncImpulse marker) (fun _ => true)
    (marker+1+index+tgTableCoeffLatency P) (by change 6 ≤ marker+1+index+6; omega)]
  rw [show marker+1+index+tgTableCoeffLatency P-
      coeffGenStageLatency fftBiplexEightResolvedCoeffP 3=marker+1+index by change marker+1+index+6-6=marker+1+index; omega,
    fftBiplexEightResolved_coeff_address]
  rfl

theorem fftBiplexEightResolvedProduct_sample (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) :
    fftBiplexEightResolvedProduct b rst (t+(P).multLatency+(P).addLatency)=
      biplexMultNow (twiddleGeneralMultCfg P).lanes
        (replicatedBits (P).nInputs (2*(P).coeffBitWidth)
          (fftBiplexEightResolvedCoefficientTimed rst t).bits)
        (delayed (tgTableCoeffLatency P) 0 (fun s => (b s).bits) t) := by
  unfold fftBiplexEightResolvedProduct busMultTwiddleOutput
  rw [show t+(P).multLatency+(P).addLatency=t+(twiddleGeneralMultLatency P).total by
    simp [twiddleGeneralMultLatency,BusMultComplexLatency.total,Nat.add_assoc],biplexMult_sample]
  rfl

theorem fftBiplexEightResolvedTwiddleOutput_sample (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) :
    fftBiplexEightResolvedTwiddleOutput b rst (t+tgTableLatency P)=
      biplexTableNow P .roundInf .saturate
        (fftBiplexEightResolvedCoefficientTimed rst (t+tgTableCoeffLatency P)).bits (b t).bits := by
  rw [show t+tgTableLatency P=(t+tgTableCoeffLatency P+(P).multLatency+(P).addLatency)+(P).convLatency by
    unfold tgTableLatency; omega,fftBiplexEightResolvedTwiddleOutput,biplexConvert_sample,
    fftBiplexEightResolvedProduct_sample,delayed_add]
  rfl

theorem fftBiplexEightResolvedTwiddleOutput_frame (b : ℕ → TV) (marker index : ℕ) :
    fftBiplexEightResolvedTwiddleOutput b (syncImpulse marker)
      (marker+1+index+tgTableLatency P)=
      biplexTableNow P .roundInf .saturate
        (fftBiplexEightResolvedCoefficientWord index) (b (marker+1+index)).bits := by
  rw [fftBiplexEightResolvedTwiddleOutput_sample,fftBiplexEightResolvedCoefficientTimed_frame]
end Casper.FFT
