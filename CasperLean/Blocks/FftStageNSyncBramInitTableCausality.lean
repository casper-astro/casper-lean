import CasperLean.Blocks.FftStageNSyncBramInitTableValues
import CasperLean.FFT.BiplexLocalPrimitives
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- The exact encoded table path consumes data after all source latency stages. -/
theorem fsbTable_sample (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst : ℕ → Bool) (s : ℕ) :
    tgTableOutput p stage q o b rst (fun _ => false) (s+tgTableLatency p)=
      biplexConvertNow (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
        (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
        (biplexMultNow (twiddleGeneralMultCfg p).lanes
          (replicatedBits (twiddleGeneralMultCfg p).n (2*(twiddleGeneralMultCfg p).cw)
            (tgTableCoefficient p stage rst (fun _ => false) (s+tgTableCoeffLatency p)).bits)
          (b s).bits).bits := by
  rw [show s+tgTableLatency p = (s+tgTableCoeffLatency p)+(twiddleGeneralMultLatency p).total+p.convLatency by
    simp [tgTableLatency,twiddleGeneralMultLatency,BusMultComplexLatency.total]; omega]
  simp [tgTableOutput,biplexConvert_sample,tgTableProduct,busMultTwiddleOutput,
    biplexMult_sample]

/-- Equal suffix data give equal registered table results, without a coefficient approximation. -/
theorem fsbTable_suffix (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b₁ b₂ : ℕ → TV) (rst : ℕ → Bool) (C T t : ℕ)
    (he : ∀ s, C ≤ s → s ≤ T → (b₁ s).bits=(b₂ s).bits)
    (ht : t≤T) (hc : C+tgTableLatency p≤t) :
    tgTableOutput p stage q o b₁ rst (fun _ => false) t =
      tgTableOutput p stage q o b₂ rst (fun _ => false) t := by
  let s := t-tgTableLatency p
  have hs : C ≤ s := by dsimp [s]; omega
  have hst : s ≤ T := by dsimp [s]; omega
  rw [show t=s+tgTableLatency p by dsimp [s]; omega, fsbTable_sample, fsbTable_sample, he s hs hst]
end Casper.Blocks
