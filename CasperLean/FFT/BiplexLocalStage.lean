/- Local source-stage operands: actual stored coefficient words and exact latency. -/
import CasperLean.FFT.BiplexLocalArithmetic
import CasperLean.FFT.BiplexLocalTable
import CasperLean.FFT.BiplexLocalTwo

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Only numerical/source conditions needed to collapse the already-proved
machine recurrence. They are discharged by the actual distributed domain below. -/
structure BiplexLocalDomain (p : FftStageNP) : Prop where
  synchronous : p.async=false
  two_mca : p.FFTStage=2 → 0<twiddleStageTwoMca (butterflyTwiddleParams (fftStageNButterfly p))
  two_legal : p.FFTStage=2 → 2≤(butterflyTwiddleParams (fftStageNButterfly p)).bramLatency+
    (butterflyTwiddleParams (fftStageNButterfly p)).multLatency+
    (butterflyTwiddleParams (fftStageNButterfly p)).addLatency
  table : p.FFTStage≠1 → p.FFTStage≠2 →
    TwiddleGeneralTableDomain (butterflyTwiddleParams (fftStageNButterfly p)) p.FFTStage

theorem biplexLocal_domain (p : FftStageNP) (d : FftStageNSyncDomain p)
    (hd : fftStageNUsesBram p=false) : BiplexLocalDomain p := by
  cases d with
  | distPass h =>
    refine ⟨h.synchronous,?_,?_,?_⟩ <;> intros <;> have := h.stage_one <;> omega
  | bramPass _ h => have hh := h.use_bram; simp [hd] at hh
  | distTwo h =>
    refine ⟨h.synchronous,fun _ => h.mca_pos,fun _ => ?_,?_⟩
    · exact h.latency_legal
    · intro h1 h2
      exact False.elim (h2 h.stage_two)
  | bramTwo _ h => have hh := h.use_bram; simp [hd] at hh
  | distTable h =>
    refine ⟨h.synchronous,?_,?_,fun _ _ => (fsdTable_butterfly_domain p h).table⟩
    all_goals intro hs; have := h.stage_lower; omega
  | bramTable _ h => have hh := h.use_bram; simp [hd] at hh

def biplexLocalTwiddleLatency (p : FftStageNP) : ℕ :=
  if p.FFTStage=1 then 0 else if p.FFTStage=2 then butterflyStageTwoLatency (fftStageNButterfly p)
  else butterflyGeneralTableLatency (fftStageNButterfly p)

/-- Encoded B operand at a source frame index. Table stages keep the extra bit. -/
def biplexLocalB (p : FftStageNP) (q : BusConvertQuant) (o : Ovf) (index b : ℕ) : ℕ :=
  let tp := butterflyTwiddleParams (fftStageNButterfly p)
  if p.FFTStage=1 then b else if p.FFTStage=2 then
    (biplexStageTwoNow tp ((index%2^(tp.FFTSize-1))/2^(tp.FFTSize-2)%2) b).bits
  else (biplexTableNow tp q o (biplexTableFrameCoefficient tp p.FFTStage index).bits b).bits

theorem biplexLocal_latency (p : FftStageNP) :
    fsnSyncLatency p=biplexLocalTwiddleLatency p+butterflySyncLatency (fftStageNButterfly p) := by
  simp only [fsnSyncLatency,biplexLocalTwiddleLatency,butterflyGeneralTableTotalLatency]
  split_ifs <;> omega

theorem biplexLocal_operandA (p : FftStageNP) (a : ℕ → ℕ) (t : ℕ) :
    fsdFrameOperandA p a (t+biplexLocalTwiddleLatency p)=a t := by
  unfold fsdFrameOperandA biplexLocalTwiddleLatency
  split_ifs <;> simp [butterflyStageTwoA,butterflyGeneralTableA]

theorem biplexLocal_operandB (p : FftStageNP) (d : BiplexLocalDomain p)
    (q : BusConvertQuant) (o : Ovf) (b : ℕ → ℕ) (marker index : ℕ) :
    fsdFrameOperandB p q o b (syncImpulse marker)
      (marker+1+index+biplexLocalTwiddleLatency p)=biplexLocalB p q o index (b (marker+1+index)) := by
  by_cases h1 : p.FFTStage=1
  · simp [fsdFrameOperandB,biplexLocalTwiddleLatency,biplexLocalB,h1]
  · by_cases h2 : p.FFTStage=2
    · simp only [fsdFrameOperandB,biplexLocalTwiddleLatency,biplexLocalB,ite_eq_right h1,ite_eq_left h2,
        butterflyStageTwoB,butterflyStageTwoLatency]
      rw [biplexStageTwo_sample_frame _ d.synchronous (d.two_mca h2) (d.two_legal h2)]
    · simp only [fsdFrameOperandB,biplexLocalTwiddleLatency,biplexLocalB,h1,h2,↓reduceIte,
        butterflyGeneralTableB,butterflyGeneralTableLatency]
      rw [biplexTable_sample_frame _ _ (d.table h1 h2) d.synchronous]

end Casper.FFT
