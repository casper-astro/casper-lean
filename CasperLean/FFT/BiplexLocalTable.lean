/- Exact table coefficient/data consumption at a single source sample.
Actual ROM words, the quarter endpoint clamp and finite-width product/conversion
are retained. The equality explicitly proves pipeline alignment. -/
import CasperLean.FFT.BiplexLocalPrimitives
import CasperLean.Blocks.TwiddleGeneralTableTiming

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual encoded table multiplication and conversion, on one coefficient and
one packed B word. The output has one extra component bit, exactly as emitted. -/
def biplexTableNow (p : TwiddleP) (q : BusConvertQuant) (o : Ovf) (coefficient b : ℕ) : TV :=
  biplexConvertNow (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
    (biplexMultNow (twiddleGeneralMultCfg p).lanes
      (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits

/-- The multiplier consumes coefficient and already-delayed B on exactly the
same input cycle; each component uses the full source product width/BP. -/
theorem biplexTable_product_sample (p : TwiddleP) (stage : ℕ) (b : ℕ → TV)
    (rst en : ℕ → Bool) (t : ℕ) :
    tgTableProduct p stage b rst en (t+p.multLatency+p.addLatency)=
      biplexMultNow (twiddleGeneralMultCfg p).lanes
        (replicatedBits p.nInputs (2*p.coeffBitWidth) (tgTableCoefficient p stage rst en t).bits)
        (delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits) t) := by
  unfold tgTableProduct busMultTwiddleOutput
  rw [show t+p.multLatency+p.addLatency=t+(twiddleGeneralMultLatency p).total by
    simp [twiddleGeneralMultLatency,BusMultComplexLatency.total,Nat.add_assoc],biplexMult_sample]
  rfl

/-- A complete child pipeline samples B at t and the coefficient at t+Lc.
Thus the coefficient is beyond its absolute ROM fill even for the first such
sample; no unsupported reset-clears-ROM assumption is introduced. -/
theorem biplexTable_sample (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) :
    tgTableOutput p stage q o b rst en (t+tgTableLatency p)=
      biplexTableNow p q o (tgTableCoefficient p stage rst en (t+tgTableCoeffLatency p)).bits (b t).bits := by
  rw [show t+tgTableLatency p=(t+tgTableCoeffLatency p+p.multLatency+p.addLatency)+p.convLatency by
    unfold tgTableLatency; omega,tgTableOutput,biplexConvert_sample,biplexTable_product_sample,delayed_add]
  rfl

/-- The consumed coefficient is exactly the actual source ROM/sign lookup at
B's original address cycle, retaining all shared/packed/quarter behavior. -/
theorem biplexTable_sample_lookup (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf) (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) :
    tgTableOutput p stage q o b rst en (t+tgTableLatency p)=
      biplexTableNow p q o
        (coeffGenStageDefaultLookup (twiddleGeneralCoeffParams p) stage
          (coeffGenStageAddress (twiddleGeneralCoeffParams p) stage rst en t)).bits (b t).bits := by
  rw [biplexTable_sample,tgTableCoefficient_after p stage d rst en (t+tgTableCoeffLatency p) (by omega)]
  simp only [Nat.add_sub_cancel_right]

/-- Actual encoded coefficient for the source frame index. This is a ROM word,
not the ideal root-of-unity power with a similarly named exponent. -/
def biplexTableFrameCoefficient (p : TwiddleP) (stage index : ℕ) : TV :=
  coeffGenStageDefaultLookup (twiddleGeneralCoeffParams p) stage
    (reverseBits (stage-1) (index/2^(p.FFTSize-stage)%2^(stage-1)))

/-- Exact isolated-frame alignment of coefficient address and B data. -/
theorem biplexTable_sample_frame (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (ha : p.async=false) (q : BusConvertQuant) (o : Ovf) (b : ℕ → TV) (marker index : ℕ) :
    tgTableOutput p stage q o b (syncImpulse marker) (fun _ => false)
      (marker+1+index+tgTableLatency p)=
      biplexTableNow p q o (biplexTableFrameCoefficient p stage index).bits (b (marker+1+index)).bits := by
  rw [biplexTable_sample_lookup p stage d,biplexSource_coefficient_address _ stage marker index]
  · rfl
  · exact ha

end Casper.FFT
