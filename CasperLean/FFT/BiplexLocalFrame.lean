/- Settled-frame source operations at the original commutator sample indices. -/
import CasperLean.FFT.BiplexLocalStage

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source arithmetic on a single paired word. Dynamic shift is an explicit
sample, so this definition does not impose an unsupported shift/data alignment. -/
def biplexLocalNow (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port : ℕ) : TV :=
  let B := biplexLocalB p q o index b
  let value := if p.bitgrowth then biplexGrowthNow (fftStageNButterfly p) q o a B
    else if p.hardcodeShifts then biplexStaticNow (fftStageNButterfly p) q o a B
    else biplexDynamicNow (fftStageNButterfly p) q o shift a B
  ⟨{w:=fsnOutputWidth p},Casper.field [fsnOutputWidth p,fsnOutputWidth p] value.bits port⟩

/-- Actual dynamic control consumption at the add/sub output cycle. Before its
own fanout fills the source selector is zero, independently of data fill. -/
def biplexLocalShift (p : FftStageNP) (shift : ℕ → ℕ) (inputCycle : ℕ) : ℕ :=
  delayed (butterflyDynamicFanLatency (fftStageNButterfly p)) 0 (fsdShiftBit p shift)
    (inputCycle+biplexLocalTwiddleLatency p+butterflyPassAddL (fftStageNButterfly p))

/-- All arithmetic pipelines collapse at their actual sync latency. The
operand streams still contain the original twiddle operations at this step. -/
theorem biplexLocal_arithmetic_sample (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (a b shift : ℕ → ℕ) (marker : ℕ → Bool) (t port : ℕ) :
    fsdFrameArithmetic p q o a b shift marker (t+butterflySyncLatency (fftStageNButterfly p)) port=
      let A := fsdFrameOperandA p a t
      let B := fsdFrameOperandB p q o b marker t
      let value := if p.bitgrowth then biplexGrowthNow (fftStageNButterfly p) q o A B
        else if p.hardcodeShifts then biplexStaticNow (fftStageNButterfly p) q o A B
        else biplexDynamicNow (fftStageNButterfly p) q o
          (delayed (butterflyDynamicFanLatency (fftStageNButterfly p)) 0 (fsdShiftBit p shift)
            (t+butterflyPassAddL (fftStageNButterfly p))) A B
      ⟨{w:=fsnOutputWidth p},Casper.field [fsnOutputWidth p,fsnOutputWidth p] value.bits port⟩ := by
  have hL : butterflySyncLatency (fftStageNButterfly p)=
      butterflyPassAddL (fftStageNButterfly p)+(if p.bitgrowth ∨ p.hardcodeShifts then 0 else 1)+(fftStageNButterfly p).convLatency := rfl
  dsimp only [fsdFrameArithmetic]
  by_cases h1 : p.bitgrowth=true
  · simp only [h1,↓reduceIte,hL,true_or,Nat.add_zero]
    rw [←Nat.add_assoc,biplexGrowth_sample]
  · by_cases h2 : p.hardcodeShifts=true
    · simp only [h1,h2,Bool.false_eq_true,↓reduceIte,hL,or_true,Nat.add_zero]
      rw [←Nat.add_assoc,biplexStatic_sample]
    · simp only [h1,h2,Bool.false_eq_true,↓reduceIte,hL,false_or]
      rw [←Nat.add_assoc,←Nat.add_assoc,biplexDynamic_sample]

/-- Exact local frame recurrence: marker+1 is the original data origin;
coefficient address, phase, extra B bit and dynamic shift clock are all retained. -/
theorem biplexLocal_frame (p : FftStageNP) (d : BiplexLocalDomain p)
    (q : BusConvertQuant) (o : Ovf) (a b shift : ℕ → ℕ) (marker index port : ℕ) :
    fsdFrameArithmetic p q o a b shift (syncImpulse marker)
      (marker+1+index+fsnSyncLatency p) port=
      biplexLocalNow p q o index (biplexLocalShift p shift (marker+1+index))
        (a (marker+1+index)) (b (marker+1+index)) port := by
  rw [biplexLocal_latency]
  rw [←Nat.add_assoc (marker+1+index),biplexLocal_arithmetic_sample,biplexLocal_operandA,biplexLocal_operandB p d]
  rfl

/-- A stage's first complete commutator pair and every later sample are local
operations on those exact pair words, including pre-existing register startup. -/
theorem biplexLocal_machine_frame (p : FftStageNP) (d : BiplexLocalDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 index port : ℕ) :
    fsdFrameMachineOutput p q o t0 x y shift (fsdFrameStart p t0+index+fsnSyncLatency p) port=
      biplexLocalNow p q o index (biplexLocalShift p shift (fsdFrameStart p t0+index))
        (fsdFrameMachineA p t0 x y (fsdFrameStart p t0+index))
        (fsdFrameMachineB p t0 x y (fsdFrameStart p t0+index)) port := by
  have hstart : fsdFrameStart p t0-1+1=fsdFrameStart p t0 := by unfold fsdFrameStart; omega
  have h := biplexLocal_frame p d q o (fsdFrameMachineA p t0 x y) (fsdFrameMachineB p t0 x y)
    shift (fsdFrameStart p t0-1) index port
  simpa only [hstart,fsdFrameMachineOutput] using h

end Casper.FFT
