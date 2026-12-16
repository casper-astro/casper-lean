/- Exact sample-local source butterfly arithmetic and shift-consumption clock. -/
import CasperLean.FFT.BiplexLocalPrimitives

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexConcatNow (p : ButterflyP) (a b : ℕ) : ℕ :=
  (biplexAddNow (butterflyArithmeticLanes p false) a b).bits *
    2^(2*p.nInputs*(butterflyArithmeticBWidth p+1)) +
  (biplexAddNow (butterflyArithmeticLanes p true) a b).bits

def biplexGrowthNow (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) (a b : ℕ) : TV :=
  biplexConvertNow (butterflyGrowthLanes p q o) (biplexConcatNow p a b)

def biplexStaticNow (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) (a b : ℕ) : TV :=
  biplexConvertNow (butterflyStaticShiftLanes p q o)
    (if p.downshift then biplexConcatNow p a b%2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
      else biplexConcatNow p a b)

def biplexNormNow (p : ButterflyP) (down : Bool) (a b : ℕ) : TV :=
  biplexConvertNow (butterflyDynamicNormLanes p down)
    (if down then biplexConcatNow p a b%2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
      else biplexConcatNow p a b)

def biplexDynamicNow (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) (shift a b : ℕ) : TV :=
  biplexConvertNow (butterflyDynamicLanes p q o)
    (biplexMuxNow 2 (butterflyDynamicMuxWidths p)
      ⟨{w:=4*p.nInputs},replicatedBits (4*p.nInputs) 1 shift⟩
      (fun k => biplexNormNow p (k=1) a b)).bits

/-- Sum occupies the high half and difference the low half, with actual widths. -/
theorem biplexConcat_sample (p : ButterflyP) (x y : ℕ → ℕ) (t : ℕ) :
    butterflyArithmeticConcat p x y (t+butterflyPassAddL p)=biplexConcatNow p (x t) (y t) := by
  simp only [butterflyArithmeticConcat,butterflyArithmeticValue,biplexAdd_sample,biplexConcatNow]

/-- Bitgrowth retains the exact source output conversion after add/sub. -/
theorem biplexGrowth_sample (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) :
    butterflyGrowthData p q o x y (t+butterflyPassAddL p+p.convLatency)=
      biplexGrowthNow p q o (x t) (y t) := by
  rw [butterflyGrowthData,biplexConvert_sample,biplexConcat_sample]
  rfl

/-- Static downshift changes the converter input binary point exactly as emitted. -/
theorem biplexStatic_sample (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) :
    butterflyStaticShiftData p q o x y (t+butterflyPassAddL p+p.convLatency)=
      biplexStaticNow p q o (x t) (y t) := by
  rw [butterflyStaticShiftData,biplexConvert_sample]
  simp only [butterflyStaticShiftBits,biplexConcat_sample,biplexStaticNow]

theorem biplexNorm_sample (p : ButterflyP) (down : Bool) (x y : ℕ → ℕ) (t : ℕ) :
    butterflyDynamicNormValue p down x y (t+butterflyPassAddL p)=biplexNormNow p down (x t) (y t) := by
  change busConvertOutput _ 0 _ ((t+butterflyPassAddL p)+0)=_
  rw [biplexConvert_sample]
  simp only [butterflyDynamicNormSource,biplexConcat_sample,biplexNormNow]

/-- Dynamic selection reads the shift after its own fanout delay at the add/sub
output cycle. It need not be the shift at the original data cycle. -/
theorem biplexDynamic_sample (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift x y : ℕ → ℕ) (t : ℕ) :
    butterflyDynamicData p q o shift x y (t+butterflyPassAddL p+1+p.convLatency)=
      biplexDynamicNow p q o
        (delayed (butterflyDynamicFanLatency p) 0 shift (t+butterflyPassAddL p)) (x t) (y t) := by
  rw [butterflyDynamicData,biplexConvert_sample]
  simp only [butterflyDynamicMuxValue]
  rw [biplexMux_sample]
  simp only [biplexNorm_sample,butterflyDynamicSelector,biplexDynamicNow]

/-- Once shift replication has filled, its precise consumption time is visible. -/
theorem biplexDynamic_sample_shift_time (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift x y : ℕ → ℕ) (t : ℕ)
    (ht : butterflyDynamicFanLatency p≤t+butterflyPassAddL p) :
    butterflyDynamicData p q o shift x y (t+butterflyPassAddL p+1+p.convLatency)=
      biplexDynamicNow p q o (shift (t+butterflyPassAddL p-butterflyDynamicFanLatency p)) (x t) (y t) := by
  rw [biplexDynamic_sample,delayed_of_le 0 _ ht]

end Casper.FFT
