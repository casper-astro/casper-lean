/- Late-suffix causality of the actual butterfly's pure encoded data stages.
No ideal arithmetic or coefficient equality is used. -/
import CasperLean.Blocks.FftStageNSyncBramInitAllValues
import CasperLean.Blocks.ButterflyDynamicShiftOutputs
import CasperLean.FFT.BiplexLocalPrimitives

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Equal sampled inputs give equal original add/sub concatenation once its
registered arithmetic stage has passed that sample. -/
theorem fsbInitArithmetic_congr_sample (p : ButterflyP) (a b c d : ℕ → ℕ) (s : ℕ)
    (ha : a s=c s) (hb : b s=d s) :
    butterflyArithmeticConcat p a b (s+butterflyPassAddL p)=
      butterflyArithmeticConcat p c d (s+butterflyPassAddL p) := by
  simp [butterflyArithmeticConcat,butterflyArithmeticValue,biplexAdd_sample,ha,hb]

/-- Once input agreement has crossed the original add and conversion delays,
the bitgrowth output is independent of earlier data samples. -/
theorem fsbInitGrowth_suffix (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b c d : ℕ → ℕ) (C T t : ℕ)
    (ha : ∀ s, C ≤ s → s≤T → a s=c s) (hb : ∀ s, C ≤ s → s≤T → b s=d s)
    (ht : t≤T) (hcut : C+butterflyPassAddL p+p.convLatency≤t) :
    butterflyGrowthData p q o a b t=butterflyGrowthData p q o c d t := by
  let s := t-(butterflyPassAddL p+p.convLatency)
  have hs : C ≤ s := by dsimp [s]; omega
  have hst : s≤T := by dsimp [s]; omega
  have hv := fsbInitArithmetic_congr_sample p a b c d s (ha s hs hst) (hb s hs hst)
  rw [show t=(s+butterflyPassAddL p)+p.convLatency by dsimp [s]; omega]
  simp [butterflyGrowthData,biplexConvert_sample,hv]

/-- The source hardcoded-shift scaling is combinational, so it has the same
registered suffix cutoff as the bitgrowth branch. -/
theorem fsbInitStatic_suffix (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (a b c d : ℕ → ℕ) (C T t : ℕ)
    (ha : ∀ s, C ≤ s → s≤T → a s=c s) (hb : ∀ s, C ≤ s → s≤T → b s=d s)
    (ht : t≤T) (hcut : C+butterflyPassAddL p+p.convLatency≤t) :
    butterflyStaticShiftData p q o a b t=butterflyStaticShiftData p q o c d t := by
  let s := t-(butterflyPassAddL p+p.convLatency)
  have hs : C ≤ s := by dsimp [s]; omega
  have hst : s≤T := by dsimp [s]; omega
  have hv := fsbInitArithmetic_congr_sample p a b c d s (ha s hs hst) (hb s hs hst)
  rw [show t=(s+butterflyPassAddL p)+p.convLatency by dsimp [s]; omega]
  simp [butterflyStaticShiftData,biplexConvert_sample,butterflyStaticShiftBits,hv]

/-- The dynamic source path adds its real one-cycle mux; its shift stream is
left at the actual sampled control clock on both sides. -/
theorem fsbInitDynamic_suffix (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift a b c d : ℕ → ℕ) (C T t : ℕ)
    (ha : ∀ s, C ≤ s → s≤T → a s=c s) (hb : ∀ s, C ≤ s → s≤T → b s=d s)
    (ht : t≤T) (hcut : C+butterflyPassAddL p+1+p.convLatency≤t) :
    butterflyDynamicData p q o shift a b t=butterflyDynamicData p q o shift c d t := by
  let s := t-(butterflyPassAddL p+1+p.convLatency)
  have hs : C ≤ s := by dsimp [s]; omega
  have hst : s≤T := by dsimp [s]; omega
  have hv := fsbInitArithmetic_congr_sample p a b c d s (ha s hs hst) (hb s hs hst)
  rw [show t=((s+butterflyPassAddL p)+1)+p.convLatency by dsimp [s]; omega]
  simp [butterflyDynamicData,butterflyDynamicMuxValue,biplexMux_sample,
    biplexMuxNow,butterflyDynamicNormValue,busConvertOutput,busConvertLaneValue,delayed,
    butterflyDynamicNormSource,hv]

end Casper.Blocks
