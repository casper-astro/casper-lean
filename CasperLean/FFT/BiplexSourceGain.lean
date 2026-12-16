/- Stage-constant reference gains matched to real source shift modes. -/
import CasperLean.FFT.BiplexScaledBounds
import CasperLean.FFT.BiplexDecodedRecurrence

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.Fixed

/-- Reference downshift for each stage. Growth and hardcoded modes are taken
from the source masks; the dynamic case is an explicit stage-level choice. -/
def biplexSourceDown (c : BiplexCoreP) (dynamic : ℕ → Bool) (k : ℕ) : Bool :=
  let sp := biplexCoreStageParams c k
  if sp.bitgrowth then false else if sp.hardcodeShifts then sp.downshift else dynamic k

/-- The reference complex gain and its real norm. -/
noncomputable def biplexSourceGain (c : BiplexCoreP) (dynamic : ℕ → Bool) (k : ℕ) : ℂ :=
  if biplexSourceDown c dynamic k then 1/2 else 1

noncomputable def biplexSourceGainBound (c : BiplexCoreP) (dynamic : ℕ → Bool) (k : ℕ) : ℝ :=
  if biplexSourceDown c dynamic k then 1/2 else 1

/-- Only a dynamic stage needs a hypothesis relating the chosen reference to
its actual sampled shift; growth and hardcoded modes follow source masks. -/
theorem biplexSourceDown_eq_sample (c : BiplexCoreP) (dynamic : ℕ → Bool) (k shift : ℕ)
    (h : (biplexCoreStageParams c k).bitgrowth=false →
      (biplexCoreStageParams c k).hardcodeShifts=false → decide (shift=1)=dynamic k) :
    biplexSourceDown c dynamic k =
      biplexOutputDown (fftStageNButterfly (biplexCoreStageParams c k)) shift := by
  cases hg : (biplexCoreStageParams c k).bitgrowth <;>
    cases hh : (biplexCoreStageParams c k).hardcodeShifts <;>
      simp [biplexSourceDown,biplexOutputDown,fftStageNButterfly,hg,hh] at *
  exact h.symm

/-- The chosen gain is exactly the actual physical shift scale when the
preceding dynamic-reference condition holds. -/
theorem biplexSourceGain_eq_sample (c : BiplexCoreP) (dynamic : ℕ → Bool) (k shift : ℕ)
    (h : (biplexCoreStageParams c k).bitgrowth=false →
      (biplexCoreStageParams c k).hardcodeShifts=false → decide (shift=1)=dynamic k) :
    biplexSourceGain c dynamic k =
      ((biplexShiftScale (biplexOutputDown (fftStageNButterfly (biplexCoreStageParams c k)) shift) : ℚ) : ℂ) := by
  rw [←biplexSourceDown_eq_sample c dynamic k shift h]
  cases hd : biplexSourceDown c dynamic k <;>
    norm_num [biplexSourceGain,biplexShiftScale,hd]

@[simp] theorem biplexSourceGain_norm (c : BiplexCoreP) (dynamic : ℕ → Bool) (k : ℕ) :
    ‖biplexSourceGain c dynamic k‖=biplexSourceGainBound c dynamic k := by
  cases hd : biplexSourceDown c dynamic k <;> norm_num [biplexSourceGain,biplexSourceGainBound,hd]

/-- Number of chosen source/reference half shifts through each stage. -/
def biplexSourceShiftCount (c : BiplexCoreP) (dynamic : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => biplexSourceShiftCount c dynamic k+(if biplexSourceDown c dynamic (k+1) then 1 else 0)

/-- A stage-constant source/reference schedule gives exactly 2^(-count) gain. -/
theorem biplexSourceGain_product (c : BiplexCoreP) (dynamic : ℕ → Bool) (N : ℕ) :
    biplexGainProduct (biplexSourceGain c dynamic) N =
      (1/2 : ℂ)^(biplexSourceShiftCount c dynamic N) := by
  induction N with
  | zero => simp [biplexGainProduct,biplexSourceShiftCount]
  | succ N ih =>
    rw [biplexGainProduct,biplexSourceShiftCount,ih]
    cases hd : biplexSourceDown c dynamic (N+1) <;>
      simp [biplexSourceGain,hd,pow_succ,mul_comm]

end Casper.FFT
