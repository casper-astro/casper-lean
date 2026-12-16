/- Actual primitive arithmetic in the programmable sync-delay feedback path. -/
import CasperLean.Blocks.SyncDelayProgProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The source zero constant for the counter-width comparison. -/
theorem sdpRun_const_zero (w : ℕ) :
    (Prim.constant {w:=w} 0 "0").evalComb [] = some ⟨{w:=w},0⟩ := by
  simp [Prim.evalComb,fit,lo,hi,toBits]

/-- The source one constant is represented exactly at every positive width. -/
theorem sdpRun_const_one (w : ℕ) (hw : 0 < w) :
    (Prim.constant {w:=w} 1 "1").evalComb [] = some ⟨{w:=w},1⟩ := by
  have hpow : (1 : ℤ) < 2 ^ w := by
    have hn : (1 : ℕ) < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
    exact_mod_cast hn
  have hfit : fit .saturate false w (1 : ℤ) = 1 := by
    simp [fit,lo,hi]
    omega
  simp [Prim.evalComb,hfit,toBits,Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hpow]

/-- The actual relational primitive tests the counter against source zero. -/
theorem sdpRun_ne_zero (w c : ℕ) :
    (Prim.relational "a!=b" 0).evalComb [⟨{w:=w},c⟩,⟨{w:=w},0⟩] =
      some (syncTV (decide (c≠0))) := by
  simp [Prim.evalComb,syncTV,TV.val,ofBits]

/-- A sync pulse or a nonzero count enables the next counter step. -/
theorem sdpRun_or (c : ℕ) (b : Bool) :
    (Prim.logical .or 2 0).evalComb [syncTV b,syncTV (decide (c≠0))] =
      some (syncTV (b || decide (c≠0))) := by
  cases b <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or]

/-- The output comparator uses the source constant one, with no bypass. -/
theorem sdpRun_eq_one (w c : ℕ) :
    (Prim.relational "a=b" 0).evalComb [⟨{w:=w},1⟩,⟨{w:=w},c⟩] =
      some (syncTV (decide (c=1))) := by
  simp [Prim.evalComb,syncTV,TV.val,ofBits]
  norm_cast
  simp [eq_comm]

end Casper.Blocks
