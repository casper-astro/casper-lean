/- Exact reflected-address primitive arithmetic, including the source endpoint clamp. -/
import CasperLean.Blocks.CosinRunQuarterInputs
import CasperLean.Core.UserArithmeticProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csq_bits_nat (w a : ℕ) (ha : a<2^w) : toBits w (a:ℤ)=a := by
  have ha' : (a:ℤ)<2^w := by exact_mod_cast ha
  simp [toBits,Int.emod_eq_of_lt (Int.natCast_nonneg a) ha']

theorem cosinRunQuarter_endpoint_comb (w : ℕ) :
    (Prim.constant {w:=w+1} (2^w) (toString (2^w:ℕ))).evalComb [] =
      some ⟨{w:=w+1},2^w⟩ := by
  have hp : (0:ℤ)<2^w := by positivity
  have hlo : (0:ℤ)≤2^w := by positivity
  have hhi : (2:ℤ)^w≤2^(w+1)-1 := by rw [pow_succ]; omega
  have hb : 2^w<2^(w+1) := by
    have hp : 0<(2:ℕ)^w := by positivity
    rw [pow_succ]
    omega
  simp [Prim.evalComb,fit,lo,hi,min_eq_right hhi]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using csq_bits_nat (w+1) (2^w) hb

/-- The source subtractor uses one extra bit, so its reflected endpoint is representable. -/
theorem cosinRunQuarter_reflect_comb (w x L : ℕ) (hx : x<2^w) :
    (acAddSub true (w+1) L).evalComb [⟨{w:=w+1},2^w⟩,⟨{w:=w},x⟩] =
      some ⟨{w:=w+1},2^w-x⟩ := by
  have hz : (2:ℤ)^w-x=((2^w-x:ℕ):ℤ) := by
    simp [Nat.cast_sub (Nat.le_of_lt hx)]
  have hbound : 2^w-x<2^(w+1) := by
    have hp : 0<2^w := by positivity
    rw [pow_succ]
    omega
  have hbound' : ((2^w-x:ℕ):ℤ)<2^(w+1) := by exact_mod_cast hbound
  simp [acAddSub,Prim.evalComb,TV.val,ofBits,requant,fit,hz,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hbound',csq_bits_nat _ _ hbound]

/-- The source mux promotes its unequal unsigned widths to the larger width. -/
theorem cosinRunQuarter_mux_comb (w a b g L : ℕ) (ha : a<2^(w+1)) (hb : b<2^(w+1)) (hg : g<2) :
    (Prim.mux 2 L).evalComb [⟨{w:=1,bool:=true},g⟩,⟨{w:=w},a⟩,⟨{w:=w+1},b⟩] =
      some ⟨{w:=w+1},if g=0 then a else b⟩ := by
  have hc : g=0 ∨ g=1 := by omega
  rcases hc with rfl | rfl <;>
    simp [Prim.evalComb,TV.val,ofBits,csq_bits_nat _ _ ha,csq_bits_nat _ _ hb]

/-- Narrowing an unsigned reflected address saturates, including its one-past-end endpoint. -/
theorem cosinRunQuarter_convert_comb (w x L : ℕ) :
    (Prim.xconvert .unsigned w 0 .truncate .saturate L).evalComb [⟨{w:=w+1},x⟩] =
      some ⟨{w:=w},min x (2^w-1)⟩ := by
  have hp : 0<2^w := by positivity
  have hp' : (0:ℤ)<2^w := by positivity
  have hbound : min x (2^w-1)<2^w := by omega
  have hcast : (min x (2^w-1):ℕ) = min ((2:ℤ)^w-1) (x:ℤ) := by
    simp [Nat.cast_min,Nat.cast_sub (by omega : 1≤2^w),min_comm]
  have hz : (0:ℤ) ≤ min ((2:ℤ)^w-1) (x:ℤ) := by omega
  simp [Prim.evalComb,TV.val,ofBits,requant,fit,lo,hi]
  rw [max_eq_right hz,← hcast]
  exact csq_bits_nat _ _ hbound

end Casper.Blocks
