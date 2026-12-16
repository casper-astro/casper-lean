/- Bounded-theta interpretation of the exact half-cycle address and sign arithmetic. -/
import CasperLean.Blocks.CosinRunHalfInputs

namespace Casper.Blocks

private theorem csh_half_power (p : CosinP) (hb : 2≤p.tableBits) :
    2^p.tableBits=2*2^(p.tableBits-1) := by
  have he : p.tableBits=(p.tableBits-1)+1 := by omega
  conv_lhs => rw [he,Nat.pow_succ]
  exact Nat.mul_comm _ _

/-- For fitted theta, the actual quadrant translator rotates the negative-sine address
by one quarter of a full cycle, wrapping within the stored half-cycle. -/
theorem cosinRunHalfAddress_fitted (p : CosinP) (q : Bool) (hb : 2≤p.tableBits)
    (x : ℕ) (hx : x<2^p.tableBits) :
    cosinRunHalfAddress p q x=(x+(if q then 2^(p.tableBits-1) else 0))%2^p.tableBits := by
  have hp : 0<2^(p.tableBits-1) := by positivity
  have hd : x/2^(p.tableBits-1)<2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rwa [← csh_half_power p hb]
  have he := Nat.div_add_mod x (2^(p.tableBits-1))
  have hm : x/2^(p.tableBits-1)%4=x/2^(p.tableBits-1) := Nat.mod_eq_of_lt (by omega)
  cases q <;> unfold cosinRunHalfAddress cosinRunHalfShifted <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,hm,zero_add]
  · congr 1
    nlinarith
  · rw [Nat.mod_eq_of_lt (by omega : 1+x/2^(p.tableBits-1)<4)]
    congr 1
    nlinarith

/-- Fitted cosine addresses need no negation; negative sine changes sign at the middle
of the half-cycle input domain. This claims no numerical ideal-trig identity. -/
theorem cosinRunHalfFlagBit_fitted (p : CosinP) (q : Bool) (hb : 2≤p.tableBits)
    (x : ℕ) (hx : x<2^p.tableBits) :
    cosinRunHalfFlagBit p q x=if q then x/2^(p.tableBits-1) else 0 := by
  have hp : 0<2^(p.tableBits-1) := by positivity
  have hd : x/2^(p.tableBits-1)<2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rwa [← csh_half_power p hb]
  have hc : x/2^(p.tableBits-1)=0 ∨ x/2^(p.tableBits-1)=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hd)
  rcases hc with he | he <;> cases q <;>
    simp [cosinRunHalfFlagBit,cosinRunHalfShifted,he]

end Casper.Blocks
