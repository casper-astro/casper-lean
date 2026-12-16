/- ROM-faithful startup and settled half-cycle lookup with actual saturating sign selection. -/
import CasperLean.Blocks.CosinRunSharedValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A settled source lookup, including the translated sign and actual saturating negation. -/
def cosinRunSharedLookup (p : CosinP) (q : Bool) (theta : ℕ) : ℕ :=
  let word := cosinRunSharedWord p (cosinRunHalfAddress p q theta)
  if cosinRunHalfFlagBit p q theta=0 then word
  else (negateValue p.nBits p.binPt .saturate ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},word⟩).bits

theorem cosinRunSharedData_after (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (ht : cosinLatency p≤t) :
    cosinRunSharedData p q theta t=cosinRunSharedLookup p q (theta (t-cosinLatency p)) := by
  have hpost : p.negLatency+p.muxLatency≤t := by unfold cosinLatency at ht; omega
  have hbr : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by unfold cosinLatency at ht; omega
  have haddr : cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at ht; unfold cosinRunAddressLatency; omega
  have hflag : cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at ht; unfold cosinRunAddressLatency; omega
  have htime : t-(p.negLatency+p.muxLatency)-p.bramLatency-cosinRunAddressLatency p=t-cosinLatency p := by
    unfold cosinRunAddressLatency cosinLatency; omega
  have htime' : t-(p.negLatency+p.muxLatency)-(cosinRunAddressLatency p+p.bramLatency)=t-cosinLatency p := by
    unfold cosinRunAddressLatency cosinLatency; omega
  simp [cosinRunSharedData,delayed,hpost,cosinRunInvertSelected,cosinRunSharedFlagTrace,hflag,htime',
    cosinRunSharedWordTrace,hbr,cosinRunSharedAddressTrace,haddr,htime,cosinRunInvertNegBits,cosinRunSharedLookup]

/-- Only RAM and output-register fill produce initial zero words; address fill is separate. -/
theorem cosinRunSharedData_startup (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (ht : t<p.bramLatency+p.negLatency+p.muxLatency) : cosinRunSharedData p q theta t=0 := by
  by_cases hp : p.negLatency+p.muxLatency≤t
  · have hb : ¬p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    simp [cosinRunSharedData,cosinRunInvertSelected,cosinRunSharedFlagTrace,
      cosinRunSharedWordTrace,delayed,hp,hb,hf]
  · simp [cosinRunSharedData,delayed,hp]

/-- Address and sign-control pipeline fill reads the initialized cosine entry zero with no negation. -/
theorem cosinRunSharedData_entry_zero (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    cosinRunSharedData p q theta t=cosinRunSharedWord p 0 := by
  have hp : p.negLatency+p.muxLatency≤t := by omega
  have hb : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
  have ha : ¬cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  simp [cosinRunSharedData,cosinRunInvertSelected,cosinRunSharedFlagTrace,
    cosinRunSharedWordTrace,cosinRunSharedAddressTrace,delayed,hp,hb,ha,hf]

theorem cosinRunSharedWord_fitted (p : CosinP) (a : ℕ) : cosinRunSharedWord p a<2^p.nBits := by
  exact toBits_lt _ _

theorem cosinRunSharedData_fitted (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ) :
    cosinRunSharedData p q theta t<2^p.nBits := by
  unfold cosinRunSharedData delayed
  split_ifs
  · unfold cosinRunInvertSelected
    split_ifs
    · unfold cosinRunSharedWordTrace delayed
      split_ifs
      · exact cosinRunSharedWord_fitted _ _
      · positivity
    · exact negateValue_bits_lt _ _ _ _
  · positivity

end Casper.Blocks
