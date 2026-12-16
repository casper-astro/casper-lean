/- ROM-faithful startup and settled quarter-cycle lookup with actual saturating sign selection. -/
import CasperLean.Blocks.CosinRunQuarterSharedValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A settled source lookup, including the translated sign and actual saturating negation. -/
def cosinRunQuarterSharedLookup (p : CosinP) (q : Bool) (theta : ℕ) : ℕ :=
  let word := cosinRunQuarterSharedWord p (cosinRunQuarterAddress p q theta)
  if cosinRunQuarterFlagBit p q theta=0 then word
  else (negateValue p.nBits p.binPt .saturate ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},word⟩).bits

/-- The actual cosine-at-zero path reads the last stored sine sample after endpoint clipping. -/
theorem cosinRunQuarterSharedLookup_cos_zero (p : CosinP) :
    cosinRunQuarterSharedLookup p false 0=cosinRunQuarterSharedWord p (2^(p.tableBits-1)-1) := by
  simp [cosinRunQuarterSharedLookup,cosinRunQuarterAddress_cos_zero,
    cosinRunQuarterFlagBit,cosinRunQuarterShifted]

theorem cosinRunQuarterSharedData_after (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (ht : cosinLatency p≤t) :
    cosinRunQuarterSharedData p q theta t=cosinRunQuarterSharedLookup p q (theta (t-cosinLatency p)) := by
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
  simp [cosinRunQuarterSharedData,delayed,hpost,cosinRunInvertSelected,cosinRunQuarterSharedFlagTrace,hflag,htime',
    cosinRunQuarterSharedWordTrace,hbr,cosinRunQuarterSharedAddressTrace,haddr,htime,cosinRunInvertNegBits,cosinRunQuarterSharedLookup]

/-- Only RAM and output-register fill produce initial zero words; address fill is separate. -/
theorem cosinRunQuarterSharedData_startup (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (ht : t<p.bramLatency+p.negLatency+p.muxLatency) : cosinRunQuarterSharedData p q theta t=0 := by
  by_cases hp : p.negLatency+p.muxLatency≤t
  · have hb : ¬p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    simp [cosinRunQuarterSharedData,cosinRunInvertSelected,cosinRunQuarterSharedFlagTrace,
      cosinRunQuarterSharedWordTrace,delayed,hp,hb,hf]
  · simp [cosinRunQuarterSharedData,delayed,hp]

/-- Address and sign-control pipeline fill reads the initialized sine entry zero with no negation. -/
theorem cosinRunQuarterSharedData_entry_zero (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    cosinRunQuarterSharedData p q theta t=cosinRunQuarterSharedWord p 0 := by
  have hp : p.negLatency+p.muxLatency≤t := by omega
  have hb : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
  have ha : ¬cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  simp [cosinRunQuarterSharedData,cosinRunInvertSelected,cosinRunQuarterSharedFlagTrace,
    cosinRunQuarterSharedWordTrace,cosinRunQuarterSharedAddressTrace,delayed,hp,hb,ha,hf]

theorem cosinRunQuarterSharedWord_fitted (p : CosinP) (a : ℕ) : cosinRunQuarterSharedWord p a<2^p.nBits := by
  exact toBits_lt _ _

theorem cosinRunQuarterSharedData_fitted (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (t : ℕ) :
    cosinRunQuarterSharedData p q theta t<2^p.nBits := by
  unfold cosinRunQuarterSharedData delayed
  split_ifs
  · unfold cosinRunInvertSelected
    split_ifs
    · unfold cosinRunQuarterSharedWordTrace delayed
      split_ifs
      · exact cosinRunQuarterSharedWord_fitted _ _
      · positivity
    · exact negateValue_bits_lt _ _ _ _
  · positivity

end Casper.Blocks
