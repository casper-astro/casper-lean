/- Exact packed half-cycle source words, controlled inversion and startup timing. -/
import CasperLean.Blocks.CosinRunPackedHalfValues
import CasperLean.Blocks.CosinRunHalfInterpretation

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csph_d2u_lt (n bp : ℕ) (x : Float) : d2u n bp x<2^n := by
  exact toBits_lt _ _

/-- Selecting a packed ROM component returns the actual generated, rounded/saturated Float word. -/
theorem cosinRunPackedHalfComponent_rom (p : CosinP) (q a : ℕ) (hq : q<2) :
    cosinRunPackedHalfComponent p q (cosinRomWord p (p.tableBits+1) a) =
      d2u p.nBits p.binPt (genVal (if q=0 then p.output0 else p.output1) p.phase (p.tableBits+1) a) := by
  have hr := csph_d2u_lt p.nBits p.binPt (genVal p.output0 p.phase (p.tableBits+1) a)
  have hi := csph_d2u_lt p.nBits p.binPt (genVal p.output1 p.phase (p.tableBits+1) a)
  interval_cases q
  · simp only [cosinRunPackedHalfComponent,ite_true,cosinRomWord]
    rw [Nat.mul_comm (d2u p.nBits p.binPt (genVal p.output0 p.phase (p.tableBits+1) a)) (2^p.nBits),
      Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi,add_zero,Nat.mod_eq_of_lt hr]
  · simp [cosinRunPackedHalfComponent,cosinRomWord,Nat.add_mod,Nat.mod_eq_of_lt hi]

def cosinRunPackedHalfLookup (p : CosinP) (q theta : ℕ) : ℕ :=
  let word := cosinRunPackedHalfComponent p q
    (cosinRomWord p (p.tableBits+1) (cosinRunHalfAddress p false theta))
  if cosinRunHalfFlagBit p false theta=0 then word
  else (negateValue p.nBits p.binPt .saturate ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},word⟩).bits

/-- Fitted half-cycle theta selects the exact packed source word without sign inversion. -/
theorem cosinRunPackedHalfLookup_fitted (p : CosinP) (hb : 2≤p.tableBits) (q theta : ℕ)
    (hq : q<2) (hx : theta<2^p.tableBits) :
    cosinRunPackedHalfLookup p q theta =
      d2u p.nBits p.binPt (genVal (if q=0 then p.output0 else p.output1) p.phase (p.tableBits+1) theta) := by
  have ha := cosinRunHalfAddress_fitted p false hb theta hx
  have hf := cosinRunHalfFlagBit_fitted p false hb theta hx
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mod_eq_of_lt hx] at ha hf
  simp only [cosinRunPackedHalfLookup,ha,hf,ite_true]
  exact cosinRunPackedHalfComponent_rom p q theta hq

theorem cosinRunPackedHalfData_after (p : CosinP) (q : ℕ) (theta : ℕ → ℕ) (t : ℕ)
    (ht : cosinLatency p≤t) :
    cosinRunPackedHalfData p theta q t=cosinRunPackedHalfLookup p q (theta (t-cosinLatency p)) := by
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
  simp [cosinRunPackedHalfData,delayed,hpost,cosinRunInvertSelected,cosinRunPackedHalfFlagTrace,hflag,htime',
    cosinRunPackedHalfWordTrace,hbr,haddr,htime,cosinRunInvertNegBits,cosinRunPackedHalfLookup]

/-- Only RAM and output-register fill produce initial zero words; address fill is separate. -/
theorem cosinRunPackedHalfData_startup (p : CosinP) (q : ℕ) (theta : ℕ → ℕ) (t : ℕ)
    (ht : t<p.bramLatency+p.negLatency+p.muxLatency) : cosinRunPackedHalfData p theta q t=0 := by
  by_cases hp : p.negLatency+p.muxLatency≤t
  · have hb : ¬p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    simp [cosinRunPackedHalfData,cosinRunInvertSelected,cosinRunPackedHalfFlagTrace,
      cosinRunPackedHalfWordTrace,delayed,hp,hb,hf,cosinRunPackedHalfComponent]
  · simp [cosinRunPackedHalfData,delayed,hp]

/-- Address and sign-control pipeline fill reads the initialized cosine entry zero with no negation. -/
theorem cosinRunPackedHalfData_entry_zero (p : CosinP) (q : ℕ) (theta : ℕ → ℕ) (t : ℕ)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    cosinRunPackedHalfData p theta q t=cosinRunPackedHalfComponent p q (cosinRomWord p (p.tableBits+1) 0) := by
  have hp : p.negLatency+p.muxLatency≤t := by omega
  have hb : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
  have ha : ¬cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  simp [cosinRunPackedHalfData,cosinRunInvertSelected,cosinRunPackedHalfFlagTrace,
    cosinRunPackedHalfWordTrace,delayed,hp,hb,ha,hf]

theorem cosinRunPackedHalfData_fitted (p : CosinP) (theta : ℕ → ℕ) (q t : ℕ) :
    cosinRunPackedHalfData p theta q t<2^p.nBits := by
  unfold cosinRunPackedHalfData delayed
  split_ifs
  · unfold cosinRunInvertSelected
    split_ifs
    · unfold cosinRunPackedHalfComponent
      split_ifs <;> exact Nat.mod_lt _ (by positivity)
    · exact negateValue_bits_lt _ _ _ _
  · positivity

end Casper.Blocks
