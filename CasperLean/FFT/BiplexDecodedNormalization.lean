/- The emitted dynamic normalization is exact at its widened source width. -/
import CasperLean.FFT.BiplexDecodedDynamic

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The concatenated source add/sub result fits its actual full precision lane. -/
theorem biplexArithmeticInteger_range (p : ButterflyP) (a b port i : ℕ)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    BiplexSignedRange (butterflyArithmeticBWidth p+1) (biplexArithmeticInteger p a b port i) := by
  have hf (w x : ℕ) : field (List.replicate (2*p.nInputs) w) x i<2^w := by
    have h := Casper.field_lt (List.replicate (2*p.nInputs) w) x i
    simpa [List.getD,List.getElem?_eq_getElem (by simpa using hi : i<(List.replicate (2*p.nInputs) w).length)] using h
  have h := biplexSignedAdd_range p.inputBitWidth (butterflyArithmeticBWidth p) hw
    (butterflyArithmeticBWidth_ge p) _ _ (hf _ a) (hf _ b) (port≠0)
  simpa [biplexArithmeticInteger] using h

/-- Changing to BP+1 with one extra output bit is exact: either the integer
is retained (downshift) or doubled (no downshift). -/
theorem biplexNormInteger_exact (p : ButterflyP) (down : Bool) (z : ℤ)
    (hz : BiplexSignedRange (butterflyArithmeticBWidth p+1) z) :
    biplexNormInteger p down z=if down then z else 2*z := by
  have hr : BiplexSignedRange (butterflyArithmeticBWidth p+2) (if down then z else 2*z) := by
    unfold BiplexSignedRange at *
    simp only [Nat.add_sub_cancel] at hz
    have he : butterflyArithmeticBWidth p+2-1=butterflyArithmeticBWidth p+1 := by omega
    rw [he,pow_succ]
    have hpow : (0:ℤ)<2^butterflyArithmeticBWidth p := by positivity
    cases down <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> omega
  have hquant : requant .truncate z (p.binPtIn+if down then 1 else 0) (p.binPtIn+1)=
      if down then z else 2*z := by
    cases down
    · simp [requant,show p.binPtIn≤p.binPtIn+1 by omega,mul_comm]
    · simp [requant_same]
  unfold biplexNormInteger
  rw [biplexDecoded_eq _ _ _ _ _ _ (by omega),hquant]
  exact biplexFit_exact _ _ _ (by omega) hr

/-- The actual source's dynamic normalization introduces no rounding or overflow. -/
theorem biplexNormNow_exact (p : ButterflyP) (down : Bool) (a b port i : ℕ)
    (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true (butterflyArithmeticBWidth p+2)
      (field (butterflyDynamicMuxWidths p) (biplexNormNow p down a b).bits (port*(2*p.nInputs)+i))=
      if down then biplexArithmeticInteger p a b port i else 2*biplexArithmeticInteger p a b port i := by
  rw [biplexNormNow_decoded p down a b port i hw hp hi,
    biplexNormInteger_exact p down _ (biplexArithmeticInteger_range p a b port i hw hi)]

/-- Exact physical scaling at BP+1. -/
theorem biplexNormInteger_dyadic (p : ButterflyP) (down : Bool) (z : ℤ)
    (hz : BiplexSignedRange (butterflyArithmeticBWidth p+1) z) :
    biplexDyadic (p.binPtIn+1) (biplexNormInteger p down z)=
      biplexDyadic (p.binPtIn+if down then 1 else 0) z := by
  rw [biplexNormInteger_exact p down z hz]
  cases down
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    unfold biplexDyadic
    push_cast
    rw [neg_add_rev,zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    norm_num
    ring
  · rfl

end Casper.FFT
