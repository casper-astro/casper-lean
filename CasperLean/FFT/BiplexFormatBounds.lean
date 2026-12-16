/- Coarse finite-format bounds. These are range bounds, not claims of numerical
accuracy of generated ROM words or absence of quantizer/overflow effects. -/
import CasperLean.FFT.BiplexComplexTableBound

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Maximum absolute signed component magnitude in physical units. -/
def biplexFormatMagnitude (w : ℕ) (bp : ℤ) : ℚ :=
  (2:ℚ)^(w-1)*(2:ℚ)^(-bp)

theorem biplexFormatMagnitude_pos (w : ℕ) (bp : ℤ) :
    0<biplexFormatMagnitude w bp := by unfold biplexFormatMagnitude; positivity

/-- Every representable signed integer obeys its declared physical range. -/
theorem biplexDyadic_range_bound (w : ℕ) (bp z : ℤ) (hz : BiplexSignedRange w z) :
    |biplexDyadic bp z|≤biplexFormatMagnitude w bp := by
  obtain ⟨hlo,hhi⟩ := hz
  have ha : |z|≤(2:ℤ)^(w-1) := abs_le.mpr ⟨hlo,le_of_lt hhi⟩
  have ha' : |(z:ℚ)|≤(2:ℚ)^(w-1) := by exact_mod_cast ha
  unfold biplexDyadic biplexFormatMagnitude
  rw [abs_mul,abs_of_pos (show (0:ℚ)<2^(-bp) by positivity)]
  exact mul_le_mul_of_nonneg_right ha' (by positivity)

/-- Declared fields mask unrestricted raw packed words before signed decoding. -/
theorem biplexComponent_bound (n w word i : ℕ) (bp : ℤ) (hw : 0<w) (hi : i<n) :
    |biplexComponent n w bp word i|≤biplexFormatMagnitude w bp := by
  have hf := field_lt (List.replicate n w) word i
  have hh : field (List.replicate n w) word i<2^w := by
    simpa [List.getD,List.getElem?_replicate,hi] using hf
  exact biplexDyadic_range_bound w bp _ (ofBits_signed_bounds w _ hw hh)

/-- Conservative complex L1 bound from the two actual signed fields. -/
theorem biplexPackedComplex_bound (n w word lane : ℕ) (bp : ℤ) (hw : 0<w) (hl : lane<n) :
    ‖biplexPackedComplex n w bp word lane‖≤((2*biplexFormatMagnitude w bp:ℚ):ℝ) := by
  have h := biplexRatComplex_norm_box _ _ (biplexFormatMagnitude w bp) (biplexFormatMagnitude w bp)
    (biplexComponent_bound (2*n) w word (2*lane) bp hw (by omega))
    (biplexComponent_bound (2*n) w word (2*lane+1) bp hw (by omega))
  simpa only [biplexPackedComplex,two_mul] using h

/-- Either actual overflow policy returns a signed word in the stated width. -/
theorem biplexDecoded_bound (o : Ovf) (q : Quant) (w : ℕ) (bi bo z : ℤ) (hw : 0<w) :
    |biplexDyadic bo (biplexDecoded o q w bi bo z)|≤biplexFormatMagnitude w bo := by
  rw [biplexDecoded_eq o q w bi bo z hw]
  exact biplexDyadic_range_bound w bo _ (fit_signed_bounds o w _ hw)

/-- Unconditional actual converter displacement: output range plus input
magnitude. This may be large and must not be read as a rounding-error bound. -/
theorem biplexConversion_coarse (o : Ovf) (q : Quant) (w : ℕ) (bi bo z : ℤ) (hw : 0<w) :
    |biplexDyadic bo (biplexDecoded o q w bi bo z)-biplexDyadic bi z|≤
      biplexFormatMagnitude w bo+|biplexDyadic bi z| := by
  exact le_trans (abs_sub _ _) (add_le_add (biplexDecoded_bound o q w bi bo z hw) (le_refl _))

/-- Isolated overflow displacement in integer units, for the actual fit
function. No assumption that overflow is inactive is needed. -/
theorem biplexOverflow_coarse (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0<w) :
    |fit o true w z-z|≤(2:ℤ)^(w-1)+|z| := by
  obtain ⟨hlo,hhi⟩ := fit_signed_bounds o w z hw
  have h : |fit o true w z|≤(2:ℤ)^(w-1) := abs_le.mpr ⟨hlo,le_of_lt hhi⟩
  exact le_trans (abs_sub _ _) (add_le_add h (le_refl _))

/-- Normalized source coefficient components are bounded by one solely by
their signed format, independently of how the ROM was numerically generated. -/
theorem biplexFormatMagnitude_normalized (w : ℕ) (hw : 0<w) :
    biplexFormatMagnitude w ((w:ℤ)-1)=1 := by
  have he : (w:ℤ)-1=((w-1:ℕ):ℤ) := by omega
  unfold biplexFormatMagnitude
  rw [he,zpow_neg,zpow_natCast,mul_inv_cancel₀ (by positivity)]

end Casper.FFT
