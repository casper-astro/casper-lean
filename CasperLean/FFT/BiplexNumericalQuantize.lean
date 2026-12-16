/- Decoding and error decomposition at the actual encoded quantization boundary. -/
import CasperLean.FFT.BiplexNumericalFixed

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexEncoded (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) : ℕ :=
  toBits w (fit o true w (requant q z inputBp outputBp))

def biplexDecoded (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) : ℤ :=
  ofBits true w (biplexEncoded o q w inputBp outputBp z)

/-- Exact decoded integer, retaining both quantization and overflow. -/
theorem biplexDecoded_eq (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) (hw : 0<w) :
    biplexDecoded o q w inputBp outputBp z=fit o true w (requant q z inputBp outputBp) :=
  biplexDecode_fit o w _ hw

/-- The exact scaled error separates overflow from quantization. There is no
assumption that wrap or saturation is harmless. -/
theorem biplexDecoded_error (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) (hw : 0<w) :
    biplexQuantDen inputBp outputBp*biplexDecoded o q w inputBp outputBp z-
      z*biplexQuantNum inputBp outputBp=
    biplexQuantDen inputBp outputBp*
      (fit o true w (requant q z inputBp outputBp)-requant q z inputBp outputBp)+
      biplexQuantError q z inputBp outputBp := by
  rw [biplexDecoded_eq o q w inputBp outputBp z hw]
  unfold biplexQuantError
  ring

/-- A checked representability condition removes only overflow, leaving the
actual rounding residual explicit. -/
theorem biplexDecoded_noOverflow_error (o : Ovf) (q : Quant) (w : ℕ)
    (inputBp outputBp z : ℤ) (hw : 0<w)
    (hr : BiplexSignedRange w (requant q z inputBp outputBp)) :
    biplexQuantDen inputBp outputBp*biplexDecoded o q w inputBp outputBp z-
      z*biplexQuantNum inputBp outputBp=biplexQuantError q z inputBp outputBp := by
  rw [biplexDecoded_error o q w inputBp outputBp z hw,biplexFit_exact o w _ hw hr]
  simp

/-- Checked divisibility and representability imply exact dyadic rescaling. -/
theorem biplexDecoded_exact (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ)
    (hw : 0<w) (hr : BiplexSignedRange w (requant q z inputBp outputBp))
    (hd : biplexQuantDen inputBp outputBp ∣ z) :
    biplexQuantDen inputBp outputBp*biplexDecoded o q w inputBp outputBp z=
      z*biplexQuantNum inputBp outputBp := by
  rw [biplexDecoded_eq o q w inputBp outputBp z hw,biplexFit_exact o w _ hw hr]
  exact biplexRequant_exact q z inputBp outputBp hd

/-- Actual truncate error is one-sided after checked no-overflow. -/
theorem biplexDecoded_truncate_error (o : Ovf) (w : ℕ) (inputBp outputBp z : ℤ)
    (hw : 0<w) (hr : BiplexSignedRange w (requant .truncate z inputBp outputBp)) :
    -biplexQuantDen inputBp outputBp<
      biplexQuantDen inputBp outputBp*biplexDecoded o .truncate w inputBp outputBp z-
        z*biplexQuantNum inputBp outputBp ∧
    biplexQuantDen inputBp outputBp*biplexDecoded o .truncate w inputBp outputBp z-
      z*biplexQuantNum inputBp outputBp≤0 := by
  rw [biplexDecoded_noOverflow_error o .truncate w inputBp outputBp z hw hr]
  exact biplexRequant_truncate_error z inputBp outputBp

/-- Actual nearest error is at most half an output unit after checked no-overflow. -/
theorem biplexDecoded_nearest_error (o : Ovf) (q : Quant) (hq : q≠.truncate) (w : ℕ)
    (inputBp outputBp z : ℤ) (hw : 0<w) (hr : BiplexSignedRange w (requant q z inputBp outputBp)) :
    -biplexQuantDen inputBp outputBp≤
      2*(biplexQuantDen inputBp outputBp*biplexDecoded o q w inputBp outputBp z-
        z*biplexQuantNum inputBp outputBp) ∧
    2*(biplexQuantDen inputBp outputBp*biplexDecoded o q w inputBp outputBp z-
      z*biplexQuantNum inputBp outputBp)≤biplexQuantDen inputBp outputBp := by
  rw [biplexDecoded_noOverflow_error o q w inputBp outputBp z hw hr]
  exact biplexRequant_nearest_error q hq z inputBp outputBp

/-- Rational error in output integer units. Keeping binary-point numerator and
denominator explicit permits negative BPs and direct composition with decoding. -/
def biplexRationalError (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) : ℚ :=
  (biplexDecoded o q w inputBp outputBp z : ℚ)-
    (z:ℚ)*biplexQuantNum inputBp outputBp/biplexQuantDen inputBp outputBp

theorem biplexRationalError_truncate (o : Ovf) (w : ℕ) (inputBp outputBp z : ℤ)
    (hw : 0<w) (hr : BiplexSignedRange w (requant .truncate z inputBp outputBp)) :
    -1<biplexRationalError o .truncate w inputBp outputBp z ∧
      biplexRationalError o .truncate w inputBp outputBp z≤0 := by
  obtain ⟨hlo,hhi⟩ := biplexDecoded_truncate_error o w inputBp outputBp z hw hr
  have hpZ : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
  have hp : (0:ℚ)<biplexQuantDen inputBp outputBp := by exact_mod_cast hpZ
  have hl : -(biplexQuantDen inputBp outputBp:ℚ)<
      (biplexQuantDen inputBp outputBp:ℚ)*biplexDecoded o .truncate w inputBp outputBp z-
        (z:ℚ)*biplexQuantNum inputBp outputBp := by exact_mod_cast hlo
  have hh : (biplexQuantDen inputBp outputBp:ℚ)*biplexDecoded o .truncate w inputBp outputBp z-
        (z:ℚ)*biplexQuantNum inputBp outputBp≤0 := by exact_mod_cast hhi
  unfold biplexRationalError
  constructor
  · apply (mul_lt_mul_iff_left₀ hp).mp
    field_simp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith

end Casper.FFT
