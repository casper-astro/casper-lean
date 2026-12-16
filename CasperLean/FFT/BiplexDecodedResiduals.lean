/- Separate actual overflow from quantization in source-local residuals. -/
import CasperLean.FFT.BiplexDecodedTrace

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Rational conversion error splits into the exact overflow displacement and
the true quantizer's scaled integer residual. Both may be nonzero. -/
theorem biplexRationalError_parts (o : Ovf) (q : Quant) (w : ℕ) (bi bo z : ℤ)
    (hw : 0<w) :
    biplexRationalError o q w bi bo z=
      ((fit o true w (requant q z bi bo)-requant q z bi bo : ℤ) : ℚ)+
        (biplexQuantError q z bi bo : ℚ)/(biplexQuantDen bi bo : ℚ) := by
  have hd : (biplexQuantDen bi bo : ℚ)≠0 := by unfold biplexQuantDen; positivity
  unfold biplexRationalError
  rw [biplexDecoded_eq o q w bi bo z hw]
  unfold biplexQuantError
  push_cast
  field_simp
  ring

/-- All three actual final output modes retain separate overflow and rounding
terms, in output physical LSB units. -/
theorem biplexOutputResidual_parts (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ) (z : ℤ) (hw : 0<p.inputBitWidth) :
    biplexOutputResidual p q o shift z=
      let input := biplexOutputInput p shift z
      let bi := biplexOutputInputBp p
      let quantized := requant q.mode input bi p.binPtIn
      (((fit o true (biplexOutputWidth p) quantized-quantized : ℤ) : ℚ)+
        (biplexQuantError q.mode input bi p.binPtIn : ℚ)/(biplexQuantDen bi p.binPtIn : ℚ))*
        (2:ℚ)^(-p.binPtIn) := by
  dsimp only
  rw [biplexOutputResidual_eq,biplexDyadic_error,
    biplexRationalError_parts o q.mode _ _ _ _ (by unfold biplexOutputWidth; omega)]

/-- The table's product is already exact at full width; its only local numerical
residual is this following converter's overflow and quantization. -/
theorem biplexTableResidual_parts (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b i : ℕ) :
    biplexTableResidual p q o coefficient b i=
      let input := biplexTableInteger p coefficient b i
      let bi := p.binPtIn+p.coeffBitWidth-1
      let quantized := requant q.mode input bi p.binPtIn
      (((fit o true (p.inputBitWidth+1) quantized-quantized : ℤ) : ℚ)+
        (biplexQuantError q.mode input bi p.binPtIn : ℚ)/(biplexQuantDen bi p.binPtIn : ℚ))*
        (2:ℚ)^(-p.binPtIn) := by
  dsimp only
  unfold biplexTableResidual
  rw [biplexRationalError_parts o q.mode _ _ _ _ (by omega)]

end Casper.FFT
