/- Actual local packed lanes decoded at the numerical refinement boundary. -/
import CasperLean.FFT.BiplexNumericalQuantize

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Conversion's decoded result is the actual quantizer followed by overflow. -/
theorem biplexConvertNow_decoded (ls : List BusConvertLane) (x i : ℕ) (hi : i<ls.length) :
    let l := ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
    ofBits true l.outputWidth (Casper.field (busConvertOutputWidths ls) (biplexConvertNow ls x).bits i)=
      biplexDecoded l.overflow l.quant.mode l.outputWidth l.input.bp l.outputBp
        (ofBits l.input.signed l.input.width (Casper.field (busConvertInputWidths ls) x i)) := by
  rw [biplexConvertNow_field ls x i hi]
  rfl

/-- Signed add/sub lanes decode to the exact aligned integer followed by the
real quantizer and overflow. Input widths/BPs remain those of the source fields. -/
theorem biplexAddNow_decoded (ls : List BusAddsubLane) (x y i : ℕ) (hi : i<ls.length)
    (hs : (busAddsubAt ls i).arith=.signed) :
    let l := busAddsubAt ls i
    let a := busAddsubFieldA ls x i
    let b := busAddsubFieldB ls y i
    ofBits true l.outputWidth (Casper.field (busAddsubOutputWidths ls) (biplexAddNow ls x y).bits i)=
      biplexDecoded l.overflow l.quant.mode l.outputWidth (max a.ty.bp b.ty.bp) l.outputBp
        (addSubExact l.subtract a b) := by
  rw [biplexAddNow_field ls x y i hi]
  simp only [hs,decide_true]
  rfl

/-- Each actual complex product's encoded real/imag fields decode independently.
The real ROM coefficient's decoded components are inputs, never ideal roots. -/
theorem biplexMultNow_decoded (ls : List BusMultComplexLane) (x y i : ℕ) (hi : i<ls.length)
    (hw : 0<(busMultComplexAt ls i).cmultCfg.wo) :
    let c := (busMultComplexAt ls i).cmultCfg
    let ar := busMultComplexAR ls x i
    let ai := busMultComplexAI ls x i
    let br := busMultComplexBR ls y i
    let bi := busMultComplexBI ls y i
    let v := Casper.field (busMultComplexOutputWidths ls) (biplexMultNow ls x y).bits i
    ofBits true c.wo (v/2^c.wo%2^c.wo)=fit c.o true c.wo
      (requant c.q (cmReal c ar ai br bi) (c.bpa+c.bpb) c.bpo) ∧
    ofBits true c.wo (v%2^c.wo)=fit c.o true c.wo
      (requant c.q (cmImag c ar ai br bi) (c.bpa+c.bpb) c.bpo) := by
  dsimp only
  have h := cmOutput_decoded (busMultComplexAt ls i).cmultCfg hw
    (busMultComplexAR ls x i) (busMultComplexAI ls x i)
    (busMultComplexBR ls y i) (busMultComplexBI ls y i)
  rw [biplexMultNow_field ls x y i hi]
  exact h

/-- Same-BP addition/subtraction has no quantization loss. Given representability,
this is an exact integer addition/subtraction statement for the real packed lane. -/
theorem biplexAddNow_exact (ls : List BusAddsubLane) (x y i : ℕ) (hi : i<ls.length)
    (hs : (busAddsubAt ls i).arith=.signed) (hw : 0<(busAddsubAt ls i).outputWidth)
    (ha : (busAddsubFieldA ls x i).ty.bp=(busAddsubAt ls i).outputBp)
    (hb : (busAddsubFieldB ls y i).ty.bp=(busAddsubAt ls i).outputBp)
    (hr : BiplexSignedRange (busAddsubAt ls i).outputWidth
      (if (busAddsubAt ls i).subtract then (busAddsubFieldA ls x i).val-(busAddsubFieldB ls y i).val
       else (busAddsubFieldA ls x i).val+(busAddsubFieldB ls y i).val)) :
    ofBits true (busAddsubAt ls i).outputWidth
      (Casper.field (busAddsubOutputWidths ls) (biplexAddNow ls x y).bits i)=
      if (busAddsubAt ls i).subtract then (busAddsubFieldA ls x i).val-(busAddsubFieldB ls y i).val
      else (busAddsubFieldA ls x i).val+(busAddsubFieldB ls y i).val := by
  rw [biplexAddNow_decoded ls x y i hi hs]
  rw [biplexDecoded_eq _ _ _ _ _ _ hw]
  simp only [addSubExact,ha,hb,max_self,sub_self,Int.toNat_zero,pow_zero,mul_one,requant_same]
  exact biplexFit_exact _ _ _ hw hr

/-- An arbitrary local converter is exact when its quantized result fits and
all discarded fractional bits are zero. Neither premise is hidden in a decoder. -/
theorem biplexConvertNow_exact (ls : List BusConvertLane) (x i : ℕ) (hi : i<ls.length)
    (hw : 0<(ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩).outputWidth)
    (hr : let l := ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
      BiplexSignedRange l.outputWidth (requant l.quant.mode
        (ofBits l.input.signed l.input.width (Casper.field (busConvertInputWidths ls) x i)) l.input.bp l.outputBp))
    (hd : let l := ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
      biplexQuantDen l.input.bp l.outputBp ∣
        ofBits l.input.signed l.input.width (Casper.field (busConvertInputWidths ls) x i)) :
    let l := ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
    biplexQuantDen l.input.bp l.outputBp*
      ofBits true l.outputWidth (Casper.field (busConvertOutputWidths ls) (biplexConvertNow ls x).bits i)=
      ofBits l.input.signed l.input.width (Casper.field (busConvertInputWidths ls) x i)*
        biplexQuantNum l.input.bp l.outputBp := by
  dsimp only
  rw [biplexConvertNow_decoded ls x i hi]
  exact biplexDecoded_exact _ _ _ _ _ _ hw hr hd

end Casper.FFT
