/- Quantization bounds in physical fixed-point units and the local product bridge. -/
import CasperLean.FFT.BiplexNumericalAdd
import Mathlib.Algebra.Order.Field.Power

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The real nontruncating quantizer has at most half an output integer unit
of error when overflow is proved inactive. -/
theorem biplexRationalError_nearest (o : Ovf) (q : Quant) (hq : q≠.truncate) (w : ℕ)
    (inputBp outputBp z : ℤ) (hw : 0<w) (hr : BiplexSignedRange w (requant q z inputBp outputBp)) :
    -(1/2:ℚ)≤biplexRationalError o q w inputBp outputBp z ∧
      biplexRationalError o q w inputBp outputBp z≤(1/2:ℚ) := by
  obtain ⟨hlo,hhi⟩ := biplexDecoded_nearest_error o q hq w inputBp outputBp z hw hr
  have hpZ : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
  have hp : (0:ℚ)<biplexQuantDen inputBp outputBp := by exact_mod_cast hpZ
  have hl : -(biplexQuantDen inputBp outputBp:ℚ)≤
      2*((biplexQuantDen inputBp outputBp:ℚ)*biplexDecoded o q w inputBp outputBp z-
        (z:ℚ)*biplexQuantNum inputBp outputBp) := by exact_mod_cast hlo
  have hh : 2*((biplexQuantDen inputBp outputBp:ℚ)*biplexDecoded o q w inputBp outputBp z-
        (z:ℚ)*biplexQuantNum inputBp outputBp)≤biplexQuantDen inputBp outputBp := by exact_mod_cast hhi
  unfold biplexRationalError
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith

/-- Physical error is output-integer error times the exact output LSB weight.
This identity retains overflow too; only subsequent bounds require its absence. -/
theorem biplexDyadic_error (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ) :
    biplexDyadic outputBp (biplexDecoded o q w inputBp outputBp z)-biplexDyadic inputBp z=
      biplexRationalError o q w inputBp outputBp z*(2:ℚ)^(-outputBp) := by
  have hd : (biplexQuantDen inputBp outputBp:ℚ)≠0 := by unfold biplexQuantDen; positivity
  have hs := biplexQuant_scale inputBp outputBp
  have hz := congrArg (fun v : ℚ => (z:ℚ)*v) hs
  unfold biplexDyadic biplexRationalError
  apply (mul_left_cancel₀ hd)
  field_simp
  nlinarith

/-- Truncation's physical error is strictly greater than minus one output LSB. -/
theorem biplexDyadic_truncate_error (o : Ovf) (w : ℕ) (inputBp outputBp z : ℤ)
    (hw : 0<w) (hr : BiplexSignedRange w (requant .truncate z inputBp outputBp)) :
    -(2:ℚ)^(-outputBp)<
      biplexDyadic outputBp (biplexDecoded o .truncate w inputBp outputBp z)-biplexDyadic inputBp z ∧
    biplexDyadic outputBp (biplexDecoded o .truncate w inputBp outputBp z)-biplexDyadic inputBp z≤0 := by
  rw [biplexDyadic_error]
  have hp : (0:ℚ)<2^(-outputBp) := by positivity
  obtain ⟨hlo,hhi⟩ := biplexRationalError_truncate o w inputBp outputBp z hw hr
  constructor <;> nlinarith

/-- Nearest quantization's physical error is at most half an output LSB. -/
theorem biplexDyadic_nearest_error (o : Ovf) (q : Quant) (hq : q≠.truncate) (w : ℕ)
    (inputBp outputBp z : ℤ) (hw : 0<w) (hr : BiplexSignedRange w (requant q z inputBp outputBp)) :
    -(2:ℚ)^(-outputBp)/2≤
      biplexDyadic outputBp (biplexDecoded o q w inputBp outputBp z)-biplexDyadic inputBp z ∧
    biplexDyadic outputBp (biplexDecoded o q w inputBp outputBp z)-biplexDyadic inputBp z≤
      (2:ℚ)^(-outputBp)/2 := by
  rw [biplexDyadic_error]
  have hp : (0:ℚ)<2^(-outputBp) := by positivity
  obtain ⟨hlo,hhi⟩ := biplexRationalError_nearest o q hq w inputBp outputBp z hw hr
  constructor <;> nlinarith

/-- Conditional rational multiplication applies directly to the actual local
packed complex lane, with its configured raw inputs and exact arithmetic mask. -/
theorem biplexMultNow_dyadic_exact (ls : List BusMultComplexLane) (x y i : ℕ) (hi : i<ls.length)
    (hc : (busMultComplexAt ls i).cmultCfg.conj=false)
    (hw : 0<(busMultComplexAt ls i).cmultCfg.wo)
    (hr : let c := (busMultComplexAt ls i).cmultCfg
      BiplexSignedRange c.wo (requant c.q
        (cmReal c (busMultComplexAR ls x i) (busMultComplexAI ls x i)
          (busMultComplexBR ls y i) (busMultComplexBI ls y i)) (c.bpa+c.bpb) c.bpo))
    (him : let c := (busMultComplexAt ls i).cmultCfg
      BiplexSignedRange c.wo (requant c.q
        (cmImag c (busMultComplexAR ls x i) (busMultComplexAI ls x i)
          (busMultComplexBR ls y i) (busMultComplexBI ls y i)) (c.bpa+c.bpb) c.bpo))
    (hdr : let c := (busMultComplexAt ls i).cmultCfg
      biplexQuantDen (c.bpa+c.bpb) c.bpo ∣
        cmReal c (busMultComplexAR ls x i) (busMultComplexAI ls x i)
          (busMultComplexBR ls y i) (busMultComplexBI ls y i))
    (hdi : let c := (busMultComplexAt ls i).cmultCfg
      biplexQuantDen (c.bpa+c.bpb) c.bpo ∣
        cmImag c (busMultComplexAR ls x i) (busMultComplexAI ls x i)
          (busMultComplexBR ls y i) (busMultComplexBI ls y i)) :
    let c := (busMultComplexAt ls i).cmultCfg
    let ar := biplexDyadic c.bpa (cmVal c.wa (busMultComplexAR ls x i))
    let ai := biplexDyadic c.bpa (cmVal c.wa (busMultComplexAI ls x i))
    let br := biplexDyadic c.bpb (cmVal c.wb (busMultComplexBR ls y i))
    let bi := biplexDyadic c.bpb (cmVal c.wb (busMultComplexBI ls y i))
    biplexComplexDecoded c (Casper.field (busMultComplexOutputWidths ls) (biplexMultNow ls x y).bits i)=
      (ar*br-ai*bi,ai*br+ar*bi) := by
  dsimp only
  rw [biplexMultNow_field ls x y i hi]
  exact biplexComplex_exact _ hc hw _ _ _ _ hr him hdr hdi

end Casper.FFT
