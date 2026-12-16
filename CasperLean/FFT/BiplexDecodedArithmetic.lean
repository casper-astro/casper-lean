/- Decoding the actual source add/sub concatenation and uniform converters. -/
import CasperLean.FFT.BiplexDecodedFields

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Integer sum/difference before the source output conversion. -/
def biplexArithmeticInteger (p : ButterflyP) (a b port i : ℕ) : ℤ :=
  let x := ofBits true p.inputBitWidth
    (field (List.replicate (2*p.nInputs) p.inputBitWidth) a i)
  let y := ofBits true (butterflyArithmeticBWidth p)
    (field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p)) b i)
  if port=0 then x+y else x-y

private theorem addOutput_fit (lanes : List BusAddsubLane) (x y : ℕ) :
    (biplexAddNow lanes x y).bits < 2^(biplexAddNow lanes x y).ty.w := by
  let vs := (List.range lanes.length).map fun i => busAddsubLaneValue lanes 0 (fun _=>x) (fun _=>y) 0 i
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro pair hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact busAddsubLaneValue_fitted lanes 0 (fun _=>x) (fun _=>y) 0 i
  simpa [biplexAddNow,busAddsubOutput,vs,List.map_map,Function.comp_def] using Casper.concat_lt _ hf

/-- Both packed halves are the exact source sum/difference, with no overflow
assumption: the source's wider-B-plus-one format already proves that bound. -/
theorem biplexConcatNow_decoded (p : ButterflyP) (a b port i : ℕ)
    (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true (butterflyArithmeticBWidth p+1)
      (field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+1))
        (biplexConcatNow p a b) (port*(2*p.nInputs)+i))=
      biplexArithmeticInteger p a b port i := by
  have hb := addOutput_fit (butterflyArithmeticLanes p true) a b
  have hwidth : (biplexAddNow (butterflyArithmeticLanes p true) a b).ty.w =
      2*p.nInputs*(butterflyArithmeticBWidth p+1) := by
    rw [biplexArithmetic_lanes]
    simp [biplexAddNow,busAddsubOutput_width,busAddsubOutputWidths,busAddsubButterflyLane]
  rw [hwidth] at hb
  have hn : 4*p.nInputs=2*(2*p.nInputs) := by omega
  rw [hn,biplexConcatNow,biplexField_join _ _ _ _ _ _ hp hi hb]
  interval_cases port
  · simpa [biplexArithmeticInteger] using biplexArithmetic_decoded p false a b i hw hi
  · simpa [biplexArithmeticInteger] using biplexArithmetic_decoded p true a b i hw hi

/-- Uniform signed conversion retains its actual overflow and quantizer. -/
theorem biplexUniform_decoded (n wi wo : ℕ) (bi bo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (x i : ℕ) (hi : i<n) :
    ofBits true wo (field (List.replicate n wo)
      (biplexConvertNow (List.replicate n (busConvertUniformLane wi wo bi bo true true q o)) x).bits i)=
      biplexDecoded o q.mode wo bi bo
        (ofBits true wi (field (List.replicate n wi) x i)) := by
  have hil : i<(List.replicate n (busConvertUniformLane wi wo bi bo true true q o)).length := by simpa using hi
  have h := biplexConvertNow_decoded _ x i hil
  rw [List.getD_eq_getElem _ _ hil] at h
  simpa [busConvertOutputWidths,busConvertInputWidths,busConvertInputs,busExpandWidths,busConvertUniformLane] using h

/-- A uniform converter's physical residual includes overflow and rounding;
no representability premise is silently imposed here. -/
theorem biplexUniform_dyadic (n wi wo : ℕ) (bi bo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (x i : ℕ) (hi : i<n) :
    let z := ofBits true wi (field (List.replicate n wi) x i)
    biplexDyadic bo (ofBits true wo (field (List.replicate n wo)
      (biplexConvertNow (List.replicate n (busConvertUniformLane wi wo bi bo true true q o)) x).bits i))=
      biplexDyadic bi z+biplexRationalError o q.mode wo bi bo z*(2:ℚ)^(-bo) := by
  dsimp only
  rw [biplexUniform_decoded _ _ _ _ _ _ _ _ _ hi]
  have h := biplexDyadic_error o q.mode wo bi bo (ofBits true wi (field (List.replicate n wi) x i))
  linarith

end Casper.FFT
