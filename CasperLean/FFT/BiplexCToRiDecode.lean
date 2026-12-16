/- Optional downstream c_to_ri runner projection, separate from the FFT wrapper. -/
import CasperLean.FFT.FftBiplexOutputDecode
import CasperLean.Blocks.BusRunProofs

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual c_to_ri runner at the current sample, with its signed output
metadata. This theorem attaches no c_to_ri node to any existing source graph. -/
theorem biplexCToRi_run_value (w bp T t q word : ℕ) (ins : Array FbrStream)
    (ht : t≤T) (hq : q<2)
    (hx : (ins[0]?.bind (·[t]?)).getD none=some ⟨{w:=2*w},word⟩) :
    (((cToRi w bp).run ins T)[q]?.bind (·[t]?)).getD none=
      some ⟨{w:=w,arith:=.signed,bp:=bp},field [w,w] word q⟩ := by
  interval_cases q
  · rw [cToRi_run_eq_eval_re w bp T t 0 ins ht]
    simpa [field] using cToRi_eval_re w bp _ word t 4 hx (by omega)
  · rw [cToRi_run_eq_eval_im w bp T t 0 ins ht]
    simpa [field] using cToRi_eval_im w bp _ word t 4 hx (by omega)

/-- Physical signed component values decode to the corresponding real and
imaginary components of the original packed word. No input fit premise. -/
theorem biplexCToRi_run_decoded (w bp T t q word : ℕ) (ins : Array FbrStream)
    (ht : t≤T) (hq : q<2)
    (hx : (ins[0]?.bind (·[t]?)).getD none=some ⟨{w:=2*w},word⟩) :
    ∃ output : TV,
      (((cToRi w bp).run ins T)[q]?.bind (·[t]?)).getD none=some output ∧
      output.ty={w:=w,arith:=.signed,bp:=bp} ∧
      (biplexDyadic output.ty.bp output.val:ℝ)=
        if q=0 then (biplexPackedComplex 1 w bp word 0).re
        else (biplexPackedComplex 1 w bp word 0).im := by
  refine ⟨⟨{w:=w,arith:=.signed,bp:=bp},field [w,w] word q⟩,
    biplexCToRi_run_value w bp T t q word ins ht hq hx,rfl,?_⟩
  interval_cases q <;> simp [biplexPackedComplex,biplexComponent,biplexRatComplex,TV.val]

end Casper.FFT
