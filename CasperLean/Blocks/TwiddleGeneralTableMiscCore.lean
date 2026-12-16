/- The source coeff_gen side channel: enable concatenation and actual trailing-bit slice. -/
import CasperLean.Blocks.CoeffGenStageSharedInputs
import CasperLean.Blocks.CosinRunSharedMisc
import CasperLean.Blocks.CosinRunPackedHalfMisc
import CasperLean.Blocks.CosinRunQuarterSharedMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

@[simp] theorem tgt_cgtInput_sample (ins : Array CGTableStream) (T k t : ℕ) (ht : t≤T) :
    (cgtInput ins T k)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [cgtInput,show t<T+1 by omega]

/-- The source prepends its Boolean enable before passing misc to the cosin. -/
theorem tgt_cgtConcat_value (c : CGTableContext) (ins : Array CGTableStream) (T t w : ℕ)
    (e x : ℕ) (ht : t≤T)
    (he : (ins[1]?.bind (·[t]?)).getD none=some ⟨{w:=1},e⟩)
    (hx : (ins[2]?.bind (·[t]?)).getD none=some ⟨{w:=w},x⟩) :
    ((cgtConcat c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1+w},e*2^w+x⟩ := by
  simp [cgtConcat,runBlockStreams,show t<T+1 by omega,tgt_cgtInput_sample _ _ _ _ ht,
    he,hx,Prim.stateful,Prim.latency,Prim.evalComb,Prim.concatOk,Nat.add_comm]

/-- The original two-location slice removes exactly the enable MSB. -/
theorem tgt_slice_misc_comb (w y : ℕ) (hw : 0<w) :
    Prim.evalComb (.sliceT (-1) 0) [⟨{w:=1+w},y⟩]=some ⟨{w:=w},y%2^w⟩ := by
  simp [Prim.evalComb,Prim.sliceTy,Nat.ne_of_gt hw]


/-- Read the actual source's misc port after its enable-bit removal.  The premise
is a local child sample and will be discharged using the parsed cosin runner. -/
theorem tgt_cgtMisc_of_cosin (c : CGTableContext) (ins : Array CGTableStream)
    (T t w L : ℕ) (hw : 0<w) (ht : t≤T) (x e : ℕ → ℕ)
    (hx : ∀ s≤T, x s<2^w)
    (hc : ((cgtCosin c ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=if c.p.async then 1+w else w},
        delayed L 0 (fun s => if c.p.async then e s*2^w+x s else x s) t⟩) :
    (cgtMisc c ins T)[t]?.getD none=some ⟨{w:=w},delayed L 0 x t⟩ := by
  cases ha : c.p.async
  · simpa [cgtMisc,cgtAt,cgtNone,ha,run_sample_default] using hc
  · have hc' : (cgtAt (cgtCosin c ins T) T 2)[t]?.getD none=
        some ⟨{w:=1+w},delayed L 0 (fun s => e s*2^w+x s) t⟩ := by
      simpa [cgtAt,cgtNone,run_sample_default,ha] using hc
    have hm : delayed L 0 (fun s => e s*2^w+x s) t % 2^w=delayed L 0 x t := by
      by_cases hl : L≤t
      · simp [delayed,hl,Nat.add_mod,Nat.mod_eq_of_lt (hx (t-L) (by omega))]
      · simp [delayed,hl]
    simp only [cgtMisc,ha,↓reduceIte,cgtAt,cgtNone,run_sample_default,cgtSlice2]
    have hc'' := hc'
    simp only [cgtAt,cgtNone] at hc''
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,hc'',tgt_slice_misc_comb w _ hw,hm]

end Casper.Blocks
