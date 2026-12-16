/- Explicit finite-width stage-two datapath values, retaining every source register. -/
import CasperLean.Blocks.TwiddleStageTwoPhase
import CasperLean.Blocks.TwiddleStageTwoDataInputs
import CasperLean.Blocks.BusNegateBroadcastRunProofs
import CasperLean.Blocks.FFTPlumbingRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- One bit extracted by the source's MSB counter slice. -/
def twiddleStageTwoSelect (p : TwiddleP) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  twiddleStageTwoRunPhase p rst en t / 2^(p.FFTSize-2) % 2

/-- Registered real output: choose the real or imaginary BRAM-delayed half. -/
def twiddleStageTwoReal (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool) : ℕ → ℕ :=
  delayed (twiddleStageTwoMca p) 0 (fun s =>
    if twiddleStageTwoSelect p rst en s = 0 then
      delayed p.bramLatency 0 (fun u => complexConjHalf p.nInputs p.inputBitWidth (x u) 0) s
    else delayed p.bramLatency 0 (fun u => complexConjHalf p.nInputs p.inputBitWidth (x u) 1) s)

/-- Actual per-lane signed saturating negation, with its original 1+conversion latency. -/
def twiddleStageTwoNegValue (p : TwiddleP) (x : ℕ → ℕ) (t : ℕ) : TV :=
  busNegateOutput (List.replicate p.nInputs ⟨p.inputBitWidth,p.binPtIn,.saturate⟩)
    (1+p.convLatency) (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) 0) t

@[simp] theorem twiddleStageTwoNegValue_ty (p : TwiddleP) (x : ℕ → ℕ) (t : ℕ) :
    (twiddleStageTwoNegValue p x t).ty = {w:=p.nInputs*p.inputBitWidth} := by
  change ({w:=(twiddleStageTwoNegValue p x t).ty.w} : Ty) = _
  rw [show (twiddleStageTwoNegValue p x t).ty.w = p.nInputs*p.inputBitWidth from by
    simpa [twiddleStageTwoNegValue,busNegateWidths] using
      busNegateOutput_width (List.replicate p.nInputs ⟨p.inputBitWidth,p.binPtIn,.saturate⟩)
        (1+p.convLatency) (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) 0) t]

/-- Registered imaginary output, including the selector and negative-path alignment delays. -/
def twiddleStageTwoImag (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool) : ℕ → ℕ :=
  delayed 1 0 (fun s =>
    if delayed (twiddleStageTwoMca p-1) 0 (twiddleStageTwoSelect p rst en) s = 0 then
      delayed (twiddleStageTwoMca p-1) 0
        (delayed p.bramLatency 0 (fun u => complexConjHalf p.nInputs p.inputBitWidth (x u) 1)) s
    else delayed (p.bramLatency+p.multLatency+p.addLatency-2) 0
      (fun u => (twiddleStageTwoNegValue p x u).bits) s)

/-- Repack and restore the original lane interleaving after the two actual mux paths. -/
def twiddleStageTwoData (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  mungeOutput (List.replicate (2*p.nInputs) p.inputBitWidth) (complexConjOutputOrder p.nInputs)
    .unsigned 0 (twiddleStageTwoReal p x rst en t * 2^(p.nInputs*p.inputBitWidth) +
      twiddleStageTwoImag p x rst en t)

/-- Typed two-way primitive mux, preserving its actual registered current-input gate. -/
theorem twiddleStageTwoRunMux_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (ss a b : Array (Option TV)) (sel x y : ℕ → ℕ) (ty : Ty)
    (hs : ∀ s≤T, ss[s]?.getD none = some ⟨{w:=1},sel s⟩)
    (hx : ∀ s≤T, a[s]?.getD none = some ⟨ty,x s⟩)
    (hy : ∀ s≤T, b[s]?.getD none = some ⟨ty,y s⟩)
    (hsel : ∀ s≤T, sel s<2) (t : ℕ) (ht : t≤T) :
    ((runBlockStreams ins T (.mux 2 L) [ss,a,b])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 (fun s => if sel s=0 then x s else y s) t⟩ := by
  apply run_comb_delayed ins T (.mux 2 L) [ss,a,b] rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=1},sel s⟩,⟨ty,x s⟩,⟨ty,y s⟩]) ty
    (fun s => if sel s=0 then x s else y s) _ _ t ht
  · intro s hst
    simp [hs s hst,hx s hst,hy s hst]
  · intro s hst
    have hh := hsel s hst
    interval_cases he : sel s <;> simp [Prim.evalComb]

end Casper.Blocks
