/- Fieldwise arithmetic contracts for the actual generated complex conjugator. -/
import CasperLean.Blocks.ComplexConjEvalProofs
import CasperLean.Blocks.ComplexConjOutputLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Each real component is preserved and delayed by exactly the mask latency. -/
theorem complexConj_eval_real_field (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f t q : ℕ) (hf : 7 ≤ f) (hq : q < n)
    (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    (nl.eval inp f t .out 1).map
      (fun v => Casper.field (List.replicate (2*n) w) v.bits (2*q)) =
      some (delayed L 0 (fun s => Casper.field (List.replicate (2*n) w) (x s) (2*q)) t) := by
  rw [complexConj_eval n w hn hw bp hbp L o inp ty x hwidth hx f t hf nl hg]
  simp only [Option.map_some,complexConjOutput_real_field n w bp L o x t q hq]

/-- Each imaginary component is signed-negated with the selected wrap or
saturation rule, then delayed by exactly the same latency as its real partner. -/
theorem complexConj_eval_imag_field (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f t q : ℕ) (hf : 7 ≤ f) (hq : q < n)
    (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    (nl.eval inp f t .out 1).map
      (fun v => Casper.field (List.replicate (2*n) w) v.bits (2*q+1)) =
      some (delayed L 0 (fun s => toBits w (fit o true w
        (-ofBits true w (Casper.field (List.replicate (2*n) w) (x s) (2*q+1))))) t) := by
  rw [complexConj_eval n w hn hw bp hbp L o inp ty x hwidth hx f t hf nl hg]
  simp only [Option.map_some,complexConjOutput_imag_field n w bp L o x t q hq]

/-- Signed decoding after pipeline fill gives exactly the fitted mathematical
negation of the corresponding earlier imaginary component. -/
theorem complexConj_eval_imag_decoded_after (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f t q : ℕ)
    (hf : 7 ≤ f) (hq : q < n) (ht : L ≤ t) (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    (nl.eval inp f t .out 1).map
      (fun v => ofBits true w (Casper.field (List.replicate (2*n) w) v.bits (2*q+1))) =
      some (fit o true w (-ofBits true w
        (Casper.field (List.replicate (2*n) w) (x (t-L)) (2*q+1)))) := by
  rw [complexConj_eval n w hn hw bp hbp L o inp ty x hwidth hx f t hf nl hg]
  simp only [Option.map_some,complexConjOutput_imag_decoded_after n w hw bp L o x t q hq ht]

/-- The actual generated conjugator starts with a zero-filled packed output. -/
theorem complexConj_eval_startup (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f t : ℕ) (hf : 7 ≤ f) (ht : t < L)
    (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    nl.eval inp f t .out 1 = some ⟨{w := 2*n*w},0⟩ := by
  rw [complexConj_eval n w hn hw bp hbp L o inp ty x hwidth hx f t hf nl hg,
    complexConjOutput_startup n w bp L o x t ht]

end Casper.Blocks
