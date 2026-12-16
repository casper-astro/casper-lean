import CasperLean.Core.EvalLemmas

namespace Casper.HW.Netlist

variable {ι : Type} [DecidableEq ι] (nl : Netlist ι) (inp : ℕ → ℕ → Option TV)

/-- Compose an arbitrary-arity library contract with the actual input wiring.
Callers discharge `hsem` using a theorem about the concrete library implementation. -/
theorem eval_lib_values {b : ι} {ref : String} {ps : List (String × String)}
    {nin nout : ℕ}
    {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps nin nout sem))
    (f t sp : ℕ) (xs : ℕ → TV) (z : Option TV)
    (hx : ∀ j < nin, (do
      let (s,q) ← nl.driver b (j+1)
      nl.eval inp f t s q) = some (xs j))
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ j < nin, (ins[j]?.bind (·[t]?)).getD none = some (xs j)) →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = z) :
    nl.eval inp (f+1) t b sp = z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  intro j hj
  simpa [hj] using hx j hj

/-- Compose a proved one-input library contract with its actual driver. The contract
must describe the supplied `sem` function; this lemma does not assume that an arbitrary
library implementation has any particular meaning. -/
theorem eval_lib_unary_value {b s : ι} {q : ℕ} {ref : String}
    {ps : List (String × String)} {nout : ℕ}
    {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps 1 nout sem))
    (hd : nl.driver b 1 = some (s, q))
    (f t sp : ℕ) (x : TV) (z : Option TV)
    (hx : nl.eval inp f t s q = some x)
    (hsem : ∀ ins : Array (Array (Option TV)),
      (ins[0]?.bind (·[t]?)).getD none = some x →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = z) :
    nl.eval inp (f+1) t b sp = z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  simp [hd, hx]

/-- Compose a proved two-input library contract with both actual drivers. -/
theorem eval_lib_binary_value {b s₁ s₂ : ι} {q₁ q₂ : ℕ} {ref : String}
    {ps : List (String × String)} {nout : ℕ}
    {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps 2 nout sem))
    (hd₁ : nl.driver b 1 = some (s₁, q₁))
    (hd₂ : nl.driver b 2 = some (s₂, q₂))
    (f t sp : ℕ) (x y : TV) (z : Option TV)
    (hx : nl.eval inp f t s₁ q₁ = some x)
    (hy : nl.eval inp f t s₂ q₂ = some y)
    (hsem : ∀ ins : Array (Array (Option TV)),
      (ins[0]?.bind (·[t]?)).getD none = some x →
      (ins[1]?.bind (·[t]?)).getD none = some y →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = z) :
    nl.eval inp (f+1) t b sp = z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  · simp [hd₁, hx]
  · simp [hd₂, hy]

end Casper.HW.Netlist
