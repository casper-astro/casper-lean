/- Compose stateful library prefix contracts with actual generated graph inputs. -/
import CasperLean.Core.LibraryLemmas

namespace Casper.HW.Netlist

variable {ι : Type} [DecidableEq ι] (nl : Netlist ι) (inp : ℕ → ℕ → Option TV)

/-- A stateful library may depend on every earlier sample. The hypothesis covers
exactly the finite input prefix passed to its actual semantics by `eval`. -/
theorem eval_lib_prefix_values {b : ι} {ref : String} {ps : List (String × String)}
    {nin nout : ℕ} {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps nin nout sem))
    (f t sp : ℕ) (xs : ℕ → ℕ → TV) (z : Option TV)
    (hx : ∀ j < nin, ∀ s ≤ t, (do
      let (v,q) ← nl.driver b (j+1)
      nl.eval inp f s v q) = some (xs j s))
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ j < nin, ∀ s ≤ t, (ins[j]?.bind (·[s]?)).getD none = some (xs j s)) →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = z) :
    nl.eval inp (f+1) t b sp = z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  intro j hj s hs
  simpa [hj,show s < t+1 by omega] using hx j hj s hs

/-- Two actual drivers supply a proved prefix contract, such as an enabled
register's data and enable streams. -/
theorem eval_lib_binary_prefix {b a c : ι} {qa qc : ℕ} {ref : String}
    {ps : List (String × String)} {nout : ℕ}
    {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps 2 nout sem))
    (hda : nl.driver b 1 = some (a,qa)) (hdc : nl.driver b 2 = some (c,qc))
    (f t sp : ℕ) (x y : ℕ → TV) (z : Option TV)
    (hx : ∀ s ≤ t, nl.eval inp f s a qa = some (x s))
    (hy : ∀ s ≤ t, nl.eval inp f s c qc = some (y s))
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ s ≤ t, (ins[0]?.bind (·[s]?)).getD none = some (x s)) →
      (∀ s ≤ t, (ins[1]?.bind (·[s]?)).getD none = some (y s)) →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = z) :
    nl.eval inp (f+1) t b sp = z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  · intro s hs
    simp [hda,hx s hs,show s < t+1 by omega]
  · intro s hs
    simp [hdc,hy s hs,show s < t+1 by omega]

end Casper.HW.Netlist
