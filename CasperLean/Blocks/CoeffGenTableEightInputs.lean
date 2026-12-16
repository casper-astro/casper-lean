/- Exact table address prefix and actual cosin-child inputs for eight coefficients. -/
import CasperLean.Blocks.CoeffGenTableEight
import CasperLean.Blocks.Twiddle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Counter reset and, when drawn, enable controls on the finite observed prefix. -/
structure CoeffGenEightControls (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ) where
  rst : ℕ → Bool
  en : ℕ → Bool
  reset_input : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s))
  enable_input : p.async=true → ∀ s≤T,
    (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))

def coeffGenEightTheta (p : CoeffGenP) (rst en : ℕ → Bool) : ℕ → ℕ :=
  cgtAddressIndex (cgEightContext p) rst en

/-- Actual unsigned address entering cosin, with reset priority and enable stalls retained. -/
theorem coeffGenEight_address_value (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (h : CoeffGenEightControls p ins T) (t : ℕ) (ht : t≤T) :
    (cgtAddress (cgEightContext p) ins T)[t]?.getD none =
      some ⟨{w:=3},coeffGenEightTheta p h.rst h.en t⟩ := by
  apply cgtAddress_value (cgEightContext p) ins T t ht (by simp [cgEightContext,cgEightPlan]) h.rst h.en
  · intro s hs
    exact h.reset_input s (by omega)
  · intro ha s hs
    apply h.enable_input
    · simpa [cgEightContext,cgEightParams] using ha
    · omega

/-- Every address supplied to the actual ROM child is a fitted three-bit word. -/
theorem coeffGenEight_theta_fits (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ) :
    coeffGenEightTheta p rst en t < 8 := by
  simpa [coeffGenEightTheta,cgEightContext,cgEightPlan] using
    cgtAddressIndex_lt (cgEightContext p) rst en t

def coeffGenEightCosinSources (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ) : List CGTableStream :=
  [cgtAddress (cgEightContext p) ins T] ++
    if p.async ∧ p.misc then [cgtAt (cgtConcat (cgEightContext p) ins T) T 0]
    else if p.async ∨ p.misc then [cgtInput ins T 1] else []

/-- Physical cosin input zero is the proved address stream, regardless of control layout. -/
theorem coeffGenEight_cosinsource_address (p : CoeffGenP) (ins : Array CGTableStream) (T t : ℕ) :
    (((coeffGenEightCosinSources p ins T).toArray)[0]?.bind (·[t]?)).getD none =
      (cgtAddress (cgEightContext p) ins T)[t]?.getD none := by
  cases ha : p.async <;> cases hm : p.misc <;> simp [coeffGenEightCosinSources,ha,hm]

/-- The lookup node invokes `Netlist.sem` on the parsed original cosin drawing. -/
theorem coeffGenEight_lookup_sample (p : CoeffGenP) (ins : Array CGTableStream) (T t q : ℕ) (hq : q<2) :
    ((cgtCosin (cgEightContext p) ins T)[q]?.bind (·[t]?)).getD none =
      ((Netlist.sem 64 (cosin (cgEightCosinP p))
        (coeffGenEightCosinSources p ins T).toArray T)[q]?.bind (·[t]?)).getD none := by
  unfold cgtCosin coeffGenTableLookup
  have hn : q < (if (cgEightContext p).p.misc ∨ (cgEightContext p).p.async then 3 else 2) := by
    cases ha : p.async <;> cases hm : p.misc <;> simp [cgEightContext,cgEightParams,ha,hm] <;> omega
  rw [run_lib_sample _ _ _ _ _ _ _ _ q t hn]
  simp only [cgEightContext,cgEightParams,coeffGenEightCosinSources,coeffGenEight_cosin_sem]
  rfl

/-- Actual generated `subSem` for use by an enclosing twiddle. -/
theorem coeffGenEight_subSem (p : CoeffGenP) :
    subSem (coeffGen (cgEightParams p) none) =
      .ok (fun ins T => coeffGenTableRunStreams (cgEightContext p) ins T) := by
  rw [coeffGenEight_generate p none]
  change Except.ok (fun ins T => (cgEightContext p).graph.run ins T) = _
  congr 1
  funext ins T
  exact coeffGenTableDrawing_run (cgEightContext p) ins T

end Casper.Blocks
