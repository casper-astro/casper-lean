/- Finite-prefix arithmetic for the actual adder_tree runner primitives. -/
import CasperLean.Blocks.AdderTreeValueLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- An actual delay on any fixed-type present prefix. This also applies to
the source sync path and does not require a data-bit fit assumption. -/
theorem adderTreeRun_delay_raw_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (reg : Bool) (a : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (ha : ∀ s ≤ T, a[s]?.getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.delay L reg) [a])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  by_cases hl : L ≤ t
  · simp [runBlockStreams,show t<T+1 by omega,ha t ht,ha (t-L) (by omega),delayed,hl]
  · simp [runBlockStreams,show t<T+1 by omega,ha t ht,delayed,hl]

/-- The real stage adder consumes its current inputs even during startup.  On
a present, fixed-format prefix it produces the exact registered stage signal. -/
theorem adderTreeRun_add_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (beh : Bool) (hw : String) (a b : Array (Option TV)) {bp : ℤ}
    (x y : AdderTreeSignal bp)
    (ha : ∀ s ≤ T, a[s]?.getD none = some (x.value s))
    (hb : ∀ s ≤ T, b[s]?.getD none = some (y.value s))
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.addTree L beh hw) [a,b])[0]?.bind (·[t]?)).getD none =
      some ((x.add L y).value t) := by
  have h := run_binary_delayed ins T (.addTree L beh hw) a b rfl rfl
    (by intro n hn; cases hn) (fun s => x.value s) (fun s => y.value s)
    {w := max x.width y.width+1, arith := .signed, bp := bp}
    (fun s => toBits (max x.width y.width+1) ((x.value s).val+(y.value s).val))
    ha hb (fun s _ => AdderTreeSignal.evalComb_add L beh hw x y s) t ht
  simpa [Prim.latency,AdderTreeSignal.add,AdderTreeSignal.value] using h

/-- The actual delay used for an unpaired odd operand preserves the same
finite-prefix signal and latency, including the current-input presence gate. -/
theorem adderTreeRun_delay_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (reg : Bool) (a : Array (Option TV)) {bp : ℤ} (x : AdderTreeSignal bp)
    (ha : ∀ s ≤ T, a[s]?.getD none = some (x.value s))
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.delay L reg) [a])[0]?.bind (·[t]?)).getD none =
      some ((x.delay L).value t) := by
  by_cases hl : L ≤ t
  · simp [runBlockStreams,show t<T+1 by omega,ha t ht,ha (t-L) (by omega),
      AdderTreeSignal.delay,AdderTreeSignal.value,delayed,hl]
  · simp [runBlockStreams,show t<T+1 by omega,ha t ht,
      AdderTreeSignal.delay,AdderTreeSignal.value,delayed,hl]

end Casper.Blocks
