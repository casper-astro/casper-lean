import CasperLean.Candidates

namespace Casper.Blocks.PowerFamily.Client
open Casper.HW

example (p : PowerP) (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      optionalSpec p (inputAt ins) t :=
  run_optional_contract p ins T t ht

example (p : PowerP) (s : ℕ) :
    eventOrigin p (deliveryClock p s) = some s := event_no_loss p s

example : latency {} = 5 := documented_defaults.2.2.2.2.2.2

example (B A M s t : ℕ) (hB : 0 < B) :
    eventOrigin ⟨B,A,M⟩ t = some s ↔ t = s + (M + A) :=
  (documented_pipeline B A M s t hB).2.2.2.2.2

example (p : PowerP) (x : ℕ → ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ t, ∃ v : TV, inputAt ins s = some v ∧
      v.ty.w = 2*p.bitWidth ∧ v.bits = x s) :
    let L := p.multLatency + p.addLatency
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 2*p.bitWidth+1, bp := 2*(p.bitWidth : ℤ), arith := .unsigned},
        if L ≤ t then (modularPower p.bitWidth (x (t-L))).toNat else 0⟩ :=
  (canonical_metadata p x ins T t ht hx).2.2

example : modularPower 2 13 = 8 := signed_distinguishing_witness.2.2

example : modularPower 1 3 = 0 := wrap_counterexample.2.2.1

/-- Width zero is rejected: upstream sets the child's `bin_pt` to `BitWidth-1 = -1`. -/
example : checked ⟨0, 2, 3⟩ = .error .zeroWidth := zero_width_rejected_witness.2.1

example (p : ResolvedConfig) (q : PowerP) (h : resolve p = .ok q) :
    ((q.bitWidth - 1 : ℕ) : ℤ) = (q.bitWidth : ℤ) - 1 :=
  (resolve_positive_width p q h).2

example (p : PowerP) (hw : 0 < p.bitWidth) :
    resolve ⟨p.bitWidth, p.addLatency, p.multLatency⟩ = .ok p := resolve_natural p hw

end Casper.Blocks.PowerFamily.Client
