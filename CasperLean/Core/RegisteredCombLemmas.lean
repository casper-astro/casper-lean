/- Compose exact combinational contracts with the existing evaluator's register latency. -/
import CasperLean.Core.EvalLemmas

namespace Casper.HW.Netlist

variable {ι : Type} [DecidableEq ι] (nl : Netlist ι) (inp : ℕ → ℕ → Option TV)

/-- A total fixed-output-type combinational contract becomes a zero-initialized
delayed stream under the actual reference evaluator. The supplied inputs and
combinational equations must describe the actual drawing and primitive. -/
theorem eval_comb_delayed {vtx : ι} {p : Prim}
    (hp : nl.prim vtx = some p) (hsp : p.special = false) (hst : p.stateful = false)
    (hout : ∀ n, p ≠ .outport n) (f : ℕ) (vs : ℕ → List TV) (ty : Ty) (z : ℕ → ℕ)
    (hin : ∀ t, nl.inputsAll inp f vtx p.arity t = some (vs t))
    (hcomb : ∀ t, p.evalComb (vs t) = some ⟨ty,z t⟩) (t sp : ℕ) :
    nl.eval inp (f+1) t vtx sp = some ⟨ty,delayed p.latency 0 z t⟩ := by
  rw [nl.eval_comb inp hp hsp hst hout, hin, Option.bind_some, hcomb, Option.bind_some]
  by_cases hz : p.latency = 0
  · simp [hz, delayed]
  · by_cases ht : p.latency ≤ t <;> simp [hz, ht, hin, hcomb, delayed]

/-- One actual driver and one actual primitive suffice for the unary registered path. -/
theorem eval_unary_delayed {vtx src : ι} {q : ℕ} {p : Prim}
    (hp : nl.prim vtx = some p) (hd : nl.driver vtx 1 = some (src,q))
    (ha : p.arity = 1) (hsp : p.special = false) (hst : p.stateful = false)
    (hout : ∀ n, p ≠ .outport n) (f : ℕ) (x : ℕ → TV) (ty : Ty) (z : ℕ → ℕ)
    (hx : ∀ t, nl.eval inp f t src q = some (x t))
    (hcomb : ∀ t, p.evalComb [x t] = some ⟨ty,z t⟩) (t sp : ℕ) :
    nl.eval inp (f+1) t vtx sp = some ⟨ty,delayed p.latency 0 z t⟩ := by
  apply nl.eval_comb_delayed inp hp hsp hst hout f (fun t => [x t]) ty z _ hcomb t sp
  intro s
  simp [inputsAll, ha, hd, List.range_succ, hx]

/-- Two actual drivers in port order and one actual primitive give the binary path. -/
theorem eval_binary_delayed {vtx src₁ src₂ : ι} {q₁ q₂ : ℕ} {p : Prim}
    (hp : nl.prim vtx = some p)
    (hd₁ : nl.driver vtx 1 = some (src₁,q₁)) (hd₂ : nl.driver vtx 2 = some (src₂,q₂))
    (ha : p.arity = 2) (hsp : p.special = false) (hst : p.stateful = false)
    (hout : ∀ n, p ≠ .outport n) (f : ℕ) (x y : ℕ → TV) (ty : Ty) (z : ℕ → ℕ)
    (hx : ∀ t, nl.eval inp f t src₁ q₁ = some (x t))
    (hy : ∀ t, nl.eval inp f t src₂ q₂ = some (y t))
    (hcomb : ∀ t, p.evalComb [x t,y t] = some ⟨ty,z t⟩) (t sp : ℕ) :
    nl.eval inp (f+1) t vtx sp = some ⟨ty,delayed p.latency 0 z t⟩ := by
  apply nl.eval_comb_delayed inp hp hsp hst hout f (fun t => [x t,y t]) ty z _ hcomb t sp
  intro s
  simp [inputsAll, ha, hd₁, hd₂, List.range_succ, hx, hy]

end Casper.HW.Netlist
