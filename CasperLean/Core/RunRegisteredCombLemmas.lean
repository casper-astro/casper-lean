/- Finite-prefix registered-combinational contracts for the actual primitive runner. -/
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.EvalLemmas

namespace Casper.HW.Netlist

/-- Normalizing an absent output to a stream of missing samples preserves every sample. -/
theorem run_sample_default (raw : Array (Array (Option TV))) (q T t : ℕ) :
    ((raw[q]?).getD (Array.replicate (T+1) none))[t]?.getD none =
      (raw[q]?.bind (·[t]?)).getD none := by
  cases raw[q]? with
  | none => by_cases ht : t < T+1 <;> simp [ht]
  | some _ => rfl

/-- Sampling a normalized actual library output is sampling that library's actual semantics. -/
theorem run_lib_sample (ins : Array (Array (Option TV))) (T : ℕ)
    (ref : String) (ps : List (String × String)) (nin nout : ℕ)
    (sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (srcs : List (Array (Option TV))) (q t : ℕ) (hq : q < nout) :
    ((runBlockStreams ins T (.lib ref ps nin nout sem) srcs)[q]?.bind (·[t]?)).getD none =
      ((sem srcs.toArray T)[q]?.bind (·[t]?)).getD none := by
  simp [runBlockStreams, hq, run_sample_default]

private theorem runBlockStreams_comb (ins : Array (Array (Option TV))) (T : ℕ)
    (p : Prim) (srcs : List (Array (Option TV)))
    (hsp : p.special = false) (hst : p.stateful = false) (hout : ∀ n, p ≠ .outport n) :
    runBlockStreams ins T p srcs = #[(List.range (T+1)).toArray.map fun t => do
      let now ← p.evalComb (← (srcs.map fun x => x[t]?.getD none).mapM id)
      if p.latency = 0 then pure now
      else if p.latency ≤ t then
        p.evalComb (← (srcs.map fun x => x[t-p.latency]?.getD none).mapM id)
      else pure {now with bits := 0}] := by
  cases p <;> simp [Prim.special] at hsp <;> simp [Prim.stateful] at hst <;>
    first
    | exact absurd rfl (hout _)
    | simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
        Option.pure_def, Option.bind_eq_bind]

/-- A fixed-output-type combinational equation gives the exact actual registered stream.
Both presence and arithmetic hypotheses are required only on the finite supplied prefix. -/
theorem run_comb_delayed (ins : Array (Array (Option TV))) (T : ℕ)
    (p : Prim) (srcs : List (Array (Option TV)))
    (hsp : p.special = false) (hst : p.stateful = false) (hout : ∀ n, p ≠ .outport n)
    (vs : ℕ → List TV) (ty : Ty) (z : ℕ → ℕ)
    (hin : ∀ s ≤ T, (srcs.map fun a => a[s]?.getD none).mapM id = some (vs s))
    (hc : ∀ s ≤ T, p.evalComb (vs s) = some ⟨ty,z s⟩) (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T p srcs)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed p.latency 0 z t⟩ := by
  rw [runBlockStreams_comb ins T p srcs hsp hst hout]
  have hi : ∀ s ≤ T, srcs.mapM (fun a => a[s]?.getD none) = some (vs s) := by
    intro s hs
    simpa using hin s hs
  have hs : t-p.latency ≤ T := by omega
  by_cases hz : p.latency = 0
  · simp [show t < T+1 by omega, hi t ht, hc t ht, hz, delayed]
  · by_cases hl : p.latency ≤ t <;>
      simp [show t < T+1 by omega, hi t ht, hc t ht, hi (t-p.latency) hs,
        hc (t-p.latency) hs, hz, hl, delayed]

/-- Unary primitive specialization, using its supplied actual source stream. -/
theorem run_unary_delayed (ins : Array (Array (Option TV))) (T : ℕ)
    (p : Prim) (src : Array (Option TV))
    (hsp : p.special = false) (hst : p.stateful = false) (hout : ∀ n, p ≠ .outport n)
    (x : ℕ → TV) (ty : Ty) (z : ℕ → ℕ)
    (hx : ∀ s ≤ T, src[s]?.getD none = some (x s))
    (hc : ∀ s ≤ T, p.evalComb [x s] = some ⟨ty,z s⟩) (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T p [src])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed p.latency 0 z t⟩ := by
  apply run_comb_delayed ins T p [src] hsp hst hout (fun s => [x s]) ty z _ hc t ht
  intro s hs
  simp [hx s hs]

/-- Binary primitive specialization with both actual source streams in port order. -/
theorem run_binary_delayed (ins : Array (Array (Option TV))) (T : ℕ)
    (p : Prim) (src₁ src₂ : Array (Option TV))
    (hsp : p.special = false) (hst : p.stateful = false) (hout : ∀ n, p ≠ .outport n)
    (x y : ℕ → TV) (ty : Ty) (z : ℕ → ℕ)
    (hx : ∀ s ≤ T, src₁[s]?.getD none = some (x s))
    (hy : ∀ s ≤ T, src₂[s]?.getD none = some (y s))
    (hc : ∀ s ≤ T, p.evalComb [x s,y s] = some ⟨ty,z s⟩) (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T p [src₁,src₂])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed p.latency 0 z t⟩ := by
  apply run_comb_delayed ins T p [src₁,src₂] hsp hst hout (fun s => [x s,y s]) ty z _ hc t ht
  intro s hs
  simp [hx s hs, hy s hs]

end Casper.HW.Netlist
