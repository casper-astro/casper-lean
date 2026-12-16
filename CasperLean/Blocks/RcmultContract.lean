/- End-to-end numerical corollaries of the actual public runner. -/
import CasperLean.Blocks.RcmultHistory

namespace Casper.Rcmult
open Casper.HW Casper.Fixed

/-- Independently stated decoded integer result for a resolved child. -/
def integerSpec (c : ChildConfig) (d coefficient : TV) : ℤ :=
  match c.precision with
  | .full => d.val * coefficient.val
  | .user a q o => fit o (a = .signed) 8
      (requant q (d.val * coefficient.val) (d.ty.bp + coefficient.ty.bp) 2)

theorem product_integerSpec (c : ChildConfig) (d coefficient : TV)
    (hd : Canonical d) (hc : Canonical coefficient) :
    (product c d coefficient).val = integerSpec c d coefficient := by
  cases h : c.precision with
  | full => simpa [integerSpec,h] using product_full_val c h d coefficient hd hc
  | user a q o => simpa [integerSpec,h] using product_user_val c a q o h d coefficient

/-- Both actual outputs satisfy their decoded numerical contracts, including
mixed Full/User precision and all signedness/rounding/overflow combinations.
All service assumptions concern input samples, never desired output behavior. -/
theorem machine_numerical_delivery (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hT : n+L ≤ T)
    (d sine cosine nowD nowSine nowCosine : TV)
    (hdf : Canonical d) (hsf : Canonical sine) (hcf : Canonical cosine)
    (hd : sample ins 0 n = some d)
    (hs : sample ins 1 n = some sine) (hc : sample ins 2 n = some cosine)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hns : sample ins 1 (n+L) = some nowSine)
    (hnc : sample ins 2 (n+L) = some nowCosine) :
    (sample ((machine L rc ic).run ins T) 0 (n+L)).map TV.val =
      some (integerSpec rc d cosine) ∧
    (sample ((machine L rc ic).run ins T) 1 (n+L)).map TV.val =
      some (integerSpec ic d sine) := by
  obtain ⟨hr,hi⟩ := machine_delivery L hL rc ic ins T n hT
    d sine cosine nowD nowSine nowCosine hd hs hc hnd hns hnc
  rw [hr,hi]
  simp [product_integerSpec rc d cosine hdf hcf,
    product_integerSpec ic d sine hdf hsf]

/-- The full-precision actual complex output equals real scaling of the two
input coefficient lanes, using rational values and arbitrary binary points. -/
theorem machine_full_decode (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (hrc : rc.precision = .full) (hic : ic.precision = .full)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hT : n+L ≤ T)
    (d sine cosine nowD nowSine nowCosine : TV)
    (hdf : Canonical d) (hsf : Canonical sine) (hcf : Canonical cosine)
    (hd : sample ins 0 n = some d)
    (hs : sample ins 1 n = some sine) (hc : sample ins 2 n = some cosine)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hns : sample ins 1 (n+L) = some nowSine)
    (hnc : sample ins 2 (n+L) = some nowCosine) :
    (sample ((machine L rc ic).run ins T) 0 (n+L)).map decode =
      some (decode d * decode cosine) ∧
    (sample ((machine L rc ic).run ins T) 1 (n+L)).map decode =
      some (decode d * decode sine) := by
  obtain ⟨hr,hi⟩ := machine_delivery L hL rc ic ins T n hT
    d sine cosine nowD nowSine nowCosine hd hs hc hnd hns hnc
  rw [hr,hi]
  simp [product_full_decode rc hrc d cosine hdf hcf,
    product_full_decode ic hic d sine hdf hsf]

/-- Reduced-precision output readout has the exact fit/requant formula even for
noncanonical inputs. No Canonical premise is imposed on this numerical mode. -/
theorem lane_user_numerical (L : ℕ) (c : ChildConfig)
    (a : Arith) (q : Quant) (o : Ovf) (hmode : c.precision = .user a q o)
    (ins : Array (Array (Option TV))) (j n : ℕ)
    (d coefficient nowD nowCoefficient : TV)
    (hd : sample ins 0 n = some d) (hc : sample ins j n = some coefficient)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hnc : sample ins j (n+L) = some nowCoefficient) :
    (laneSpec L c ins j (n+L)).map TV.val =
      some (fit o (a = .signed) 8
        (requant q (d.val * coefficient.val) (d.ty.bp + coefficient.ty.bp) 2)) := by
  rw [lane_delivery L c ins j n d coefficient nowD nowCoefficient hd hc hnd hnc]
  simp [product_user_val c a q o hmode d coefficient]


/-- Adapter input is an evaluated, integral, real scalar in the domain
preserved by double(mult_latency). Nonintegral and nonfinite values remain
outside the resolved model. -/
def integral : Value → Option ℤ
  | .array _ [1,1] [(.finite q,.finite im)] =>
    if im = 0 ∧ q.den = 1 then some q.num else none
  | _ => none

def compileCallback (t m : String) (a : Values) (rc ic : ChildConfig) :
    Except String (Netlist Node) := do
  let z ← resolveLatency (integral (latencyArg a))
  checked ⟨z,mixerOwned t m,rc,ic⟩

theorem resolved_callback (t m : String) (c : Class) (z : ℤ) (rc ic : ChildConfig) :
    compileCallback t m (callback (scalar c z)) rc ic =
      if z < 0 then .error "rcmult: negative resolved latency (Lean adapter)"
      else .ok (generate (mixerOwned t m) z.toNat rc ic) := by
  have hr : latencyArg (callback (scalar c z)) = scalar c z :=
    (callback_exact false (scalar c z) .nil).2.1
  simp only [compileCallback,hr]
  simp [integral,scalar,realNumber,resolveLatency,checked]
  rfl

theorem callback_run (t m : String) (cls : Class) (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T fuel : ℕ) :
    Netlist.sem fuel (compileCallback t m (callback (scalar cls (L : ℤ))) rc ic) ins T =
      if t = "block" ∧ m = "mixer" ∧ L = 0 then combSpec rc ic ins T
      else spec L rc ic ins T := by
  rw [resolved_callback, ite_eq_right (show ¬ (L : ℤ) < 0 by omega)]
  simp [Netlist.sem,generate_run,resolvedSpec,mixerOwned,and_assoc]

/-- CASPER-344. The active regression input names the evaluated mask field.
The stale field alone cannot supply this latency. -/
theorem regression_mult_latency (t m : String) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T fuel : ℕ) :
    let a := pair "mult_latency" (scalar .double 2)
    compileCallback t m a rc ic = .ok (drawing 2 rc ic) ∧
    Netlist.sem fuel (compileCallback t m a rc ic) ins T =
      #[(List.range (T+1)).toArray.map (laneSpec 2 rc ins 2),
        (List.range (T+1)).toArray.map (laneSpec 2 ic ins 1)] ∧
    compileCallback t m (pair "latency" (scalar .double 2)) rc ic =
      .error "rcmult: missing resolved mult_latency (Lean adapter)" := by
  dsimp only
  have good : compileCallback t m (pair "mult_latency" (scalar .double 2)) rc ic =
      .ok (drawing 2 rc ic) := by
    have h := resolved_callback t m .double 2 rc ic
    simpa [callback,generate_partition] using h
  refine ⟨good,?_,?_⟩
  · have h := callback_run t m .double 2 rc ic ins T fuel
    simpa [callback,spec] using h
  · unfold compileCallback
    rw [(callback_exact false (scalar .double 2) .nil).2.2.1]
    rfl

theorem comb_numerical (rc ic : ChildConfig) (ins : Array (Array (Option TV)))
    (T n : ℕ) (ht : n ≤ T) (d s k : TV) (hd : Canonical d) (hs : Canonical s) (hk : Canonical k)
    (h0 : sample ins 0 n = some d) (h1 : sample ins 1 n = some s) (h2 : sample ins 2 n = some k) :
    (sample ((generate true 0 rc ic).run ins T) 0 n).map TV.val = some (integerSpec rc d k) ∧
    (sample ((generate true 0 rc ic).run ins T) 1 n).map TV.val = some (integerSpec ic d s) := by
  obtain ⟨hr,hi⟩ := combinational_sample rc ic ins T n ht
  rw [hr,hi,h0,h1,h2]
  simp [product_integerSpec rc d k hd hk,product_integerSpec ic d s hd hs]

/-- Immediate delivery is indexed by the admission clock itself. -/
theorem comb_delivery (rc ic : ChildConfig) (ins : Array (Array (Option TV)))
    (T n : ℕ) (ht : n ≤ T) (d s k : TV)
    (h0 : sample ins 0 n = some d) (h1 : sample ins 1 n = some s) (h2 : sample ins 2 n = some k) :
    sample ((generate true 0 rc ic).run ins T) 0 n = some (product rc d k) ∧
    sample ((generate true 0 rc ic).run ins T) 1 n = some (product ic d s) ∧
    deliveredEvent 0 ins 2 n = some ⟨n,d,k⟩ ∧ deliveredEvent 0 ins 1 n = some ⟨n,d,s⟩ := by
  obtain ⟨hr,hi⟩ := combinational_sample rc ic ins T n ht
  simp [hr,hi,deliveredEvent,eventAt,h0,h1,h2]

end Casper.Rcmult
