/- Third successor pass: actual output port reads the completed buffer. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccBase
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem ripSucc_out (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    let E := reorderInPlacePositiveExpected map ml bl fl b ins T (s+1)
    let V := E.set! 16 #[sdrPast T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dout)]
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s (V,false) 16 = .yield (E,true) := by
  have hset :
      (sdrPast T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dout)).setIfInBounds
        s (some (reorderInPlacePositiveAt map ml bl fl b ins T s).buf) =
      sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dout) := by
    rw [← (reorderInPlacePositive_dout map ml bl fl b ins T s).1]
    exact sdrPast_set T s _ hs
  simp only [sdrPast,Nat.lt_succ_iff] at hset
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveExpected,reorderSyncInPlaceRaw_prim,
      reorderInPlacePrims,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceDrivers,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hset]


private theorem forIn_fixed' {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f=(pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

/-- The third productive successor pass resolves the physical data outport. -/
theorem reorderInPlacePass_positive_succ3 (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    reorderInPlacePass map ml bl fl b ins T s
      (reorderInPlacePositiveSucc2 map ml bl fl b ins T s) =
      (reorderInPlacePositiveExpected map ml bl fl b ins T (s+1),true) := by
  let E := reorderInPlacePositiveExpected map ml bl fl b ins T (s+1)
  let V := reorderInPlacePositiveSucc2 map ml bl fl b ins T s
  let prim := runPrim (reorderSyncInPlaceRaw map ml bl fl b)
  let drv := reorderInPlaceDrivers b
  let st := reorderInPlaceStart map ml bl fl b ins T
  let R := reorderInPlaceActive b
  let tail := [17,18,19,26,28,29,32+reorderInPlaceExtra b,33+reorderInPlaceExtra b]
  have hn : reorderInPlaceActiveNodes b = 16::tail := rfl
  have hv : sdrVisit prim drv T st R s (V,false) 16 = .yield (E,true) := by
    exact ripSucc_out map ml bl fl b ins T s hs
  unfold reorderInPlacePass
  rw [hn,List.forIn_cons,hv]
  change (forIn tail (E,true) (fun i acc => sdrVisit prim drv T st R s acc i) : Id (SDRTrace × Bool)) =
    pure (E,true)
  apply forIn_fixed'
  intro i hi
  apply reorderInPlaceVisit_ready
  apply reorderInPlacePositiveExpected_ready map ml bl fl b ins T s i hs
  rw [hn]
  simp [hi]

end Casper.Blocks
