/- Second productive successor pass of the original scheduler. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccMap
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccReady
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem wait_out (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    let v := reorderInPlacePositiveSucc1 map ml bl fl b ins T s
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b)) (reorderInPlaceDrivers b) T
      (reorderInPlaceStart map ml bl fl b ins T) (reorderInPlaceActive b) s (v,false) 16 = .yield (v,false) := by
  cases b <;> simp [sdrVisit,reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceExtra,reorderInPlaceActive,
    reorderInPlaceDrivers,reorderInPlaceStart,
    sdrPast,hs,List.range_succ,pure,Id.run]

private theorem mux_ready (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    (((reorderInPlacePositiveAfterBuffer map ml bl fl b ins T s)[26]!)[0]!)[s]!.isSome = true := by
  cases b <;> simp [reorderInPlacePositiveAfterBuffer,reorderInPlacePositiveAfterExpand,
    reorderInPlacePositiveAfterRep,reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
    reorderInPlaceExtra,sdrPast,hs]

private theorem end_ready (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s i : ℕ) (hs : s≤T)
    (hi : i∈[32+reorderInPlaceExtra b,33+reorderInPlaceExtra b]) :
    (((reorderInPlacePositiveSucc2 map ml bl fl b ins T s)[i]!)[0]!)[s]!.isSome = true := by
  cases b with
  | false =>
    simp [reorderInPlaceExtra] at hi
    rcases hi with rfl|rfl <;> simp [reorderInPlacePositiveSucc2,
      reorderInPlacePositiveExpected,reorderInPlaceExtra,sdrPast,hs]
  | true =>
    simp [reorderInPlaceExtra] at hi
    rcases hi with rfl|rfl <;> simp [reorderInPlacePositiveSucc2,
      reorderInPlacePositiveExpected,reorderInPlaceExtra,sdrPast,hs]

/-- The second productive successor pass computes all actual source children. -/
theorem reorderInPlacePass_positive_succ2 (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    reorderInPlacePass map ml bl fl b ins T s
      (reorderInPlacePositiveSucc1 map ml bl fl b ins T s) =
      (reorderInPlacePositiveSucc2 map ml bl fl b ins T s,true) := by
  let nl := reorderSyncInPlaceRaw map ml bl fl b
  let st := reorderInPlaceStart map ml bl fl b ins T
  let drv := reorderInPlaceDrivers b
  let R := reorderInPlaceActive b
  let E := reorderInPlacePositiveSucc1 map ml bl fl b ins T s
  let P := reorderInPlacePositiveAfterRep map ml bl fl b ins T s
  let A := reorderInPlacePositiveAfterExpand map ml bl fl b ins T s
  let B := reorderInPlacePositiveAfterBuffer map ml bl fl b ins T s
  let C := reorderInPlacePositiveAfterMap map ml bl fl b ins T s
  let D := reorderInPlacePositiveSucc2 map ml bl fl b ins T s
  have h16 : sdrVisit (runPrim nl) drv T st R s (E,false) 16 = .yield (E,false) :=
    wait_out map ml bl fl b ins T s hs
  have h17 : sdrVisit (runPrim nl) drv T st R s (E,false) 17 = .yield (P,true) :=
    reorderInPlaceVisit_positive_rep map ml bl fl b ins T s hs
  have h18 : sdrVisit (runPrim nl) drv T st R s (P,true) 18 = .yield (A,true) :=
    reorderInPlaceVisit_positive_expand map ml bl fl b ins T s hs
  have h19 : sdrVisit (runPrim nl) drv T st R s (A,true) 19 = .yield (B,true) :=
    reorderInPlaceVisit_positive_buffer map ml bl fl b ins T s hs
  have h26 : sdrVisit (runPrim nl) drv T st R s (B,true) 26 = .yield (B,true) :=
    reorderInPlaceVisit_ready _ _ _ _ _ _ _ _ _ (mux_ready map ml bl fl b ins T s hs)
  have h28 : sdrVisit (runPrim nl) drv T st R s (B,true) 28 = .yield (C,true) :=
    reorderInPlaceVisit_positive_current map ml bl fl b ins T s hs
  have h29 : sdrVisit (runPrim nl) drv T st R s (C,true) 29 = .yield (D,true) :=
    reorderInPlaceVisit_positive_term map ml bl fl b ins T s hs
  have h32 : sdrVisit (runPrim nl) drv T st R s (D,true) (32+reorderInPlaceExtra b) = .yield (D,true) :=
    reorderInPlaceVisit_ready _ _ _ _ _ _ _ _ _
      (end_ready map ml bl fl b ins T s (32+reorderInPlaceExtra b) hs (by simp))
  have h33 : sdrVisit (runPrim nl) drv T st R s (D,true) (33+reorderInPlaceExtra b) = .yield (D,true) :=
    reorderInPlaceVisit_ready _ _ _ _ _ _ _ _ _
      (end_ready map ml bl fl b ins T s (33+reorderInPlaceExtra b) hs (by simp))
  unfold reorderInPlacePass
  change (forIn (reorderInPlaceActiveNodes b) (E,false)
    (fun i acc => sdrVisit (runPrim nl) drv T st R s acc i) : Id (SDRTrace × Bool)) = pure (D,true)
  simp [reorderInPlaceActiveNodes,List.forIn_cons,h16,h17,h18,h19,h26,h28,h29,h32,h33,pure,bind,Bind.bind]

end Casper.Blocks
