/- First productive successor pass of the original scheduler. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccWait
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccRom
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- The first productive successor pass computes the mux, ROM and dnew. -/
theorem reorderInPlacePass_positive_succ1 (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) (ht : t+1≤T) :
    reorderInPlacePass map ml bl fl b ins T (t+1)
      (reorderInPlacePositiveExpected map ml bl fl b ins T (t+1)) =
      (reorderInPlacePositiveSucc1 map ml bl fl b ins T (t+1),true) := by
  let nl := reorderSyncInPlaceRaw map ml bl fl b
  let st := reorderInPlaceStart map ml bl fl b ins T
  let drv := reorderInPlaceDrivers b
  let R := reorderInPlaceActive b
  let s := t+1
  let E := reorderInPlacePositiveExpected map ml bl fl b ins T s
  let P := reorderInPlacePositiveAfterMux map ml bl fl b ins T s
  let A := reorderInPlacePositiveAfterRom map ml bl fl b ins T s
  let D := reorderInPlacePositiveSucc1 map ml bl fl b ins T s
  have h16 := reorderInPlaceVisit_positive_first_wait map ml bl fl b ins T s 16 ht (by simp)
  have h17 := reorderInPlaceVisit_positive_first_wait map ml bl fl b ins T s 17 ht (by simp)
  have h18 := reorderInPlaceVisit_positive_first_wait map ml bl fl b ins T s 18 ht (by simp)
  have h19 := reorderInPlaceVisit_positive_first_wait map ml bl fl b ins T s 19 ht (by simp)
  change sdrVisit (runPrim nl) drv T st R s (E,false) 16 = .yield (E,false) at h16
  change sdrVisit (runPrim nl) drv T st R s (E,false) 17 = .yield (E,false) at h17
  change sdrVisit (runPrim nl) drv T st R s (E,false) 18 = .yield (E,false) at h18
  change sdrVisit (runPrim nl) drv T st R s (E,false) 19 = .yield (E,false) at h19
  have hmux : sdrVisit (runPrim nl) drv T st R s (E,false) 26 = .yield (P,true) :=
    reorderInPlaceVisit_positive_mux map ml bl fl b ins T t ht
  have h28 := reorderInPlaceVisit_positive_map_wait map ml bl fl b ins T s 28 ht (by simp)
  have h29 := reorderInPlaceVisit_positive_map_wait map ml bl fl b ins T s 29 ht (by simp)
  change sdrVisit (runPrim nl) drv T st R s (P,true) 28 = .yield (P,true) at h28
  change sdrVisit (runPrim nl) drv T st R s (P,true) 29 = .yield (P,true) at h29
  have hrom : sdrVisit (runPrim nl) drv T st R s (P,true) (32+reorderInPlaceExtra b) = .yield (A,true) :=
    reorderInPlaceVisit_positive_rom map ml bl fl b ins T t hml ht
  have hdnew : sdrVisit (runPrim nl) drv T st R s (A,true) (33+reorderInPlaceExtra b) = .yield (D,true) :=
    reorderInPlaceVisit_positive_dnew map ml bl fl b ins T t ht
  unfold reorderInPlacePass
  change (forIn (reorderInPlaceActiveNodes b) (E,false)
    (fun i acc => sdrVisit (runPrim nl) drv T st R s acc i) : Id (SDRTrace × Bool)) = pure (D,true)
  simp [reorderInPlaceActiveNodes,List.forIn_cons,h16,h17,h18,h19,hmux,h28,h29,hrom,hdnew,pure,bind,Bind.bind]

end Casper.Blocks
