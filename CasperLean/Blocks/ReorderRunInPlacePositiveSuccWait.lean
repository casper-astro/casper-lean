/- Actual successor visits that wait on uncomputed prefix cells. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccMux
namespace Casper.Blocks
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open Casper.HW Casper.HW.Netlist

theorem reorderInPlacePast_mapM_missing (T s : ℕ) (f : ℕ → Option TV) (hs : s≤T) :
    (List.range (s+1)).mapM (fun k => ((sdrPast T s f)[k]?).getD none) = none := by
  have hlast : ((sdrPast T s f)[s]?).getD none = none := by
    rw [reorderInPlacePast_getD T s s f hs]
    simp
  rw [List.range_succ,List.mapM_append]
  simp only [List.mapM_cons,List.mapM_nil,hlast]
  cases (List.mapM (fun k => ((sdrPast T s f)[k]?).getD none) (List.range s)) <;> rfl

/-- Before the mux is updated, all four downstream data nodes wait. -/
theorem reorderInPlaceVisit_positive_first_wait (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s i : ℕ) (hs : s≤T)
    (hi : i∈([16,17,18,19] : List ℕ)) :
    let v := reorderInPlacePositiveExpected map ml bl fl b ins T s
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s (v,false) i = .yield (v,false) := by
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [sdrVisit,reorderInPlacePositiveExpected,reorderSyncInPlaceRaw_prim,
      reorderInPlacePrims,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceDrivers,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      List.range_succ,pure,Id.run]

/-- The current-map library and its Terminator wait until the new dnew cell is known. -/
theorem reorderInPlaceVisit_positive_map_wait (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s i : ℕ) (hs : s≤T)
    (hi : i∈([28,29] : List ℕ)) :
    let v := reorderInPlacePositiveAfterMux map ml bl fl b ins T s
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s (v,true) i = .yield (v,true) := by
  simp at hi
  rcases hi with rfl|rfl <;> cases b <;>
    simp [sdrVisit,reorderInPlacePositiveAfterMux,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceExtra,
      reorderInPlaceActive,reorderInPlaceDrivers,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      List.range_succ,pure,Id.run]

end Casper.Blocks
