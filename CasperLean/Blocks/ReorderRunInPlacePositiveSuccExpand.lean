/- Actual address-expander successor visit. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccRep
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem reorderInPlaceVisit_positive_expand (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    let nl := reorderSyncInPlaceRaw map ml bl fl b
    let st := reorderInPlaceStart map ml bl fl b ins T
    let v := reorderInPlacePositiveAfterRep map ml bl fl b ins T s
    let w := reorderInPlacePositiveAfterExpand map ml bl fl b ins T s
    sdrVisit (runPrim nl) (reorderInPlaceDrivers b) T st (reorderInPlaceActive b) s (v,true) 18 =
      .yield (w,true) := by
  have hprefix := reorderInPlace_sdrPast_samplePrefix T (s+1) s
    (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrRep) hs (by omega)
  simp [sdrPast,List.range_succ,show s<T+1 by omega] at hprefix
  have hset := sdrPast_set T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrExpand) hs
  have hexp := reorderInPlacePositive_addrExpand map ml bl fl b ins T s
  simp only [sdrPast,Nat.lt_succ_iff,Array.set!_eq_setIfInBounds] at hset
  simp only [reorderInPlacePositiveFieldPrefix,reorderInPlaceChildSample] at hexp
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveAfterExpand,reorderInPlacePositiveAfterRep,
      reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hprefix,hset,← hexp]

end Casper.Blocks
