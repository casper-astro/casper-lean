/- Second successor pass intermediate states and actual address replication. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccBase
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- Intermediate source-order states of the second productive pass. -/
def reorderInPlacePositiveAfterRep (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveSucc1 map ml bl fl b ins T s).set! 17
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrRep)]

def reorderInPlacePositiveAfterExpand (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveAfterRep map ml bl fl b ins T s).set! 18
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrExpand)]

def reorderInPlacePositiveAfterBuffer (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveAfterExpand map ml bl fl b ins T s).set! 19
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).buf)]

def reorderInPlacePositiveAfterMap (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveAfterBuffer map ml bl fl b ins T s).set! 28
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).currentA),
      sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).currentB)]

theorem reorderInPlaceVisit_positive_rep (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    let nl := reorderSyncInPlaceRaw map ml bl fl b
    let st := reorderInPlaceStart map ml bl fl b ins T
    let v := reorderInPlacePositiveSucc1 map ml bl fl b ins T s
    let w := reorderInPlacePositiveAfterRep map ml bl fl b ins T s
    sdrVisit (runPrim nl) (reorderInPlaceDrivers b) T st (reorderInPlaceActive b) s (v,false) 17 =
      .yield (w,true) := by
  have hprefix := reorderInPlace_sdrPast_samplePrefix T (s+1) s
    (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).mux) hs (by omega)
  simp [sdrPast,List.range_succ,show s<T+1 by omega] at hprefix
  have hset := sdrPast_set T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrRep) hs
  have hrep := reorderInPlacePositive_addrRep map ml bl fl b ins T s
  simp only [sdrPast,Nat.lt_succ_iff,Array.set!_eq_setIfInBounds] at hset
  simp only [reorderInPlacePositiveFieldPrefix,reorderInPlaceChildSample] at hrep
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveAfterRep,reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hprefix,hset,← hrep,
      ]

end Casper.Blocks
