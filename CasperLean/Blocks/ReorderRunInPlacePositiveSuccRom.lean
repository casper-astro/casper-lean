/- Actual ROM and dnew successor visits. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccMux
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem reorderInPlaceVisit_positive_rom (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) (ht : t+1≤T) :
    let s := t+1
    let E := reorderInPlacePositiveExpected map ml bl fl b ins T s
    let P := E.set! 26 #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).mux)]
    let R := P.set! (32+reorderInPlaceExtra b)
      #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).rom)]
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s (P,true) (32+reorderInPlaceExtra b) = .yield (R,true) := by
  have hset :
      (sdrPast T (t+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).rom)).setIfInBounds
        (t+1) (some (if t+1 < ml then some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ else
          ((reorderInPlacePositiveAt map ml bl fl b ins T (t+1-ml)).mux).map
            (fun v => ⟨{w:=Nat.log2 (map.length-1)+1},
              (map.map Int.toNat).getD (v.bits % (map.map Int.toNat).length) 0⟩))) =
      sdrPast T (t+1+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).rom) := by
    rw [← reorderInPlacePositive_rom map ml bl fl b ins T (t+1) hml]
    exact sdrPast_set T (t+1) _ ht
  simp only [sdrPast,Nat.lt_succ_iff] at hset
  have hpast : t+1-ml≤T := by omega
  by_cases hm : t+1 < ml <;> cases b <;> simp [hm] at hset <;>
    simp [sdrVisit,reorderInPlacePositiveExpected,reorderSyncInPlaceRaw_prim,
      reorderInPlacePrims,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceDrivers,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,ht,hpast,hm,
      Prim.outPorts,List.range_succ,pure,Id.run,hset]


theorem reorderInPlaceVisit_positive_dnew (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+1≤T) :
    let s := t+1
    let E := reorderInPlacePositiveExpected map ml bl fl b ins T s
    let P := E.set! 26 #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).mux)]
    let R := P.set! (32+reorderInPlaceExtra b)
      #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).rom)]
    let D := R.set! (33+reorderInPlaceExtra b)
      #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dnew)]
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s (R,true) (33+reorderInPlaceExtra b) = .yield (D,true) := by
  have hset :
      (sdrPast T (t+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dnew)).setIfInBounds
        (t+1) (some (reorderInPlacePositiveAt map ml bl fl b ins T t).rom) =
      sdrPast T (t+1+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dnew) := by
    rw [← reorderInPlacePositive_dnew_succ map ml bl fl b ins T t]
    exact sdrPast_set T (t+1) _ ht
  simp only [sdrPast,Nat.lt_succ_iff] at hset
  have hpast : t≤T := by omega
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveExpected,reorderSyncInPlaceRaw_prim,
      reorderInPlacePrims,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceDrivers,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,ht,hpast,
      Prim.outPorts,List.range_succ,pure,Id.run,hset]


end Casper.Blocks
