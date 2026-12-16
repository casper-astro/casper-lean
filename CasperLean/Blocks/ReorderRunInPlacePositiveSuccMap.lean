/- Actual current-map and Terminator successor visits. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccBuffer
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem start_prefix (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s i q : ℕ)
    (h : ((reorderInPlaceStart map ml bl fl b ins T)[i]!).isSome = true) :
    (List.range (s+1)).mapM (fun k =>
      ((reorderInPlaceStart map ml bl fl b ins T)[i]!).map (fun outs =>
        (outs[q-1]?.getD (Array.replicate (T+1) none))[k]?.getD none)) =
    some (reorderInPlaceSamplePrefix s (reorderInPlaceSourceSample map ml bl fl b ins T i q)).toList := by
  cases ho : (reorderInPlaceStart map ml bl fl b ins T)[i]! with
  | none => simp [ho] at h
  | some outs =>
    have hp := reorderInPlace_start_mapM map ml bl fl b ins T i q s outs ho
    simpa [ho,reorderInPlaceSamplePrefix] using hp

theorem reorderInPlaceVisit_positive_current (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s
      (reorderInPlacePositiveAfterBuffer map ml bl fl b ins T s,true) 28 =
      .yield (reorderInPlacePositiveAfterMap map ml bl fl b ins T s,true) := by
  have hdead : (reorderInPlaceStart map ml bl fl b ins T)[33+reorderInPlaceExtra b]! = none := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  have hAddr : ((reorderInPlaceStart map ml bl fl b ins T)[31+reorderInPlaceExtra b]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨oAddr,hoAddr⟩ := Option.isSome_iff_exists.mp hAddr
  have hpAddr := start_prefix map ml bl fl b ins T s (31+reorderInPlaceExtra b) 1 hAddr
  simp [List.range_succ,hoAddr] at hpAddr
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hoAddr hpAddr
  have hWe : ((reorderInPlaceStart map ml bl fl b ins T)[30+reorderInPlaceExtra b]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨oWe,hoWe⟩ := Option.isSome_iff_exists.mp hWe
  have hpWe := start_prefix map ml bl fl b ins T s (30+reorderInPlaceExtra b) 1 hWe
  simp [List.range_succ,hoWe] at hpWe
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hoWe hpWe
  have hB : ((reorderInPlaceStart map ml bl fl b ins T)[27]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨oB,hoB⟩ := Option.isSome_iff_exists.mp hB
  have hpB := start_prefix map ml bl fl b ins T s (27) 1 hB
  simp [List.range_succ,hoB] at hpB
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hoB hpB
  have hBlank : ((reorderInPlaceStart map ml bl fl b ins T)[30]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨oBlank,hoBlank⟩ := Option.isSome_iff_exists.mp hBlank
  have hpBlank := start_prefix map ml bl fl b ins T s (30) 1 hBlank
  simp [List.range_succ,hoBlank] at hpBlank
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hoBlank hpBlank
  have hNever : ((reorderInPlaceStart map ml bl fl b ins T)[31]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨oNever,hoNever⟩ := Option.isSome_iff_exists.mp hNever
  have hpNever := start_prefix map ml bl fl b ins T s (31) 1 hNever
  simp [List.range_succ,hoNever] at hpNever
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hoNever hpNever
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hdead
  have hprefix := reorderInPlace_sdrPast_samplePrefix T (s+1) s
    (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dnew) hs (by omega)
  simp [sdrPast,List.range_succ,show s<T+1 by omega] at hprefix
  have hsetA := sdrPast_set T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).currentA) hs
  have hsetB := sdrPast_set T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).currentB) hs
  simp only [sdrPast,Nat.lt_succ_iff,Array.set!_eq_setIfInBounds] at hsetA hsetB
  have hA := reorderInPlacePositive_current map ml bl fl b ins T s false
  have hCurB := reorderInPlacePositive_current map ml bl fl b ins T s true
  simp only [Bool.false_eq_true,ite_false,ite_true,reorderInPlaceChildSample,
    reorderInPlacePositiveCurrentInputs,reorderInPlacePositiveFieldPrefix] at hA hCurB
  cases b <;> simp [reorderInPlaceExtra] at hA hCurB <;>
    simp only [reorderInPlaceExtra,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at hoAddr hpAddr hoWe hpWe hdead <;>
    simp [sdrVisit,reorderInPlacePositiveAfterMap,reorderInPlacePositiveAfterBuffer,
      reorderInPlacePositiveAfterExpand,reorderInPlacePositiveAfterRep,
      reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,hdead,hoAddr,hoWe,hoB,hoBlank,hoNever,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hprefix,hpAddr,hpWe,hpB,hpBlank,hpNever,hsetA,hsetB,← hA,← hCurB]


theorem reorderInPlaceVisit_positive_term (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl b))
      (reorderInPlaceDrivers b) T (reorderInPlaceStart map ml bl fl b ins T)
      (reorderInPlaceActive b) s
      (reorderInPlacePositiveAfterMap map ml bl fl b ins T s,true) 29 =
      .yield (reorderInPlacePositiveSucc2 map ml bl fl b ins T s,true) := by
  have hprefix := reorderInPlace_sdrPast_samplePrefix T (s+1) s
    (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).currentA) hs (by omega)
  simp [sdrPast,List.range_succ,show s<T+1 by omega] at hprefix
  have hset :
      (sdrPast T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).term)).setIfInBounds
        s (some none) =
      sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).term) := by
    rw [← (reorderInPlacePositive_dout map ml bl fl b ins T s).2]
    exact sdrPast_set T s _ hs
  simp only [sdrPast,Nat.lt_succ_iff] at hset
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveAfterMap,reorderInPlacePositiveAfterBuffer,
      reorderInPlacePositiveAfterExpand,reorderInPlacePositiveAfterRep,
      reorderInPlacePositiveSucc1,reorderInPlacePositiveSucc2,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceStart,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hprefix,hset]


end Casper.Blocks
