/- Actual initialized data-RAM successor visit. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccExpand
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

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

theorem reorderInPlaceVisit_positive_buffer (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    let nl := reorderSyncInPlaceRaw map ml bl fl b
    let st := reorderInPlaceStart map ml bl fl b ins T
    let v := reorderInPlacePositiveAfterExpand map ml bl fl b ins T s
    let w := reorderInPlacePositiveAfterBuffer map ml bl fl b ins T s
    sdrVisit (runPrim nl) (reorderInPlaceDrivers b) T st (reorderInPlaceActive b) s (v,true) 19 =
      .yield (w,true) := by
  have h18 : (reorderInPlaceStart map ml bl fl b ins T)[18]! = none := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  have h15 : ((reorderInPlaceStart map ml bl fl b ins T)[15]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  have h7 : ((reorderInPlaceStart map ml bl fl b ins T)[7]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨o15,ho15⟩ := Option.isSome_iff_exists.mp h15
  obtain ⟨o7,ho7⟩ := Option.isSome_iff_exists.mp h7
  have hp15 := start_prefix map ml bl fl b ins T s 15 1 h15
  have hp7 := start_prefix map ml bl fl b ins T s 7 1 h7
  have hprefix := reorderInPlace_sdrPast_samplePrefix T (s+1) s
    (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).addrExpand) hs (by omega)
  simp [sdrPast,List.range_succ,show s<T+1 by omega] at hprefix
  simp [List.range_succ,ho15,ho7] at hp15 hp7
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at h18 ho15 ho7 hp15 hp7
  have hset := sdrPast_set T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).buf) hs
  have hbuf := reorderInPlacePositive_buf map ml bl fl b ins T s
  simp only [sdrPast,Nat.lt_succ_iff,Array.set!_eq_setIfInBounds] at hset
  simp only [reorderInPlacePositiveBufferInputs,reorderInPlacePositiveFieldPrefix,reorderInPlaceChildSample] at hbuf
  cases b <;>
    simp [sdrVisit,reorderInPlacePositiveAfterBuffer,reorderInPlacePositiveAfterExpand,
      reorderInPlacePositiveAfterRep,reorderInPlacePositiveSucc1,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,h18,ho15,ho7,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,hs,
      Prim.outPorts,List.range_succ,pure,Id.run,hprefix,hp15,hp7,hset,← hbuf]

end Casper.Blocks
