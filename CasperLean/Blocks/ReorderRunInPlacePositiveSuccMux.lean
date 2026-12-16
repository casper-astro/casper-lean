/- The true registered-mux successor visit. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccBase
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def reorderInPlacePositiveAfterMux (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveExpected map ml bl fl b ins T s).set! 26
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).mux)]

def reorderInPlacePositiveAfterRom (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  (reorderInPlacePositiveAfterMux map ml bl fl b ins T s).set! (32+reorderInPlaceExtra b)
    #[sdrPast T (s+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).rom)]

theorem reorderInPlaceVisit_positive_mux (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+1≤T) :
    let nl := reorderSyncInPlaceRaw map ml bl fl b
    let st := reorderInPlaceStart map ml bl fl b ins T
    let v := reorderInPlacePositiveExpected map ml bl fl b ins T (t+1)
    let w := reorderInPlacePositiveAfterMux map ml bl fl b ins T (t+1)
    sdrVisit (runPrim nl) (reorderInPlaceDrivers b) T st (reorderInPlaceActive b) (t+1) (v,false) 26 =
      .yield (w,true) := by
  have h25 : ((reorderInPlaceStart map ml bl fl b ins T)[25]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  have h31 : ((reorderInPlaceStart map ml bl fl b ins T)[31+reorderInPlaceExtra b]!).isSome = true := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  have h28 : (reorderInPlaceStart map ml bl fl b ins T)[28]! = none := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  obtain ⟨o25,ho25⟩ := Option.isSome_iff_exists.mp h25
  obtain ⟨o31,ho31⟩ := Option.isSome_iff_exists.mp h31
  have hset := sdrPast_set T (t+1) (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).mux) ht
  have hmux := reorderInPlacePositive_mux_succ map ml bl fl b ins T t
  simp only [sdrPast,Nat.lt_succ_iff,Array.set!_eq_setIfInBounds] at hset
  simp [reorderInPlaceComb,reorderInPlaceSourceSample,reorderInPlacePort,ho25,ho31,
    Option.bind_assoc] at hmux
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,reorderInPlaceExtra] at h28 ho25 ho31
  cases b <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.reduceAdd] at ho31 <;>
    simp [sdrVisit,reorderInPlacePositiveAfterMux,reorderInPlacePositiveExpected,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,h28,ho25,ho31,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,sdrPast,ht,
      show t<T+1 by omega,Prim.outPorts,Prim.stateful,Prim.latency,Prim.arity,
      List.range_succ,pure,Id.run,bind,Bind.bind,Option.bind_assoc,hset,← hmux]

end Casper.Blocks
