/- Prefix and causal identities for the positive-latency candidate trace. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveTraceCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- A history entry never changes after the cycle that created it. -/
theorem reorderInPlacePositiveHistory_get (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t s : ℕ) (hs : s<t) :
    (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t)[s]? =
      some (reorderInPlacePositiveAt map ml bl fl bramMap ins T s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [reorderInPlacePositiveHistory_succ,Array.getElem?_push,
      reorderInPlacePositiveHistory_size]
    by_cases h : s<t
    · rw [ite_eq_right (show s≠t by omega)]
      exact ih h
    · have he : s=t := by omega
      subst s
      rw [ite_eq_left rfl]

/-- Selecting any field of an earlier history yields the original cycle value. -/
theorem reorderInPlaceHistorySample_at (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t s : ℕ) (hs : s<t)
    (f : ReorderInPlaceCycle → Option TV) :
    reorderInPlaceHistorySample (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t) f s =
      f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s) := by
  simp [reorderInPlaceHistorySample,reorderInPlacePositiveHistory_get map ml bl fl bramMap ins T t s hs]

/-- Mapping a field over the prior history gives exactly the exclusive
prefix of the same horizon-independent per-cycle values. -/
theorem reorderInPlacePositiveHistory_map (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (f : ReorderInPlaceCycle → Option TV) :
    (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t).map f =
      (List.range t).toArray.map (fun s => f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s)) := by
  apply Array.ext
  · simp [reorderInPlacePositiveHistory_size]
  · intro s hs hs'
    have hst : s<t := by simpa [reorderInPlacePositiveHistory_size] using hs
    have h := reorderInPlacePositiveHistory_get map ml bl fl bramMap ins T t s hst
    have hi : s < (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t).size := by
      simpa [reorderInPlacePositiveHistory_size] using hst
    rw [Array.getElem?_eq_getElem hi] at h
    simp [Option.some.inj h]

/-- The source-prefix array has exactly the requested number of cycles. -/
@[simp] theorem reorderInPlaceSamplePrefix_size (t : ℕ) (f : ℕ → Option TV) :
    (reorderInPlaceSamplePrefix t f).size=t+1 := by simp [reorderInPlaceSamplePrefix]

theorem reorderInPlaceSamplePrefix_get (t s : ℕ) (f : ℕ → Option TV) (hs : s≤t) :
    ((reorderInPlaceSamplePrefix t f)[s]?).getD none=f s := by
  simp [reorderInPlaceSamplePrefix,show s<t+1 by omega]

/-- Past records, followed by their current field, form the exact finite input
array consumed by the corresponding source library child. -/
theorem reorderInPlacePositiveHistory_prefix (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (f : ReorderInPlaceCycle → Option TV) :
    ((reorderInPlacePositiveHistory map ml bl fl bramMap ins T t).map f).push
      (f (reorderInPlacePositiveAt map ml bl fl bramMap ins T t)) =
    reorderInPlaceSamplePrefix t (fun s => f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s)) := by
  apply Array.ext
  · simp [reorderInPlacePositiveHistory_size,reorderInPlaceSamplePrefix]
  · intro s hs hs'
    have hsT : s<t+1 := by simpa [reorderInPlaceSamplePrefix] using hs'
    by_cases hst : s<t
    · have h := reorderInPlacePositiveHistory_get map ml bl fl bramMap ins T t s hst
      have hv : (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t)[s]'(by
          simpa [reorderInPlacePositiveHistory_size] using hst) =
          reorderInPlacePositiveAt map ml bl fl bramMap ins T s := by
        rw [Array.getElem?_eq_getElem (by simpa [reorderInPlacePositiveHistory_size] using hst)] at h
        exact Option.some.inj h
      simp [reorderInPlaceSamplePrefix,Array.getElem_push,Array.getElem_map,
        reorderInPlacePositiveHistory_size,hst,hv]
    · have he : s=t := by omega
      subst s
      simp [reorderInPlaceSamplePrefix,Array.getElem_push,Array.getElem_map,
        reorderInPlacePositiveHistory_size]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The candidate table initially agrees with the actual residual storage,
including the two-port current-map node and one-port Terminator placeholder. -/
theorem reorderInPlacePositiveExpected_initial (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    sdrInitialTrace (34+reorderInPlaceExtra bramMap)
      (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap)) T =
      reorderInPlacePositiveExpected map ml bl fl bramMap ins T 0 := by
  cases bramMap <;> simp [sdrInitialTrace,reorderInPlacePositiveExpected,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceExtra,
    Prim.outPorts,sdrPast_zero,List.range_succ,Array.replicate_succ]

/-- The candidate rows use precisely the physical source indexes and ports. -/
theorem reorderInPlacePositiveExpected_rows (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    let expected := reorderInPlacePositiveExpected map ml bl fl bramMap ins T t
    let val_ (f : ReorderInPlaceCycle → Option TV) (s : ℕ) :=
      f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s)
    expected[16]? = some #[sdrPast T t (val_ (·.dout))] ∧
    expected[17]? = some #[sdrPast T t (val_ (·.addrRep))] ∧
    expected[18]? = some #[sdrPast T t (val_ (·.addrExpand))] ∧
    expected[19]? = some #[sdrPast T t (val_ (·.buf))] ∧
    expected[26]? = some #[sdrPast T t (val_ (·.mux))] ∧
    expected[28]? = some #[sdrPast T t (val_ (·.currentA)),sdrPast T t (val_ (·.currentB))] ∧
    expected[29]? = some #[sdrPast T t (val_ (·.term))] ∧
    expected[32+reorderInPlaceExtra bramMap]? = some #[sdrPast T t (val_ (·.rom))] ∧
    expected[33+reorderInPlaceExtra bramMap]? = some #[sdrPast T t (val_ (·.dnew))] := by
  cases bramMap <;> simp [reorderInPlacePositiveExpected,reorderInPlaceExtra]

end Casper.Blocks
