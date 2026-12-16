/- Inclusive optional-stream prefixes used by the actual in-place residual library calls. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveTraceCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Pointwise computed samples give a complete optional `mapM` prefix, even
when the computed TV sample itself is absent. -/
theorem reorderInPlace_mapM_prefix (t : ℕ) (g : ℕ → Option (Option TV))
    (f : ℕ → Option TV) (h : ∀ s≤t, g s = some (f s)) :
    (List.range (t+1)).mapM g = some ((List.range (t+1)).map f) := by
  have aux (xs : List ℕ) (hx : ∀ s∈xs, g s = some (f s)) :
      xs.mapM g = some (xs.map f) := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
        simp [List.mapM_cons,hx s (by simp),ih (fun u hu => hx u (by simp [hu]))]
  apply aux
  intro s hs
  exact h s (by simpa using hs)

/-- A completed `sdrPast` row supplies exactly the inclusive source library
prefix. The outer `some` is retained for computed missing TV samples. -/
theorem reorderInPlace_sdrPast_mapM (T n t : ℕ) (f : ℕ → Option TV)
    (ht : t≤T) (hn : t<n) :
    (List.range (t+1)).mapM (fun s => ((sdrPast T n f)[s]?).getD none) =
      some ((List.range (t+1)).map f) := by
  apply reorderInPlace_mapM_prefix
  intro s hs
  simp [sdrPast,show s<T+1 by omega,show s<n by omega]

/-- The same list is the actual candidate child-input array. -/
theorem reorderInPlace_sdrPast_samplePrefix (T n t : ℕ) (f : ℕ → Option TV)
    (ht : t≤T) (hn : t<n) :
    (List.range (t+1)).mapM (fun s => ((sdrPast T n f)[s]?).getD none) =
      some (reorderInPlaceSamplePrefix t f).toList := by
  rw [reorderInPlace_sdrPast_mapM T n t f ht hn]
  simp [reorderInPlaceSamplePrefix]

/-- A stream from a completed first-scan source node is always a computed
library-prefix sample; missing TV values remain present as `some none`. -/
theorem reorderInPlace_knownStart_mapM (T t q : ℕ)
    (outs : Array (Array (Option TV))) :
    (List.range (t+1)).mapM (fun s =>
      some ((outs[q-1]?.getD (Array.replicate (T+1) none))[s]?.getD none)) =
      some ((List.range (t+1)).map fun s =>
        (reorderInPlacePort T outs q)[s]?.getD none) := by
  apply reorderInPlace_mapM_prefix
  intro s hs
  rfl

/-- For any node already computed in the original first scan, the source
library's known-input branch materializes exactly its actual sampled prefix. -/
theorem reorderInPlace_start_mapM (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T i q t : ℕ)
    (outs : Array (Array (Option TV)))
    (hstart : (reorderInPlaceStart map ml bl fl bramMap ins T)[i]! = some outs) :
    (List.range (t+1)).mapM (fun s =>
      some ((outs[q-1]?.getD (Array.replicate (T+1) none))[s]?.getD none)) =
      some ((List.range (t+1)).map
        (reorderInPlaceSourceSample map ml bl fl bramMap ins T i q)) := by
  have hlist :
      (List.range (t+1)).map (fun s =>
        (reorderInPlacePort T outs q)[s]?.getD none) =
      (List.range (t+1)).map
        (reorderInPlaceSourceSample map ml bl fl bramMap ins T i q) := by
    apply List.map_congr_left
    intro s hs
    simp [reorderInPlaceSourceSample,hstart,reorderInPlacePort]
  rw [reorderInPlace_knownStart_mapM,hlist]

end Casper.Blocks
