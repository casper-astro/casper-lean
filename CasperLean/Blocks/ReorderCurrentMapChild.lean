/- The exact compiled current-map child of the generated in-place graph. -/
import CasperLean.Blocks.ReorderCurrentMapProofs
import CasperLean.Blocks.ReorderRunInPlaceStructure
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Executing original node 28 invokes the proved writable-RAM trace, with
the source's saturated image and asymmetric front registers. This is a
child contract; the enclosing feedback scheduler is a separate obligation. -/
theorem reorderInPlace_currentMap_sample (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV)))
    (srcs : List (Array (Option TV))) (T q t : ℕ) (hq : q < 2) (ht : t ≤ T) :
    ((runBlockStreams ins T (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap) 28)
      srcs)[q]?.bind (·[t]?)).getD none =
      reorderDpramOutput (reorderCm0 (2^(Nat.log2 (map.length-1)+1)))
        {w:=Nat.log2 (map.length-1)+1} ml (1+ml+1) srcs.toArray q t := by
  rw [reorderSyncInPlaceRaw_prim]
  cases bramMap <;> simp [reorderInPlacePrims]
  all_goals
    rw [run_lib_sample ins T _ _ _ 2 _ srcs q t hq]
    exact busDpramSem_sample _ _ _ _ _ T q t hq ht

end Casper.Blocks
