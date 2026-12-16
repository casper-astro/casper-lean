/- The source in-place graph's off-loop valid and sync control chains. -/
import CasperLean.Blocks.ReorderRunInPlaceStart
import CasperLean.Blocks.ReorderRunControlValues
import CasperLean.Blocks.ReorderRunSyncOuterHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

/-- The valid block in the original in-place first scan is exactly the shared
order-one control block, regardless of the order of `map` or RAM layout. -/
theorem reorderInPlace_start_valid_o1 (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderInPlaceStart map ml bl fl bramMap ins T)[5]! =
      some ((reorderO1Table map ml bl fl ins T)[5]!) := by
  cases bramMap <;>
    simp [reorderInPlaceStart,reorderO1Table,reorderInPlacePrims,
      reorderSyncO1Raw,runPrim,runBlockStreams,reorderInPlacePort,reorderO1First,
      Nat.add_comm 2 ml]

/-- The sync block in the original in-place first scan is exactly the shared
order-one control block, including the nested enabled sync-delay child. -/
theorem reorderInPlace_start_sync_o1 (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderInPlaceStart map ml bl fl bramMap ins T)[13]! =
      some ((reorderO1Table map ml bl fl ins T)[13]!) := by
  cases bramMap <;>
    simp [reorderInPlaceStart,reorderO1Table,reorderInPlacePrims,
      reorderSyncO1Raw,runPrim,runBlockStreams,reorderInPlacePort,reorderO1First,
      Nat.add_comm 2 ml]

theorem reorderInPlace_start_valid_o1_sample (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt
      (reorderInPlacePort T
        (((reorderInPlaceStart map ml bl fl bramMap ins T)[5]!).getD #[]) 1) t =
      reorderRunAt ((reorderO1Outputs map ml bl fl ins T)[1]!) t := by
  rw [reorderInPlace_start_valid_o1]
  simp [reorderInPlacePort,reorderO1Outputs,reorderO1First]

theorem reorderInPlace_start_sync_o1_sample (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt
      (reorderInPlacePort T
        (((reorderInPlaceStart map ml bl fl bramMap ins T)[13]!).getD #[]) 1) t =
      reorderRunAt ((reorderO1Outputs map ml bl fl ins T)[0]!) t := by
  rw [reorderInPlace_start_sync_o1]
  simp [reorderInPlacePort,reorderO1Outputs,reorderO1First]

/-- On a present typed enable prefix, the actual in-place first scan's valid
node is the enable delayed by the complete source control latency. -/
theorem reorderInPlace_start_valid_value (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    reorderRunAt
      (reorderInPlacePort T
        (((reorderInPlaceStart map ml bl fl bramMap ins T)[5]!).getD #[]) 1) t =
      some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  rw [reorderInPlace_start_valid_o1_sample]
  exact reorderO1_valid_value map ml bl fl ins T ty x hx t ht

/-- On finite Boolean sync and enable prefixes, the actual in-place first
scan's sync node has the source enabled sync-delay composition, with genuine
pre-delay and post-delay clocks. -/
theorem reorderInPlace_start_sync_bool (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    reorderRunAt
      (reorderInPlacePort T
        (((reorderInPlaceStart map ml bl fl bramMap ins T)[13]!).getD #[]) 1) t =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+2) false s)
          (fun v => Reorder.HW.dly (ml+2) false s v ||
            Reorder.HW.dly (ml+2) false e v) u) t)) := by
  rw [reorderInPlace_start_sync_o1_sample]
  exact reorderO1_sync_bool map ml bl fl ins T s e hs he t ht

end Casper.Blocks
