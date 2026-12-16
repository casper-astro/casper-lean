/- The enabled sync-delay countdown agrees with the reorder HW marker recurrence. -/
import CasperLean.Blocks.ReorderRunSyncEnValue
import CasperLean.Reorder.HW.SyncOut

namespace Casper.Blocks
open Casper.HW Casper.Blocks.SyncEn

/-- The generated enabled counter and the HW model use the same delayed sync and
OR-gated enable. The equality is cycle-accurate, including reload during stalls. -/
theorem reorderSyncCount_hw {N ni : ℕ} {β : Type} [NeZero N]
    (c : Reorder.HW.Cfg N ni β) (Pd t : ℕ) :
    syncCountEn N (c.psd Pd) (fun u => c.psd Pd u || c.we0 Pd u) t =
      c.sdeCnt Pd t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [syncCountEn,Reorder.HW.Cfg.sdeCnt,ih]
    cases c.psd Pd t <;> simp [Bool.and_comm]

/-- The generated sync-delay's visible Boolean value is the HW marker before
its source post-delay register. -/
theorem reorderSyncOutput_hw {N ni : ℕ} {β : Type} [NeZero N]
    (c : Reorder.HW.Cfg N ni β) (Pd t : ℕ) :
    syncOutputEn N (c.psd Pd) (fun u => c.psd Pd u || c.we0 Pd u) t =
      decide (c.sdeCnt Pd t = 1) := by
  have hN : N ≠ 0 := NeZero.ne N
  simp [syncOutputEn,hN,reorderSyncCount_hw c Pd t]

end Casper.Blocks
