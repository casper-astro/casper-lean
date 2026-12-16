/- Generated reorder sync ports refine the HW marker for both source branches. -/
import CasperLean.Blocks.ReorderRunSyncOuterHW
import CasperLean.Reorder.HW.Marker

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

/-- The order-one source graph's physical sync port equals the HW marker,
including its longer pre-delay, finite-prefix startup, and enable stalls. -/
theorem reorderSyncO1_sync_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 1)
    (hrep : c.rep=0) (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (c.en u)))
    (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map c.ml c.bl c.fl bramMap)) ins T)[0]?).bind
      (·[t]?)).getD none = some (syncTV (c.o1SyncOut t)) := by
  rw [reorderSyncO1_sem map c.ml c.bl c.fl bramMap hN hpow horder]
  change ((reorderO1Outputs map c.ml c.bl c.fl ins T)[0]!)[t]?.getD none = _
  rw [reorderO1_sync_bool map c.ml c.bl c.fl ins T c.sync c.en hs he t ht]
  have hP : c.o1P=c.ml+2 := by simp [Reorder.HW.Cfg.o1P,hrep]; omega
  have hfun : (fun u => syncOutputEn N (Reorder.HW.dly (c.ml+2) false c.sync)
      (fun v => Reorder.HW.dly (c.ml+2) false c.sync v ||
        Reorder.HW.dly (c.ml+2) false c.en v) u) =
      (fun u => decide (c.sdeCnt (c.ml+2) u = 1)) := by
    funext u
    simpa [Reorder.HW.Cfg.psd,Reorder.HW.Cfg.we0] using
      reorderSyncOutput_hw c (c.ml+2) u
  simp [hLen,hfun,Reorder.HW.Cfg.o1SyncOut,Reorder.HW.Cfg.syncOut,hP]

/-- The order-two source graph's physical sync port equals the HW marker with
one fewer pre-delay cycle. -/
theorem reorderSyncO2_sync_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 2)
    (hrep : c.rep=0) (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (c.en u)))
    (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map c.ml c.bl c.fl bramMap)) ins T)[0]?).bind
      (·[t]?)).getD none = some (syncTV (c.o2SyncOut t)) := by
  rw [reorderSyncO2_sem map c.ml c.bl c.fl bramMap hN hpow horder]
  change ((reorderO2Outputs map c.ml c.bl c.fl bramMap ins T)[0]!)[t]?.getD none = _
  rw [reorderO2_sync_bool map c.ml c.bl c.fl bramMap ins T c.sync c.en hs he t ht]
  have hP : c.o2P=c.ml+1 := by simp [Reorder.HW.Cfg.o2P,hrep]
  have hfun : (fun u => syncOutputEn N (Reorder.HW.dly (c.ml+1) false c.sync)
      (fun v => Reorder.HW.dly (c.ml+1) false c.sync v ||
        Reorder.HW.dly (c.ml+1) false c.en v) u) =
      (fun u => decide (c.sdeCnt (c.ml+1) u = 1)) := by
    funext u
    simpa [Reorder.HW.Cfg.psd,Reorder.HW.Cfg.we0] using
      reorderSyncOutput_hw c (c.ml+1) u
  simp [hLen,hfun,Reorder.HW.Cfg.o2SyncOut,Reorder.HW.Cfg.syncOut,hP]

end Casper.Blocks
