/- Size-two source reorder branches after an arbitrary earlier sync history. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSmallFrame
import CasperLean.Blocks.BiplexCplxUnscramblerDataPrefix
import CasperLean.Blocks.BiplexCplxUnscramblerReorderSyncHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Actual order-one first-reorder data including startup and arbitrary early
sync. The order-one RAM data path does not consume sync. -/
def bcuHistorySmallData (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ) : ℕ → ℕ :=
  (bcuReorderCfg p hn false ty (bcuReorderInputReset rst) (fun _=>true)
    (bcuBarrelBits p rst (fun _=>false) x y false)).o1Dout 0

/-- Real first-reorder sync including arbitrary earlier pulses. -/
def bcuHistorySmallSync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (rst : ℕ → Bool) : ℕ → Bool :=
  (bcuReorderCfg p hn false {w:=1,bool:=true} (bcuReorderInputReset rst)
    (fun _=>true) (fun _=>0)).o1SyncOut

private theorem smallDelayedBits (rst : ℕ → Bool) (t : ℕ) :
    delayed 1 0 (fun u => if rst u then 1 else 0) t =
      if bcuReorderInputReset rst t then 1 else 0 := by
  by_cases ht : 1≤t <;> simp [delayed,bcuReorderInputReset,ht]

private theorem smallDelayedReset (rst : ℕ → Bool) (marker T s : ℕ)
    (hr : ∀ u, marker ≤ u → u≤T → rst u=syncImpulse marker u)
    (hm : marker+1 ≤ s) (ht : s≤T) :
    bcuReorderInputReset rst s=syncImpulse (marker+1) s := by
  have h := hr (s-1) (by omega) (by omega)
  simp [bcuReorderInputReset,show 1 ≤ s by omega,h,syncImpulse,
    show (s-1=marker) ↔ s=marker+1 by omega]

/-- Actual first order-one child data are present with their real RAM stream
on every typed input prefix; no early reset or fit hypothesis is required. -/
theorem bcurReorder0_small_data_value (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hsz : p.FFTSize≤2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (t : ℕ) (ht : t≤T) :
    (bcurAt (bcurReorder p ins T false) T 2)[t]?.getD none=
      some ⟨ty,bcuHistorySmallData p hn ty rst x y t⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim bcuHistorySmallData
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorderO1_sem_data_hw p hn hsz 64 _ T t ty (bcuReorderInputReset rst)
    (fun _=>true) (bcuBarrelBits p rst (fun _=>false) x y false) _ _ ht
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst
  · intro s hst
    exact bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      rst (fun _=>false) x y hs (by simp [ha]) hx hy false s hst

/-- The actual first order-one reorder supplies a Boolean sync sample on
every cycle of the finite input prefix, including its early pulses. -/
theorem bcurReorder0_small_sync_value (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hsz : p.FFTSize≤2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t : ℕ) (rst : ℕ → Bool)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s))) (ht : t≤T) :
    (bcurAt (bcurReorder p ins T false) T 0)[t]?.getD none=
      some (syncTV (bcuHistorySmallSync p hn rst t)) := by
  have hsync : ∀ s≤T, (bcurAt (bcurBarrel0 p ins T) T 0)[s]?.getD none=
      some (syncTV (bcuReorderInputReset rst s)) := by
    intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if rst u then 1 else 0) (by simpa [syncTV] using hs) s hst
    rw [smallDelayedBits] at h
    simpa [syncTV] using h
  have hen : ∀ s≤T, (bcurAt (bcurEnableConst p ins T) T 0)[s]?.getD none=some (syncTV true) := by
    intro s hst
    simpa [he,syncTV] using bcurEnableConst_value p ins T s hst
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let childIns : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    bcurAt (bcurEnableConst p ins T) T 0,bcurAt (bcurBarrel0 p ins T) T 1]
  have h := bcuReorder_sem_sync_hw p false hn 64 childIns T (bcuReorderInputReset rst)
    (fun _=>true) (by simpa [childIns] using hsync) (by simpa [childIns] using hen) t ht
  simpa [ha,childIns,hsz,bcuHistorySmallSync] using h

/-- A genuine later reset erases earlier first-reorder sync counter state and
reappears after the source's order-one frame and full register latency. -/
theorem bcuHistorySmallSync_after (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hsz : p.FFTSize≤2) (rst : ℕ → Bool) (marker T t : ℕ)
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (hm : bcuReorderMarker p marker≤t) (ht : t≤T) :
    bcuHistorySmallSync p hn rst t=syncImpulse (bcuReorderMarker p marker) t := by
  let c := bcuReorderCfg p hn false {w:=1,bool:=true} (bcuReorderInputReset rst)
    (fun _=>true) (fun _=>0)
  have hsync : ∀ s, marker+1 ≤ s → s≤T → c.sync s=decide (s=marker+1) := by
    intro s hs hs'
    simpa [c,Reorder.HW.Cfg.sync,bcuReorderCfg,syncImpulse] using
      smallDelayedReset rst marker T s hr hs hs'
  have hena : ∀ s, marker+1 ≤ s → s≤T → c.en s=true := by intro s _ _; rfl
  have hdelay : c.o1P+(c.bl+c.fl)=bcuReorderValidDelay p false := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o1P,bcuReorderValidDelay,hsz]
    omega
  have hcut : (marker+1)+2^p.FFTSize+c.o1P+(c.bl+c.fl)≤t := by
    rw [show (marker+1)+2^p.FFTSize+c.o1P+(c.bl+c.fl)=
      marker+1+2^p.FFTSize+(c.o1P+(c.bl+c.fl)) by omega,hdelay]
    exact hm
  have h := reorderSyncOut_history c (marker+1) c.o1P (c.bl+c.fl) T t hsync hena hcut ht
  have htime : (marker+1)+2^p.FFTSize+c.o1P+(c.bl+c.fl)=bcuReorderMarker p marker := by
    unfold bcuReorderMarker
    rw [show (marker+1)+2^p.FFTSize+c.o1P+(c.bl+c.fl)=
      marker+1+2^p.FFTSize+(c.o1P+(c.bl+c.fl)) by omega,hdelay]
  rw [htime] at h
  simpa only [bcuHistorySmallSync,Reorder.HW.Cfg.o1SyncOut,syncImpulse,c] using h

/-- Actual order-one hardware data after one complete input frame, without
any restriction on the sync stream. -/
theorem bcuHistorySmallData_o1_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ) (marker frame : ℕ)
    (j : Fin (2^p.FFTSize)) :
    let data := bcuBarrelBits p rst (fun _ => false) x y false
    let c := bcuReorderCfg p hn false ty (bcuReorderInputReset rst) (fun _ => true) data
    c.o1Dout 0 ((marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+c.o1D)=
      data ((marker+1)+1+frame*2^p.FFTSize+j.val) := by
  let data := bcuBarrelBits p rst (fun _ => false) x y false
  let c := bcuReorderCfg p hn false ty (syncImpulse (marker+1)) (fun _ => true) data
  let c1 := bcuReorderCfg p hn false ty (bcuReorderInputReset rst) (fun _ => true) data
  have hwe : c1.o1We = c.o1We := rfl
  have hdin : c1.o1Din 0 = c.o1Din 0 := rfl
  have hctr : c1.o1Ctr = c.o1Ctr := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Reorder.HW.Cfg.o1Ctr,hwe,ih]
  have hout : c1.o1Dout 0=c.o1Dout 0 := by
    simp only [Reorder.HW.Cfg.o1Dout,hctr,hwe,hdin]
    rfl
  have h := reorderImpulse_o1_frame c (marker+1) (fun t _ => data t) rfl (fun _ _ => 0) frame j
  change c1.o1Dout 0 ((marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+c1.o1D)=_
  rw [hout]
  exact h.2 0

/-- The source first-reorder O1 stream carries its recovered first-barrel
frame after the late reset. -/
theorem bcuHistorySmallData_frame (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hsz : p.FFTSize≤2) (ha : p.async=false)
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ) (marker T frame : ℕ)
    (j : Fin (2^p.FFTSize))
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (ht : bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val≤T) :
    bcuHistorySmallData p hn ty rst x y (bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y) j.val false := by
  let data := bcuBarrelBits p rst (fun _=>false) x y false
  let c := bcuReorderCfg p hn false ty (bcuReorderInputReset rst) (fun _=>true) data
  have hlat : c.o1D=bcuReorderValidDelay p false := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o1D,Reorder.HW.Cfg.o1P,bcuReorderValidDelay,hsz]
    omega
  have htime : bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val=
      (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+c.o1D := by
    rw [hlat]
    simp only [bcuReorderMarker,Nat.add_mul,Nat.one_mul]
    omega
  change c.o1Dout 0 _=_
  rw [htime]
  have h := bcuHistorySmallData_o1_frame p hn ty rst x y marker frame j
  change c.o1Dout 0 _=data ((marker+1)+1+frame*2^p.FFTSize+j.val) at h
  rw [h]
  have hbound : (marker+1)+1+frame*2^p.FFTSize+j.val≤T := by
    have h' := ht
    simp only [bcuReorderMarker] at h'
    omega
  change bcuBarrelBits p rst (fun _=>false) x y false _=_
  rw [bcuBarrelBits_history p rst (fun _=>false) x y false marker T _ hr (by omega) hbound]
  simpa only [show marker+1+1=marker+2 by omega] using
    bcuBarrelBits_frame p hn ha marker frame j.val j.isLt x y false

end Casper.Blocks
