/- Actual order-two reorder data after a later source reset. -/
import CasperLean.Blocks.ReorderLateState
import CasperLean.Blocks.BiplexCplxUnscramblerOrder2Values
import CasperLean.Blocks.BiplexCplxUnscramblerBarrelHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- A real source-selected order-two child emits each previous-frame input in
its source map order after a genuine reset and one complete enabled frame.
The input prefix may have arbitrary reset pulses and data before the marker. -/
theorem bcuReorderO2_sem_frame_history (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize≤2))
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) (ty : Ty)
    (rst : ℕ → Bool) (data : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV true))
    (hd : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,data s⟩)
    (marker : ℕ) (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (frame : ℕ) (j : Fin (2^p.FFTSize))
    (ht : marker+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second≤T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p second)) ins T)[2]?.bind
      (·[marker+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second]?)).getD none=
      some ⟨ty,data (marker+1+frame*2^p.FFTSize+
        biplexReorderIndex (p.FFTSize-1) second j.val)⟩ := by
  let c := bcuReorderCfg p hn second ty rst (fun _ => true) data
  have hN : 2 ≤ 2^p.FFTSize :=
    le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hlat : c.o2D=bcuReorderValidDelay p second := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o2D,Reorder.HW.Cfg.o2P,
      bcuReorderValidDelay,ho]
  have hm : marker≤T := by omega
  have hr0 : c.sync marker=true := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.sync,hr marker (by omega) hm,syncImpulse]
  have hr1 : ∀ u, marker<u → u≤T → c.sync u=false := by
    intro u hu hut
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.sync,hr u (by omega) hut,
      syncImpulse,show u≠marker by omega]
  have h := reorderO2_history_frame c hN (bcuPermutation p hn second) rfl
    (bcuPermutation_mul_self p hn second) rfl marker T hr0 hr1
    (by intro u _ _; rfl) frame j (by omega)
  rw [hlat] at h
  rw [bcuReorderO2_sem_data_hw p second hn ho fuel ins T ty rst (fun _ => true)
    data hs he hd _ ht]
  congr 1
  simpa [c,bcuReorderCfg,Reorder.HW.Cfg.din] using h.2 0

/-- Boolean reset after the first barrel's actual register. -/
def bcuReorderInputReset (rst : ℕ → Bool) (t : ℕ) : Bool :=
  if 1 ≤ t then rst (t-1) else false

private theorem bcuReorderInputReset_history (rst : ℕ → Bool) (marker T : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (u : ℕ) (hu : marker+1 ≤ u) (hut : u≤T) :
    bcuReorderInputReset rst u=syncImpulse (marker+1) u := by
  have hh := hr (u-1) (by omega) (by omega)
  simp [bcuReorderInputReset,show 1≤u by omega,hh,syncImpulse,
    show (u-1=marker) ↔ (u=marker+1) by omega]

private theorem bcuReorderInputReset_bits (rst : ℕ → Bool) (t : ℕ) :
    delayed 1 0 (fun u => if rst u then 1 else 0) t =
      if bcuReorderInputReset rst t then 1 else 0 := by
  by_cases ht : 1≤t <;> simp [delayed,bcuReorderInputReset,ht]

/-- The actual nested order-two child emits the correct first-barrel sample
from a complete post-reset input frame, with no restrictions on earlier
reset pulses or data. The source's actual small-size order-one branch is
intentionally excluded by `ho`. -/
theorem bcurReorder_o2_frame_raw_history (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize≤2))
    (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (marker : ℕ) (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (frame : ℕ) (j : Fin (2^p.FFTSize))
    (ht : (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second≤T) :
    (bcurAt (bcurReorder p ins T second) T 2)[(marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second]?.getD none=
      some ⟨ty,bcuBarrelBits p rst (fun _=>false) x y second
        ((marker+1)+1+frame*2^p.FFTSize+
          biplexReorderIndex (p.FFTSize-1) second j.val)⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorderO2_sem_frame_history p second hn ho 64 _ T ty
    (bcuReorderInputReset rst) (bcuBarrelBits p rst (fun _=>false) x y second)
    _ _ _ (marker+1) (bcuReorderInputReset_history rst marker T hr) frame j ht
  · intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if rst u then 1 else 0) (by simpa [syncTV] using hs) s hst
    rw [bcuReorderInputReset_bits] at h
    simpa [syncTV] using h
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst
  · intro s hst
    exact bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      rst (fun _=>false) x y hs (by simp [ha]) hx hy second s hst

/-- Both order-two source maps return the exact first-barrel permutation of
any complete post-marker frame. Earlier reset and data histories need not
match the isolated reference. -/
theorem bcurReorder_o2_frame_history (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize≤2))
    (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (marker : ℕ) (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (frame : ℕ) (j : Fin (2^p.FFTSize))
    (ht : (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second≤T) :
    (bcurAt (bcurReorder p ins T second) T 2)[(marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second]?.getD none=
      some ⟨ty,biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y)
        (biplexReorderIndex (p.FFTSize-1) second j.val) second⟩ := by
  rw [bcurReorder_o2_frame_raw_history p second hn ho ha he ins T ty rst x y hs hx hy
    marker hr frame j ht]
  have hi : biplexReorderIndex (p.FFTSize-1) second j.val<2^p.FFTSize := by
    simpa [show p.FFTSize-1+1=p.FFTSize by omega] using
      biplexReorderIndex_lt (p.FFTSize-1) second j.val
  rw [bcuBarrelBits_history p rst (fun _=>false) x y second marker T _ hr
    (by omega) (by
      have hh := ht
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega)]
  simpa [show marker+1+1=marker+2 by omega] using
    congrArg (fun z => some (⟨ty,z⟩ : TV))
      (bcuBarrelBits_frame p hn ha marker frame _ hi x y second)

end Casper.Blocks
