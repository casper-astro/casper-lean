/- Real final unscrambler ports recover after an arbitrary earlier history. -/
import CasperLean.Blocks.BiplexCplxUnscramblerDataFrameHistory
import CasperLean.Blocks.BiplexCplxUnscramblerReorderSyncHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Both real reorder data streams and the first reorder's real sync supply
a complete typed prefix, including their unconstrained startup samples. -/
theorem bcuHistoryReorderPrefix (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) :
    BcuReorderPrefix p ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      (bcurReorder0Sync p (by omega) rst) (fun _=>false) (fun _=>false)
      (bcuHistoryReorderData p (by omega) false ty rst x y)
      (bcuHistoryReorderData p (by omega) true ty rst x y) := by
  refine {sync:=?_,enable0:=by simp [ha],enable1:=by simp [ha],left:=?_,right:=?_}
  · intro s hs'
    simpa [syncTV] using bcurReorder0_sync_value p hn ha he ins T s rst hs hs'
  · intro s hs'
    exact bcurReorder_o2_data_prefix p false (by omega) (by omega) ha he ins T ty rst x y hs hx hy s hs'
  · intro s hs'
    exact bcurReorder_o2_data_prefix p true (by omega) (by simp) ha he ins T ty rst x y hs hx hy s hs'

/-- The real final barrel and both actual reorder children implement the
source two-map permutation on every complete frame after a genuine marker.
Earlier reset pulses, data and RAM contents are unrestricted. -/
theorem biplexCplxUnscrambler_sem_frame_history (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (q : Bool) (ht : bcuOutputFrameStart p marker+frame*2^p.FFTSize+j.val≤T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p marker+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,biplexUnscramblePure (p.FFTSize-1) (bcuInputFrame p marker frame x y) j.val q⟩ := by
  let r := bcurReorder0Sync p (by omega) rst
  let a := bcuHistoryReorderData p (by omega) false ty rst x y
  let b := bcuHistoryReorderData p (by omega) true ty rst x y
  have H : BcuReorderPrefix p ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      r (fun _=>false) (fun _=>false) a b :=
    bcuHistoryReorderPrefix p hn ha he ins T ty rst x y hs hx hy
  have hr1 : ∀ s, bcuReorderMarker p marker ≤ s → s ≤ T →
      r s=syncImpulse (bcuReorderMarker p marker) s := by
    intro s hm hst
    simpa [r,bcuReorderMarker] using
      bcurReorder0Sync_history p hn ha he ins T marker s rst hs hr hm hst
  let t := bcuOutputFrameStart p marker+frame*2^p.FFTSize+j.val
  rw [biplexCplxUnscrambler_sem_data_value p (by omega) fuel ins T _ _ _ r
    (fun _=>false) (fun _=>false) a b H q t ht]
  rw [bcuBarrelBits_history p r (fun _=>false) a b q (bcuReorderMarker p marker) T t hr1
    (by dsimp [t,bcuOutputFrameStart]; omega) ht]
  have hprev : t-1=bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val := by
    simp only [t,bcuOutputFrameStart]
    omega
  have ha' := bcuHistoryReorderData_frame p false hn ha he ins T ty rst x y hs hx hy
    marker hr frame j (by simpa [←hprev] using (show t-1≤T by omega))
  have hb' := bcuHistoryReorderData_frame p true hn ha he ins T ty rst x y hs hx hy
    marker hr frame j (by simpa [←hprev] using (show t-1≤T by omega))
  have hj : j.val<2^((p.FFTSize-1)+1) := by
    simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt
  have hhalf : j.val/2^(p.FFTSize-1)<2 :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hj)
  have hmod : (frame*2^p.FFTSize+j.val)%2^p.FFTSize=j.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [bcuBarrelBits,delayed,show 1≤t by dsimp [t,bcuOutputFrameStart]; omega,↓reduceIte,
    hprev,show bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val=
      bcuReorderMarker p marker+1+(frame*2^p.FFTSize+j.val) by omega,
    bcuSelect_impulse_after p (by omega) ha]
  rw [hmod]
  dsimp only [a,b] at *
  rw [show bcuReorderMarker p marker+1+(frame*2^p.FFTSize+j.val)=
    bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val by omega]
  rw [ha',hb']
  simp only [biplexUnscramblePure,Nat.mod_eq_of_lt hhalf]

/-- Exact natural-bin source index on the actual physical unscrambler ports.
This includes both real reorder children and the real final barrel. -/
theorem biplexCplxUnscrambler_sem_index_history (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (q : Bool) (ht : bcuOutputFrameStart p marker+frame*2^p.FFTSize+j.val≤T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p marker+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,bcuInputFrame p marker frame x y
        (2^(p.FFTSize-1)*(if q then 1 else 0)+reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
        (j.val/2^(p.FFTSize-1))⟩ := by
  rw [biplexCplxUnscrambler_sem_frame_history p hn ha he fuel ins T marker frame j ty rst x y
      hs hx hy hr q ht,
    biplexUnscramblePure_index (p.FFTSize-1) _ j.val
      (by simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt)]

/-- The genuine late marker is emitted at the actual physical sync port;
earlier output sync pulses are deliberately unrestricted. -/
theorem biplexCplxUnscrambler_sem_sync_history (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker : ℕ)
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (t : ℕ) (hm : bcuReorderMarker p marker+1≤t) (ht : t≤T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (bcuReorderMarker p marker+1) t)) := by
  let r := bcurReorder0Sync p (by omega) rst
  let a := bcuHistoryReorderData p (by omega) false ty rst x y
  let b := bcuHistoryReorderData p (by omega) true ty rst x y
  have H : BcuReorderPrefix p ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      r (fun _=>false) (fun _=>false) a b :=
    bcuHistoryReorderPrefix p hn ha he ins T ty rst x y hs hx hy
  rw [biplexCplxUnscrambler_sem_sync_value p (by omega) fuel ins T _ _ _ r
    (fun _=>false) (fun _=>false) a b H t ht]
  have hr1 := bcurReorder0Sync_history p hn ha he ins T marker (t-1) rst hs hr
    (by simpa [bcuReorderMarker] using (show bcuReorderMarker p marker≤t-1 by omega)) (by omega)
  change r (t-1)=syncImpulse (bcuReorderMarker p marker) (t-1) at hr1
  have heq : (t-1=bcuReorderMarker p marker) ↔ (t=bcuReorderMarker p marker+1) := by omega
  simp [delayed,show 1≤t by omega,hr1,syncTV,syncImpulse,heq]

end Casper.Blocks
