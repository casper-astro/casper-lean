/- Actual final-barrel phase relative to the source reorder marker. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSyncValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The first actual reorder drives the second phase counter's reset. -/
def bcuReorderMarker (p : BiplexCplxUnscramblerP) (t0 : ℕ) : ℕ :=
  t0+1+2^p.FFTSize+bcuReorderValidDelay p false

/-- One cycle to reset the phase and one final barrel register after the marker. -/
def bcuOutputFrameStart (p : BiplexCplxUnscramblerP) (t0 : ℕ) : ℕ :=
  bcuReorderMarker p t0+2

/-- Exact second-counter value at every clock, derived only from physical
input sync and the effective source enable Constant. -/
theorem bcurCounter1_impulse_value (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 : ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurCounter1 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p (syncImpulse (bcuReorderMarker p t0)) (fun _ => false) t⟩ := by
  rw [bcurAt_sample]
  apply bcuCounter_run_value p ins T _ _ {w:=1,bool:=true} {w:=1,bool:=true}
    (syncImpulse (bcuReorderMarker p t0)) (fun _ => false) _ (by simp [ha]) t ht
  intro s hst
  exact bcurReorder_sync_impulse p false hn ha he ins T t0 hs s hst

/-- Actual comparator/convert output feeding the final barrel, with no data
prefix assumption. The source phase counter is sampled before its transition. -/
theorem bcurSelector1_impulse_value (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 : ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)))
      T 0)[t]?.getD none=
      some ⟨{w:=1},bcuSelect p (syncImpulse (bcuReorderMarker p t0)) (fun _ => false) t⟩ := by
  have h := bcurConv_value ins T _ (fun s => decide
    (2^(p.FFTSize-1) ≤ bcuPhase p (syncImpulse (bcuReorderMarker p t0)) (fun _ => false) s))
    (fun s hst => bcurRel_value ins T _ _ _ _ _
      (fun u hu => bcurConstant_value p hn ins T u hu)
      (fun u hu => bcurCounter1_impulse_value p hn ha he ins T t0 hs u hu) s hst) t ht
  simpa [bcuSelect] using h

/-- The real final selector follows the half-frame bit at every subsequent
frame, at the clock immediately preceding its registered output. -/
theorem bcurSelector1_frame (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 frame j : ℕ) (hj : j<2^p.FFTSize)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (ht : bcuReorderMarker p t0+1+frame*2^p.FFTSize+j ≤ T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)))
      T 0)[bcuReorderMarker p t0+1+frame*2^p.FFTSize+j]?.getD none=
      some ⟨{w:=1},j/2^(p.FFTSize-1)⟩ := by
  rw [bcurSelector1_impulse_value p hn ha he ins T t0 hs _ ht]
  rw [show bcuReorderMarker p t0+1+frame*2^p.FFTSize+j=
    bcuReorderMarker p t0+1+(frame*2^p.FFTSize+j) by omega,
    bcuSelect_impulse_after p hn ha]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj]

/-- With actual child data prefixes, the physical output uses the exact
source marker and final barrel register; sync and control are already derived. -/
theorem biplexCplxUnscrambler_sem_data_frame (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame j : ℕ) (hj : j<2^p.FFTSize)
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 2)[s]?.getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (bcurAt (bcurReorder p ins T true) T 2)[s]?.getD none=some ⟨ty,y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*2^p.FFTSize+j ≤ T) :
    let t := bcuReorderMarker p t0+1+frame*2^p.FFTSize+j
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*2^p.FFTSize+j]?)).getD none=
      some ⟨ty,if j/2^(p.FFTSize-1)=0 then (if q then y t else x t)
        else (if q then x t else y t)⟩ := by
  have H : BcuReorderPrefix p ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      (syncImpulse (bcuReorderMarker p t0)) (fun _ => false) (fun _ => false) x y :=
    {sync:=fun s hst => bcurReorder_sync_impulse p false hn ha he ins T t0 hs s hst,
     enable0:=by simp [ha],enable1:=by simp [ha],left:=hx,right:=hy}
  rw [biplexCplxUnscrambler_sem_data_value p hn fuel ins T _ _ _ _ _ _ x y H q _ ht]
  dsimp only
  simp only [bcuBarrelBits,delayed,bcuOutputFrameStart,show
    1 ≤ bcuReorderMarker p t0+2+frame*2^p.FFTSize+j by omega,↓reduceIte,
    show bcuReorderMarker p t0+2+frame*2^p.FFTSize+j-1=
      bcuReorderMarker p t0+1+(frame*2^p.FFTSize+j) by omega,
    bcuSelect_impulse_after p hn ha]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.add_assoc]

end Casper.Blocks
