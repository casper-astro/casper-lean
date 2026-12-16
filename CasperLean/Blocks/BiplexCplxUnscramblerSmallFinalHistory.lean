/- Exact model-size-two physical data after an arbitrary earlier sync history. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSmallHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- At the first branch's output clock the real O2 branch leads by one
sample; the last position therefore takes data from the following frame. -/
theorem bcuHistorySmallO2_frame (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (ht : bcuReorderMarker p marker+1+frame*4+j.val≤T) :
    let n := frame*4+j.val+1
    bcuHistoryReorderData p (by omega) true ty rst x y
      (bcuReorderMarker p marker+1+frame*4+j.val)=
      biplexUnscrambleFirst 1 (bcuInputFrame p marker (n/4) x y)
        (biplexReorderIndex 1 true (n%4)) true := by
  let n := frame*4+j.val+1
  let j' : Fin (2^p.FFTSize) := ⟨n%4,by simp [hsz,Nat.mod_lt _ (by decide : 0<4)]⟩
  have hlat : bcuReorderValidDelay p false=bcuReorderValidDelay p true+1 :=
    bcuReorderValidDelay_small p (by omega)
  have hdiv : n/4*4+n%4=n := by omega
  have htime : bcuReorderMarker p marker+1+frame*4+j.val=
      (marker+1)+1+((n/4+1)*2^p.FFTSize+j'.val)+bcuReorderValidDelay p true := by
    simp only [bcuReorderMarker,hsz,pow_succ,pow_zero,j',Nat.add_mul,Nat.one_mul,hlat]
    dsimp [n] at hdiv
    omega
  have hv := bcurReorder_o2_data_prefix p true (by omega) (by simp) ha he ins T ty rst x y hs hx hy _ ht
  rw [htime] at hv
  have hf := bcurReorder_o2_frame_history p true (by omega) (by simp) ha he ins T ty rst x y hs hx hy
    marker hr (n/4) j' (by simpa [←htime] using ht)
  have heq := congrArg TV.bits (Option.some.inj (hv.symm.trans hf))
  dsimp only at heq ⊢
  rw [htime]
  simpa [hsz,j'] using heq

/-- The actual size-two generated model retains the one-sample skew between
its O1 and O2 paths after a later marker. This is a model-domain result, not a
claim about an unobserved original-toolchain execution. -/
theorem biplexCplxUnscrambler_sem_small_frame_history (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (q : Bool) (ht : bcuOutputFrameStart p marker+frame*4+j.val≤T) :
    let n := frame*4+j.val+1
    let a := biplexUnscrambleFirst 1 (bcuInputFrame p marker frame x y) j.val false
    let b := biplexUnscrambleFirst 1 (bcuInputFrame p marker (n/4) x y)
      (biplexReorderIndex 1 true (n%4)) true
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p marker+frame*4+j.val]?)).getD none=
      some ⟨ty,if j.val/2=0 then (if q then b else a) else (if q then a else b)⟩ := by
  let r := bcuHistorySmallSync p (by omega) rst
  let a := bcuHistorySmallData p (by omega) ty rst x y
  let b := bcuHistoryReorderData p (by omega) true ty rst x y
  have H : BcuReorderPrefix p ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      r (fun _=>false) (fun _=>false) a b := by
    refine {sync:=?_,enable0:=by simp [ha],enable1:=by simp [ha],left:=?_,right:=?_}
    · intro s hs'
      simpa [r,syncTV] using bcurReorder0_small_sync_value p (by omega) (by omega) ha he ins T s rst hs hs'
    · intro s hs'
      exact bcurReorder0_small_data_value p (by omega) (by omega) ha he ins T ty rst x y hs hx hy s hs'
    · intro s hs'
      exact bcurReorder_o2_data_prefix p true (by omega) (by simp) ha he ins T ty rst x y hs hx hy s hs'
  have hr1 : ∀ s, bcuReorderMarker p marker ≤ s → s≤T →
      r s=syncImpulse (bcuReorderMarker p marker) s := by
    intro s hm hst
    exact bcuHistorySmallSync_after p (by omega) (by omega) rst marker T s hr hm hst
  let t := bcuOutputFrameStart p marker+frame*4+j.val
  rw [biplexCplxUnscrambler_sem_data_value p (by omega) fuel ins T _ _ _ r
    (fun _=>false) (fun _=>false) a b H q t ht]
  rw [bcuBarrelBits_history p r (fun _=>false) a b q (bcuReorderMarker p marker) T t hr1
    (by dsimp [t,bcuOutputFrameStart]; omega) ht]
  have hprev : t-1=bcuReorderMarker p marker+1+frame*4+j.val := by
    simp only [t,bcuOutputFrameStart]
    omega
  have hprevT : bcuReorderMarker p marker+1+frame*4+j.val≤T := by omega
  have ha' := bcuHistorySmallData_frame p (by omega) (by omega) ha ty rst x y marker T frame j hr
    (by simpa [hsz] using hprevT)
  have hb' := bcuHistorySmallO2_frame p hsz ha he ins T ty rst x y hs hx hy marker frame j hr hprevT
  have hmod : (frame*2^p.FFTSize+j.val)%2^p.FFTSize=j.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have heq : bcuReorderMarker p marker+1+frame*4+j.val=
      bcuReorderMarker p marker+1+(frame*2^p.FFTSize+j.val) := by simp [hsz,Nat.add_assoc]
  simp only [bcuBarrelBits,delayed,show 1≤t by dsimp [t,bcuOutputFrameStart]; omega,↓reduceIte,
    hprev,heq,bcuSelect_impulse_after p (by omega) ha,hsz,Nat.reducePow,Nat.reduceSub]
  simp only [hsz,Nat.reducePow,Nat.reduceSub] at hmod heq ha' hb'
  rw [hmod,←heq]
  dsimp only [a,b] at *
  rw [ha',hb']

/-- A concrete physical bin in the source model observes the next input
sample at size two, even if any number of earlier sync pulses occurred. -/
theorem biplexCplxUnscrambler_sem_small_bin0_history (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker : ℕ) (ty : Ty)
    (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (ht : bcuOutputFrameStart p marker≤T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[1]?.bind
      (·[bcuOutputFrameStart p marker]?)).getD none=some ⟨ty,x (marker+4)⟩ := by
  let j : Fin (2^p.FFTSize) := ⟨0,pow_pos (by decide) _⟩
  have h := biplexCplxUnscrambler_sem_small_frame_history p hsz ha he fuel ins T marker 0 j ty rst x y
    hs hx hy hr true (by simpa [j] using ht)
  simpa [j,bcuInputFrame,biplexUnscrambleFirst,biplexReorderIndex,biplexOutputBin,
    reverseBits,hsz] using h

end Casper.Blocks
