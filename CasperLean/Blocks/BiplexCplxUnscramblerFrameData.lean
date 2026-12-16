/- Timed source-barrel and reorder-frame algebra. Physical O2 execution is
supplied separately; the HW buffer retains its actual initial RAM words. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFrameControl
import CasperLean.FFT.BiplexUnscramble

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.FFT

/-- The input frame indexed after the original source marker. -/
def bcuInputFrame (p : BiplexCplxUnscramblerP) (t0 frame : ℕ)
    (x y : ℕ → ℕ) (index port : ℕ) : ℕ :=
  if port=0 then x (t0+1+frame*2^p.FFTSize+index)
  else y (t0+1+frame*2^p.FFTSize+index)

/-- The first source barrel implements the pure first-switch map at exactly
one register after its input frame sample. -/
theorem bcuBarrelBits_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (t0 frame j : ℕ) (hj : j<2^p.FFTSize)
    (x y : ℕ → ℕ) (q : Bool) :
    bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y q
      (t0+2+frame*2^p.FFTSize+j)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p t0 frame x y) j q := by
  have hpow : 2^p.FFTSize=2^(p.FFTSize-1)*2 := by
    calc
      2^p.FFTSize=2^((p.FFTSize-1)+1) := by congr 1; omega
      _=2^(p.FFTSize-1)*2 := pow_succ _ _
  have hhalf : j/2^(p.FFTSize-1)<2 := Nat.div_lt_of_lt_mul (by simpa [hpow] using hj)
  simp only [bcuBarrelBits,delayed,show 1 ≤ t0+2+frame*2^p.FFTSize+j by omega,
    ↓reduceIte,show t0+2+frame*2^p.FFTSize+j-1=t0+1+(frame*2^p.FFTSize+j) by omega,
    bcuSelect_impulse_after p hn ha]
  have hmod : (frame*2^p.FFTSize+j)%2^p.FFTSize=j := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  rw [hmod]
  cases q <;> simp [biplexUnscrambleFirst,bcuInputFrame,Nat.mod_eq_of_lt hhalf,Nat.add_assoc]

/-- Exact canonical order-two HW output for the actual first-barrel data.
This definition does not by itself assert source runner refinement. -/
def bcuFrameReorder (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (second : Bool) (ty : Ty) (t0 : ℕ) (x y : ℕ → ℕ) : ℕ → ℕ :=
  (bcuReorderCfg p hn second ty (syncImpulse (t0+1)) (fun _ => true)
    (bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y second)).o2Dout 0

/-- After one complete frame, the canonical source HW buffer gives exactly
the first-barrel sample selected by its actual source map. Equal child timing
is derived on FFTSize at least three; no initial-RAM assumption is made. -/
theorem bcuFrameReorder_frame (p : BiplexCplxUnscramblerP) (hn : 3 ≤ p.FFTSize)
    (ha : p.async=false) (second : Bool) (ty : Ty) (t0 frame : ℕ)
    (j : Fin (2^p.FFTSize)) (x y : ℕ → ℕ) :
    bcuFrameReorder p (by omega) second ty t0 x y
      (bcuReorderMarker p t0+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p t0 frame x y)
        (biplexReorderIndex (p.FFTSize-1) second j.val) second := by
  let data := bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y second
  let c := bcuReorderCfg p (by omega) second ty (syncImpulse (t0+1)) (fun _ => true) data
  have hlat : c.o2D=bcuReorderValidDelay p false := by
    rw [bcuReorderValidDelay_large p hn]
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o2D,Reorder.HW.Cfg.o2P]
  have htime : bcuReorderMarker p t0+1+frame*2^p.FFTSize+j.val=
      (t0+1)+1+((frame+1)*2^p.FFTSize+j.val)+c.o2D := by
    rw [hlat]
    simp only [bcuReorderMarker,Nat.add_mul,Nat.one_mul]
    omega
  change c.o2Dout 0 _=_
  rw [htime]
  have h := bcuReorderCfg_o2_frame p (by omega) second ty (t0+1) data frame j
  change c.o2Dout 0 ((t0+1)+1+((frame+1)*2^p.FFTSize+j.val)+c.o2D)=
    data ((t0+1)+1+frame*2^p.FFTSize+biplexReorderIndex (p.FFTSize-1) second j.val) at h
  rw [h]
  have hi : biplexReorderIndex (p.FFTSize-1) second j.val<2^p.FFTSize := by
    simpa [show p.FFTSize-1+1=p.FFTSize by omega] using
      biplexReorderIndex_lt (p.FFTSize-1) second j.val
  simpa only [data,show t0+1+1=t0+2 by omega] using
    bcuBarrelBits_frame p (by omega) ha t0 frame _ hi x y second

/-- Once both actual child runners refine their canonical HW data streams,
the real final barrel yields the source two-map permutation at its exact clock.
The refinement hypotheses concern all actual child samples, including startup. -/
theorem biplexCplxUnscrambler_sem_frame_of_reorder (p : BiplexCplxUnscramblerP)
    (hn : 3 ≤ p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 2)[s]?.getD none=
      some ⟨ty,bcuFrameReorder p (by omega) false ty t0 x y s⟩)
    (hy : ∀ s ≤ T, (bcurAt (bcurReorder p ins T true) T 2)[s]?.getD none=
      some ⟨ty,bcuFrameReorder p (by omega) true ty t0 x y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,biplexUnscramblePure (p.FFTSize-1) (bcuInputFrame p t0 frame x y) j.val q⟩ := by
  rw [biplexCplxUnscrambler_sem_data_frame p (by omega) ha he fuel ins T t0 frame j.val j.isLt
    ty (bcuFrameReorder p (by omega) false ty t0 x y)
    (bcuFrameReorder p (by omega) true ty t0 x y) hs hx hy q ht]
  rw [bcuFrameReorder_frame p hn ha false ty t0 frame j x y,
    bcuFrameReorder_frame p hn ha true ty t0 frame j x y]
  have hj : j.val<2^((p.FFTSize-1)+1) := by
    simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt
  have hhalf : j.val/2^(p.FFTSize-1)<2 :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hj)
  simp only [biplexUnscramblePure,Nat.mod_eq_of_lt hhalf]

/-- Exact physical output's source index, after deriving the source map and
barrel cancellations. Only child HW refinement remains to be supplied. -/
theorem biplexCplxUnscrambler_sem_index_of_reorder (p : BiplexCplxUnscramblerP)
    (hn : 3 ≤ p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 2)[s]?.getD none=
      some ⟨ty,bcuFrameReorder p (by omega) false ty t0 x y s⟩)
    (hy : ∀ s ≤ T, (bcurAt (bcurReorder p ins T true) T 2)[s]?.getD none=
      some ⟨ty,bcuFrameReorder p (by omega) true ty t0 x y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,bcuInputFrame p t0 frame x y
        (2^(p.FFTSize-1)*(if q then 1 else 0)+reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
        (j.val/2^(p.FFTSize-1))⟩ := by
  rw [biplexCplxUnscrambler_sem_frame_of_reorder p hn ha he fuel ins T t0 frame j ty x y hs hx hy q ht,
    biplexUnscramblePure_index (p.FFTSize-1) _ j.val
      (by simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt)]

end Casper.Blocks
