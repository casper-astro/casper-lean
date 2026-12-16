/- The two generated reorder branches have different latencies at FFTSize=2.
The exact mixed-frame formula below is for the source model and actual runners. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSmallChild
import CasperLean.Blocks.BiplexCplxUnscramblerOrder2Values

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.FFT

/-- Canonical first-reorder stream, with the source's real first-barrel data. -/
def bcuSmallO1Stream (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ty : Ty) (t0 : ℕ) (x y : ℕ → ℕ) : ℕ → ℕ :=
  (bcuReorderCfg p hn false ty (syncImpulse (t0+1)) (fun _ => true)
    (bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y false)).o1Dout 0

/-- At the first branch's frame clock, its order-one buffer retains the
corresponding first-barrel input index. -/
theorem bcuSmallO1_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (hsz : p.FFTSize≤2) (ha : p.async=false) (ty : Ty) (t0 frame : ℕ)
    (j : Fin (2^p.FFTSize)) (x y : ℕ → ℕ) :
    bcuSmallO1Stream p hn ty t0 x y
      (bcuReorderMarker p t0+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p t0 frame x y) j.val false := by
  let data := bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y false
  let c := bcuReorderCfg p hn false ty (syncImpulse (t0+1)) (fun _ => true) data
  have hlat : c.o1D=bcuReorderValidDelay p false := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o1D,Reorder.HW.Cfg.o1P,bcuReorderValidDelay,hsz]
    omega
  have htime : bcuReorderMarker p t0+1+frame*2^p.FFTSize+j.val=
      (t0+1)+1+((frame+1)*2^p.FFTSize+j.val)+c.o1D := by
    rw [hlat]
    simp only [bcuReorderMarker,Nat.add_mul,Nat.one_mul]
    omega
  change c.o1Dout 0 _=_
  rw [htime]
  have h := reorderImpulse_o1_frame c (t0+1) (fun t _ => data t) (by rfl)
    (fun _ _ => 0) frame j
  rw [h.2 0]
  simpa only [data,show t0+1+1=t0+2 by omega] using
    bcuBarrelBits_frame p hn ha t0 frame j.val j.isLt x y false

/-- At that same clock the order-two branch has advanced by one sample,
including the wrap into the next input frame. -/
theorem bcuSmallO2_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (hsz : p.FFTSize=2) (ha : p.async=false) (ty : Ty) (t0 frame : ℕ)
    (j : Fin (2^p.FFTSize)) (x y : ℕ → ℕ) :
    let n := frame*4+j.val+1
    bcuFrameReorder p hn true ty t0 x y
      (bcuReorderMarker p t0+1+frame*4+j.val)=
      biplexUnscrambleFirst 1 (bcuInputFrame p t0 (n/4) x y)
        (biplexReorderIndex 1 true (n%4)) true := by
  let n := frame*4+j.val+1
  let j' : Fin (2^p.FFTSize) := ⟨n%4,by simp [hsz,Nat.mod_lt _ (by decide : 0<4)]⟩
  let data := bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y true
  let c := bcuReorderCfg p hn true ty (syncImpulse (t0+1)) (fun _ => true) data
  have hlat : c.o2D+1=bcuReorderValidDelay p false := by
    rw [bcuReorderValidDelay_small p (by omega)]
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o2D,Reorder.HW.Cfg.o2P,bcuReorderValidDelay,hsz]
  have hdiv : n/4*4+n%4=n := by omega
  have htime : bcuReorderMarker p t0+1+frame*4+j.val=
      (t0+1)+1+((n/4+1)*2^p.FFTSize+j'.val)+c.o2D := by
    simp only [bcuReorderMarker,hsz,pow_succ,pow_zero,j',Nat.add_mul,Nat.one_mul]
    dsimp [n] at hdiv
    omega
  change c.o2Dout 0 _=_
  rw [htime]
  have h := bcuReorderCfg_o2_frame p hn true ty (t0+1) data (n/4) j'
  change c.o2Dout 0 ((t0+1)+1+((n/4+1)*2^p.FFTSize+j'.val)+c.o2D)=
    data ((t0+1)+1+(n/4)*2^p.FFTSize+biplexReorderIndex (p.FFTSize-1) true j'.val) at h
  rw [h]
  have hi : biplexReorderIndex 1 true (n%4)<2^p.FFTSize := by
    simpa [hsz] using biplexReorderIndex_lt 1 true (n%4)
  simpa [data,j',hsz] using bcuBarrelBits_frame p hn ha t0 (n/4)
    (biplexReorderIndex 1 true (n%4)) hi x y true

/-- The actual source parent at FFTSize=2 has a one-sample skew between
its reorder branches. The second sample may belong to the next frame.
All child values are derived from the generated runners and physical prefixes. -/
theorem biplexCplxUnscrambler_sem_small_frame (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*4+j.val ≤ T) :
    let n := frame*4+j.val+1
    let a := biplexUnscrambleFirst 1 (bcuInputFrame p t0 frame x y) j.val false
    let b := biplexUnscrambleFirst 1 (bcuInputFrame p t0 (n/4) x y)
      (biplexReorderIndex 1 true (n%4)) true
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*4+j.val]?)).getD none=
      some ⟨ty,if j.val/2=0 then (if q then b else a) else (if q then a else b)⟩ := by
  have hn : 0<p.FFTSize := by omega
  have hA (s : ℕ) (hst : s≤T) :
      (bcurAt (bcurReorder p ins T false) T 2)[s]?.getD none=
        some ⟨ty,bcuSmallO1Stream p hn ty t0 x y s⟩ := by
    simpa only [bcuSmallO1Stream] using
      bcurReorder_o1_data_hw p hn (by omega) ha he ins T t0 ty x y hs hx hy s hst
  have hB (s : ℕ) (hst : s≤T) :
      (bcurAt (bcurReorder p ins T true) T 2)[s]?.getD none=
        some ⟨ty,bcuFrameReorder p hn true ty t0 x y s⟩ :=
    bcurReorder_o2_data_hw p true hn (by simp) ha he ins T t0 ty x y hs hx hy s hst
  have h := biplexCplxUnscrambler_sem_data_frame p hn ha he fuel ins T t0 frame j.val j.isLt ty
    (bcuSmallO1Stream p hn ty t0 x y) (bcuFrameReorder p hn true ty t0 x y) hs hA hB q
    (by simpa [hsz] using ht)
  dsimp only at h ⊢
  rw [bcuSmallO1_frame p hn (by omega) ha ty t0 frame j x y] at h
  simp only [hsz,Nat.reducePow,Nat.reduceSub] at h
  rw [bcuSmallO2_frame p hn hsz ha ty t0 frame j x y] at h
  exact h

/-- A concrete bin of the generated small parent reads the next source sample
on the second output. This follows from the actual source runners, not an
assumed reorder permutation. -/
theorem biplexCplxUnscrambler_sem_small_bin0 (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 : ℕ) (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (ht : bcuOutputFrameStart p t0 ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[1]?.bind
      (·[bcuOutputFrameStart p t0]?)).getD none=some ⟨ty,x (t0+4)⟩ := by
  let j : Fin (2^p.FFTSize) := ⟨0,pow_pos (by decide) _⟩
  have h := biplexCplxUnscrambler_sem_small_frame p hsz ha he fuel ins T t0 0 j ty x y
    hs hx hy true (by simpa [j] using ht)
  simpa [j,bcuInputFrame,biplexUnscrambleFirst,biplexReorderIndex,biplexOutputBin,
    reverseBits,hsz] using h

/-- A sample distinction witnesses that the generated model's size-two
output is not the equal-latency natural permutation. This is a source-model
witness; it is not a claim of new Simulink validation. -/
theorem biplexCplxUnscrambler_sem_small_not_natural (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 : ℕ) (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (ht : bcuOutputFrameStart p t0 ≤ T) (hdistinct : x (t0+4) ≠ x (t0+3)) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[1]?.bind
      (·[bcuOutputFrameStart p t0]?)).getD none ≠
      some ⟨ty,biplexUnscramblePure 1 (bcuInputFrame p t0 0 x y) 0 true⟩ := by
  rw [biplexCplxUnscrambler_sem_small_bin0 p hsz ha he fuel ins T t0 ty x y hs hx hy ht]
  have h := biplexUnscramblePure_index 1 (bcuInputFrame p t0 0 x y) 0 (by decide) true
  simp [bcuInputFrame,reverseBits,hsz] at h
  rw [h]
  simpa using hdistinct

/-- An explicit fixed-type input stream for a model-domain size-two witness. -/
def bcuSmallExampleInputs (T : ℕ) : Array BcuStream :=
  #[(Array.range (T+1)).map fun t => some ⟨{w:=8},if t=4 then 1 else 0⟩,
    (Array.range (T+1)).map fun _ => some ⟨{w:=8},0⟩,
    (Array.range (T+1)).map fun t => some (syncTV (syncImpulse 0 t))]

/-- On the default size-two generated model, an explicit bounded input gives
one at the second output's first frame bin, while the equal-latency natural
permutation gives zero. No Simulink validation is asserted. -/
theorem biplexCplxUnscrambler_small_model_witness (fuel : ℕ) :
    let p : BiplexCplxUnscramblerP := {}
    let T := bcuOutputFrameStart p 0
    let x : ℕ → ℕ := fun t => if t=4 then 1 else 0
    let y : ℕ → ℕ := fun _ => 0
    ((Netlist.sem fuel (biplexCplxUnscrambler p) (bcuSmallExampleInputs T) T)[1]?.bind
      (·[T]?)).getD none=some ⟨{w:=8},1⟩ ∧
    biplexUnscramblePure 1 (bcuInputFrame p 0 0 x y) 0 true=0 := by
  let p : BiplexCplxUnscramblerP := {}
  let T := bcuOutputFrameStart p 0
  let x : ℕ → ℕ := fun t => if t=4 then 1 else 0
  let y : ℕ → ℕ := fun _ => 0
  have hs : ∀ s≤T, ((bcuSmallExampleInputs T)[2]?.bind (·[s]?)).getD none =
      some (syncTV (syncImpulse 0 s)) := by
    intro s hs
    simp [bcuSmallExampleInputs,show s<T+1 by omega]
  have hx : ∀ s≤T, ((bcuSmallExampleInputs T)[0]?.bind (·[s]?)).getD none =
      some ⟨{w:=8},x s⟩ := by
    intro s hs
    simp [bcuSmallExampleInputs,x,show s<T+1 by omega]
  have hy : ∀ s≤T, ((bcuSmallExampleInputs T)[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=8},y s⟩ := by
    intro s hs
    simp [bcuSmallExampleInputs,y,show s<T+1 by omega]
  constructor
  · have h := biplexCplxUnscrambler_sem_small_bin0 p rfl rfl rfl fuel
      (bcuSmallExampleInputs T) T 0 {w:=8} x y hs hx hy (by simp [T])
    simpa [p,T,x] using h
  · rw [biplexUnscramblePure_index 1 _ 0 (by decide) true]
    simp [bcuInputFrame,reverseBits]

end Casper.Blocks
