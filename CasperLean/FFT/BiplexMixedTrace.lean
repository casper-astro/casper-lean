/- Actual mixed-memory source cascade at its selected frame clocks. -/
import CasperLean.FFT.BiplexMixedFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Each stage consumes its dynamic shift at its own source-selected frame
clock, including the extra two BRAM latencies when that branch is selected. -/
def biplexMixedLocalStep (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ → ℕ) (t0 k : ℕ) (previous : ℕ → ℕ → ℕ) (index port : ℕ) : ℕ :=
  let sp := biplexCoreStageParams p (k+1)
  (biplexLocalNow sp q o index
    (biplexLocalShift sp shift (biplexMixedFrameStart sp (t0+biplexCoreSyncLatency p k)+index))
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) port).bits

/-- Local numeric recurrence for arbitrary source-selected distributed/BRAM
stages, preserving actual coefficient words, masks and shift-sampling clocks. -/
def biplexMixedLocalTrace (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, index, port => if port=0 then x (t0+1+index) else y (t0+1+index)
  | k+1, index, port => biplexMixedLocalStep p q o shift t0 k
      (biplexMixedLocalTrace p q o x y shift t0 k) index port

/-- The true core recurrence, indexed at the accumulated actual sync latency. -/
def biplexMixedCoreRetimed (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index port : ℕ) : ℕ :=
  let trace := biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k
  let t := biplexMachineFrameStart p t0 k+index
  if port=0 then trace.a t else trace.b t

/-- Accumulated latency agrees with the selected commutator's start, including
BRAM alignment before the original butterfly's own pipeline. -/
theorem biplexMixed_frame_clock (p : BiplexCoreP) (t0 k index : ℕ) :
    biplexMachineFrameStart p t0 (k+1)+index=
      biplexMixedFrameStart (biplexCoreStageParams p (k+1)) (t0+biplexCoreSyncLatency p k)+index+
        fsnSyncLatency (biplexCoreStageParams p (k+1)) := by
  simp only [biplexMachineFrameStart,biplexCoreSyncLatency,fsnStageLatency,fsnCommutatorLatency,
    biplexMixedFrameStart_eq,fsdFrameStart]
  omega

/-- The source-selected stage computes the exact local operation at its own
control-sampling time. Only the two physical data ports are claimed. -/
theorem biplexMixedCoreRetimed_step (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 k index port : ℕ)
    (hk : k<p.FFTSize) (hp : port<2) :
    biplexMixedCoreRetimed p q o x y shift t0 (k+1) index port=
      biplexMixedLocalStep p q o shift t0 k (biplexMixedCoreRetimed p q o x y shift t0 k) index port := by
  let previous := biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k
  let sp := biplexCoreStageParams p (k+1)
  let marker := t0+biplexCoreSyncLatency p k
  have hprev : (fun i r => if r=0 then previous.a (marker+1+i) else previous.b (marker+1+i)) =
      biplexMixedCoreRetimed p q o x y shift t0 k := by
    funext i r
    simp [biplexMixedCoreRetimed,biplexMachineFrameStart,previous,marker,Nat.add_assoc]
  have hs := biplexCore_sync_trace_impulse p q o x y shift t0 k
  have hg := biplexMixed_stage_frame sp (biplexCore_sync_stage_domain p d (k+1) (by omega) (by omega))
    q o previous.a previous.b shift marker index port
  dsimp only [sp,marker] at hg
  rw [hprev] at hg
  have hport : port=0 ∨ port=1 := by omega
  rcases hport with h0 | h1
  · subst port
    simp only [biplexMixedCoreRetimed,↓reduceIte,biplexCoreSyncTrace,biplexCoreSyncStep]
    rw [hs,biplexMixed_frame_clock]
    exact congrArg TV.bits hg
  · subst port
    simp only [biplexMixedCoreRetimed,Nat.one_ne_zero,↓reduceIte,biplexCoreSyncTrace,biplexCoreSyncStep]
    rw [hs,biplexMixed_frame_clock]
    exact congrArg TV.bits hg

/-- Exact local recurrence of every legal mixed-memory stage; no equal-delay
assumption is made about BRAM versus distributed memory. -/
theorem biplexMixedCoreRetimed_eq_local (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 k index port : ℕ)
    (hk : k≤p.FFTSize) (hp : port<2) :
    biplexMixedCoreRetimed p q o x y shift t0 k index port=
      biplexMixedLocalTrace p q o x y shift t0 k index port := by
  induction k generalizing index port with
  | zero => simp [biplexMixedCoreRetimed,biplexMachineFrameStart,biplexCoreSyncLatency,
      biplexCoreSyncTrace,biplexMixedLocalTrace]
  | succ k ih =>
    rw [biplexMixedCoreRetimed_step p d q o x y shift t0 k index port (by omega) hp]
    simp only [biplexMixedLocalTrace,biplexMixedLocalStep]
    congr 2 <;> simp only [biplexLocalPairA,biplexLocalPairB,
      ih _ 0 (by omega) (by omega),ih _ 1 (by omega) (by omega)]

/-- On the already-proved all-distributed branch the mixed recurrence is
definitionally the same local arithmetic and source control timing. -/
theorem biplexMixedLocalTrace_eq_distributed (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k : ℕ)
    (hd : ∀ j<k, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false) :
    biplexMixedLocalTrace p q o x y shift t0 k=biplexLocalTrace p q o x y shift t0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun j hj => hd j (by omega))
    have hbranch := hd k (by omega)
    funext index port
    simp only [biplexMixedLocalTrace,biplexMixedLocalStep,biplexMixedFrameStart,hbranch,
      Bool.false_eq_true,↓reduceIte,biplexLocalTrace,biplexLocalStep,hprev]

end Casper.FFT
