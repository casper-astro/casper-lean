/- Isolated-sync latency through every actual synchronous stage in the biplex cascade. -/
import CasperLean.Blocks.BiplexCoreSyncValues
import CasperLean.Blocks.FftStageNSyncDistFramePhase
import CasperLean.Blocks.FftStageNSyncBramFramePhase

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact source commutator control latency, including both BRAM alignment registers. -/
def fsnCommutatorLatency (p : FftStageNP) : ℕ :=
  fftStageNMuxLatency p+2*fftStageNFanLatency p+
    (if fftStageNUsesBram p then 2*p.bramLatency else 0)+fftStageNDepth p

def fsnStageLatency (p : FftStageNP) : ℕ := fsnCommutatorLatency p+fsnSyncLatency p

/-- An isolated pulse survives the real countdown child with exact source timing. -/
theorem fsnSyncSource_impulse (p : FftStageNP) (t0 : ℕ) :
    fsnSyncSource p (syncImpulse t0)=syncImpulse (t0+fsnCommutatorLatency p) := by
  funext t
  cases hr : fftStageNUsesBram p <;>
    simp [fsnSyncSource,hr,fsdSync_impulse,fsbSync_impulse,syncImpulse,
      fsnCommutatorLatency,Nat.add_assoc]

/-- Complete actual commutator, twiddle and butterfly sync latency. -/
theorem fsnSync_impulse (p : FftStageNP) (t0 : ℕ) :
    fsnSync p (syncImpulse t0)=syncImpulse (t0+fsnStageLatency p) := by
  unfold fsnSync
  rw [fsnSyncSource_impulse,fsdFrame_delayed_impulse]
  simp only [fsnStageLatency,Nat.add_assoc]

/-- Sum of the source-selected stage delays; literal Float fanout counts remain intact. -/
def biplexCoreSyncLatency (p : BiplexCoreP) : ℕ → ℕ
  | 0 => 0
  | k+1 => biplexCoreSyncLatency p k+fsnStageLatency (biplexCoreStageParams p (k+1))

/-- The bit-accurate recurrence emits one isolated pulse after the entire source delay sum. -/
theorem biplexCore_sync_trace_impulse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k : ℕ) :
    (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).sync=
      syncImpulse (t0+biplexCoreSyncLatency p k) := by
  induction k with
  | zero => simp [biplexCoreSyncTrace,biplexCoreSyncLatency]
  | succ k ih =>
    change fsnSync (biplexCoreStageParams p (k+1))
      (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).sync=_
    rw [ih,fsnSync_impulse]
    simp only [biplexCoreSyncLatency,Nat.add_assoc]

/-- Exact finite-prefix sync sample after every generated child, derived from
the complete typed cascade. This still awaits the separate enclosing parent runner bridge. -/
theorem biplexCore_sync_final_impulse (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift) (t : ℕ) (ht : t≤T) :
    ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[3]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t=t0+biplexCoreSyncLatency p p.FFTSize))) := by
  rw [(biplexCore_sync_final_values p d q o hq ho ins T tyShift x y shift (syncImpulse t0) H G t ht).2.2.2,
    biplexCore_sync_trace_impulse]
  rfl

end Casper.Blocks
