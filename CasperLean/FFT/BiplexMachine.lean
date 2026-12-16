/- Execution-to-reference bridge for the synchronous distributed machine cascade.
This temporal reference uses closed sample indices and the real fixed-point
arithmetic/ROM pipeline. It is deliberately separate from biplexTemporal's
ideal-ring operations and root-of-unity hypotheses. -/
import CasperLean.Blocks.FftStageNSyncDistFrameArithmetic
import CasperLean.Blocks.FftStageNSyncDistFrameCausality
import CasperLean.Blocks.BiplexCoreSyncRunBridge

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source-valued temporal reference after k distributed stages. Every stage
uses its source format/shift choice, exact accumulated marker, closed indexed
commutator and real numeric pipeline. The recurrence is defined at all cycles,
so pre-frame and ROM/register startup are preserved rather than discarded. -/
def biplexMachineTrace (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, t, port => if port=0 then x t else y t
  | k+1, t, port =>
    (fsdFrameMachineOutput (biplexCoreStageParams p (k+1)) q o
      (t0+biplexCoreSyncLatency p k)
      (fun s => biplexMachineTrace p q o x y shift t0 k s 0)
      (fun s => biplexMachineTrace p q o x y shift t0 k s 1) shift t port).bits

/-- Bit-exact equality to the already-proved source cascade, at every cycle.
No ideal coefficient, no ignored startup, and no assumed runner equality. -/
theorem biplexMachineTrace_eq (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k : ℕ)
    (hd : ∀ j<k, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false) :
    (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).a=
      (fun t => biplexMachineTrace p q o x y shift t0 k t 0) ∧
    (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).b=
      (fun t => biplexMachineTrace p q o x y shift t0 k t 1) := by
  induction k with
  | zero => simp [biplexCoreSyncTrace,biplexMachineTrace]
  | succ k ih =>
    have hprev := ih (fun j hj => hd j (by omega))
    have hs := biplexCore_sync_trace_impulse p q o x y shift t0 k
    constructor
    · funext t
      change (fsnOutput (biplexCoreStageParams p (k+1)) q o
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).a
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).b shift
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).sync t 0).bits=_
      rw [hprev.1,hprev.2,hs,fsdFrameMachineOutput_eq _ q o (hd k (by omega))]
      rfl
    · funext t
      change (fsnOutput (biplexCoreStageParams p (k+1)) q o
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).a
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).b shift
        (biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k).sync t 1).bits=_
      rw [hprev.1,hprev.2,hs,fsdFrameMachineOutput_eq _ q o (hd k (by omega))]
      rfl

/-- Actual parent execution equals the bit-exact temporal reference on the
physical data ports. Numeric domains, tree validity, input presence and dynamic
shift controls are the original finite-prefix source hypotheses. -/
theorem biplexMachine_sem_data (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (hd : ∀ j<p.FFTSize, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (biplexCore p) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMachineTrace p q o x y shift t0 p.FFTSize t 0⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMachineTrace p q o x y shift t0 p.FFTSize t 1⟩ := by
  have h := biplexCore_sync_sem_values p d q o hq ho fuel ins T tyShift x y shift (syncImpulse t0) H G t ht
  have he := biplexMachineTrace_eq p q o x y shift t0 p.FFTSize hd
  rw [he.1,he.2] at h
  exact ⟨h.1,h.2.1⟩

/-- The machine frame's output origin, including every source-selected stage
latency. Its first data index is one cycle after the actual isolated sync. -/
def biplexMachineFrameStart (p : BiplexCoreP) (t0 k : ℕ) : ℕ :=
  t0+biplexCoreSyncLatency p k+1

/-- Machine samples reindexed to the precise first-data cycle at each stage.
This does not alter the numeric pipeline or discard its startup values. -/
def biplexMachineRetimed (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index port : ℕ) : ℕ :=
  biplexMachineTrace p q o x y shift t0 k (biplexMachineFrameStart p t0 k+index) port

/-- Original samples start at t0+1 under the source's leading-marker convention. -/
theorem biplexMachineRetimed_zero (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 index port : ℕ) :
    biplexMachineRetimed p q o x y shift t0 0 index port=
      if port=0 then x (t0+1+index) else y (t0+1+index) := by
  simp [biplexMachineRetimed,biplexMachineTrace,biplexMachineFrameStart,biplexCoreSyncLatency]

/-- At every successive frame boundary the real A commutator operation reads
precisely the preceding machine stage's time/lane permutation, then masks it. -/
theorem biplexMachine_commutator_A (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index : ℕ) :
    let sp := biplexCoreStageParams p (k+1)
    fsdFrameMachineA sp (t0+biplexCoreSyncLatency p k)
      (fun t => biplexMachineTrace p q o x y shift t0 k t 0)
      (fun t => biplexMachineTrace p q o x y shift t0 k t 1)
      (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index)=
      (if (biplexSwap (fftStageNDepth sp) index 0).2=0
      then biplexMachineRetimed p q o x y shift t0 k (biplexSwap (fftStageNDepth sp) index 0).1 0
      else biplexMachineRetimed p q o x y shift t0 k (biplexSwap (fftStageNDepth sp) index 0).1 1)%
        2^(fsdPackedWidth sp) := by
  dsimp only
  rw [fsdFrameMachineA_index]
  rfl

/-- The paired B reference has the same source index, retaining raw A bypass
and the actual B-path mask rather than an idealized symmetric operation. -/
theorem biplexMachine_commutator_B (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index : ℕ) :
    let sp := biplexCoreStageParams p (k+1)
    fsdFrameMachineB sp (t0+biplexCoreSyncLatency p k)
      (fun t => biplexMachineTrace p q o x y shift t0 k t 0)
      (fun t => biplexMachineTrace p q o x y shift t0 k t 1)
      (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index)=
      if (biplexSwap (fftStageNDepth sp) index 1).2=0
      then biplexMachineRetimed p q o x y shift t0 k (biplexSwap (fftStageNDepth sp) index 1).1 0
      else biplexMachineRetimed p q o x y shift t0 k (biplexSwap (fftStageNDepth sp) index 1).1 1%
        2^(fsdPackedWidth sp) := by
  dsimp only
  rw [fsdFrameMachineB_index]
  rfl

/-- The frame-indexed statement retains full startup behavior through the same
reference; it makes no false promise that every early ROM value is ideal. -/
theorem biplexMachine_sem_frame (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (hd : ∀ j<p.FFTSize, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 offset : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift)
    (ht : biplexMachineFrameStart p t0 p.FFTSize+offset≤T) :
    let t := biplexMachineFrameStart p t0 p.FFTSize+offset
    ((Netlist.sem fuel (biplexCore p) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMachineTrace p q o x y shift t0 p.FFTSize t 0⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMachineTrace p q o x y shift t0 p.FFTSize t 1⟩ :=
  biplexMachine_sem_data p d hd q o hq ho fuel ins T tyShift x y shift t0 H G _ ht

end Casper.FFT
