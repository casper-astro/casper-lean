/- Bit-exact sample-local temporal FFT recurrence, derived from actual execution. -/
import CasperLean.FFT.BiplexLocalFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source paired words, including the A mask and B's asymmetric raw bypass. -/
def biplexLocalPairA (sp : FftStageNP) (previous : ℕ → ℕ → ℕ) (index : ℕ) : ℕ :=
  let ij := biplexSwap (fftStageNDepth sp) index 0
  (if ij.2=0 then previous ij.1 0 else previous ij.1 1)%2^(fsdPackedWidth sp)

def biplexLocalPairB (sp : FftStageNP) (previous : ℕ → ℕ → ℕ) (index : ℕ) : ℕ :=
  let ij := biplexSwap (fftStageNDepth sp) index 1
  if ij.2=0 then previous ij.1 0 else previous ij.1 1%2^(fsdPackedWidth sp)

/-- The source stage's local arithmetic, coefficient and control sample. Every
format is the stage's real width/BP record, including general-twiddle's extra B bit. -/
def biplexLocalStep (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ → ℕ) (t0 k : ℕ) (previous : ℕ → ℕ → ℕ) (index port : ℕ) : ℕ :=
  let sp := biplexCoreStageParams p (k+1)
  (biplexLocalNow sp q o index
    (biplexLocalShift sp shift (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index))
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) port).bits

/-- All arithmetic delays are removed from data indexing only after proving
coefficient/phase/control alignment. Original controls keep their physical clock. -/
def biplexLocalTrace (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, index, port => if port=0 then x (t0+1+index) else y (t0+1+index)
  | k+1, index, port => biplexLocalStep p q o shift t0 k
      (biplexLocalTrace p q o x y shift t0 k) index port

/-- Accumulated source sync timing gives the exact local output sampling clock. -/
theorem biplexLocal_frame_clock (p : BiplexCoreP) (t0 k index : ℕ)
    (hd : fftStageNUsesBram (biplexCoreStageParams p (k+1))=false) :
    biplexMachineFrameStart p t0 (k+1)+index=
      fsdFrameStart (biplexCoreStageParams p (k+1)) (t0+biplexCoreSyncLatency p k)+index+
        fsnSyncLatency (biplexCoreStageParams p (k+1)) := by
  simp only [biplexMachineFrameStart,biplexCoreSyncLatency,fsnStageLatency,fsnCommutatorLatency,
    hd,Bool.false_eq_true,↓reduceIte,Nat.add_zero,fsdFrameStart]
  omega

/-- Exact source-frame recurrence at one stage: the proved biplexSwap pair is
consumed by the actual encoded multiply/add/shift/conversion operations. -/
theorem biplexMachineRetimed_step (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index port : ℕ)
    (d : BiplexLocalDomain (biplexCoreStageParams p (k+1)))
    (hd : fftStageNUsesBram (biplexCoreStageParams p (k+1))=false) :
    biplexMachineRetimed p q o x y shift t0 (k+1) index port=
      biplexLocalStep p q o shift t0 k (biplexMachineRetimed p q o x y shift t0 k) index port := by
  unfold biplexMachineRetimed
  rw [biplexLocal_frame_clock p t0 k index hd,biplexMachineTrace,
    biplexLocal_machine_frame _ d]
  rw [biplexMachine_commutator_A,biplexMachine_commutator_B]
  rfl

/-- The all-cycle machine cascade at its source-derived frame clocks equals a
sample-local recurrence. Stock domain assumptions are discharged from the real
parent masks; no numerical or retiming equivalence is hypothesized. -/
theorem biplexMachineRetimed_eq_local (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 k : ℕ) (hk : k≤p.FFTSize)
    (hd : ∀ j<k, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false) :
    biplexMachineRetimed p q o x y shift t0 k=biplexLocalTrace p q o x y shift t0 k := by
  induction k with
  | zero => funext index port; exact biplexMachineRetimed_zero p q o x y shift t0 index port
  | succ k ih =>
    have hp := ih (by omega) (fun j hj => hd j (by omega))
    funext index port
    rw [biplexMachineRetimed_step p q o x y shift t0 k index port
      (biplexLocal_domain _ (biplexCore_sync_stage_domain p d (k+1) (by omega) hk) (hd k (by omega)))
      (hd k (by omega)),hp]
    rfl

/-- Full actual generated parent semantics, now expressed by the sample-local
machine recurrence. Finite-prefix presence, fitted data and real shift-tree
conditions are retained from the enclosing execution theorem. -/
theorem biplexLocal_sem_frame (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (hd : ∀ j<p.FFTSize, fftStageNUsesBram (biplexCoreStageParams p (j+1))=false)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 index : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift)
    (ht : biplexMachineFrameStart p t0 p.FFTSize+index≤T) :
    let t := biplexMachineFrameStart p t0 p.FFTSize+index
    ((Netlist.sem fuel (biplexCore p) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexLocalTrace p q o x y shift t0 p.FFTSize index 0⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexLocalTrace p q o x y shift t0 p.FFTSize index 1⟩ := by
  have h := biplexMachine_sem_frame p d hd q o hq ho fuel ins T tyShift x y shift t0 index H G ht
  have he := biplexMachineRetimed_eq_local p d q o x y shift t0 p.FFTSize (Nat.le_refl _) hd
  have h0 := congrArg (fun f => f index 0) he
  have h1 := congrArg (fun f => f index 1) he
  dsimp only [biplexMachineRetimed] at h0 h1
  dsimp only at h
  rw [h0,h1] at h
  exact h

end Casper.FFT
