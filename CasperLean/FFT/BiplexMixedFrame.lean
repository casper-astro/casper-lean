/- Sample-local source stage with its actual selected memory timing. -/
import CasperLean.FFT.BiplexMixedStage

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- First complete pair at the memory branch actually selected by the source. -/
def biplexMixedFrameStart (p : FftStageNP) (t0 : ℕ) : ℕ :=
  if fftStageNUsesBram p then fsbFrameStart p t0 else fsdFrameStart p t0

def biplexMixedDataA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  if fftStageNUsesBram p then fsbDataA p x y rst else fsdDataA p x y rst

def biplexMixedDataB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  if fftStageNUsesBram p then fsbDataB p x y rst else fsdDataB p x y rst

/-- Explicit source-selected correction to the distributed reference clock. -/
theorem biplexMixedFrameStart_eq (p : FftStageNP) (t0 : ℕ) :
    biplexMixedFrameStart p t0=fsdFrameStart p t0+
      if fftStageNUsesBram p then 2*p.bramLatency else 0 := by
  cases h : fftStageNUsesBram p <;> simp [biplexMixedFrameStart,h,biplexBramFrameStart_eq]

theorem biplexMixedFrameStart_pos (p : FftStageNP) (t0 : ℕ) :
    0<biplexMixedFrameStart p t0 := by
  cases h : fftStageNUsesBram p <;> simp [biplexMixedFrameStart,h,fsbFrameStart,fsdFrameStart]

theorem biplexMixedArithmetic_eq (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    fsnOutput p q o x y shift rst t port=
      fsdFrameArithmetic p q o (biplexMixedDataA p x y rst) (biplexMixedDataB p x y rst)
        shift (fsnSyncSource p rst) t port := by
  cases h : fftStageNUsesBram p
  · simpa [biplexMixedDataA,biplexMixedDataB,fsnSyncSource,h] using
      fsdFrameArithmetic_eq p q o h x y shift rst t port
  · simpa [biplexMixedDataA,biplexMixedDataB,fsnSyncSource,h] using
      biplexBramArithmetic_eq p q o h x y shift rst t port

theorem biplexMixedFrame_sync (p : FftStageNP) (t0 : ℕ) :
    fsnSyncSource p (syncImpulse t0)=syncImpulse (biplexMixedFrameStart p t0-1) := by
  cases h : fftStageNUsesBram p
  · funext t
    simp [fsnSyncSource,biplexMixedFrameStart,h,fsdSync_impulse,syncImpulse,fsdFrameStart]
  · simpa [fsnSyncSource,biplexMixedFrameStart,h] using biplexBramFrame_sync p t0

/-- The original A path keeps its mask on both selected memory branches. -/
theorem biplexMixedFrame_A (p : FftStageNP) (t0 index : ℕ) (x y : ℕ → ℕ) :
    biplexMixedDataA p x y (syncImpulse t0) (biplexMixedFrameStart p t0+index)=
      biplexLocalPairA p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index := by
  cases h : fftStageNUsesBram p
  · simpa [biplexMixedDataA,biplexMixedFrameStart,h,biplexLocalPairA] using
      biplexSource_commutator_A p t0 index x y
  · simp only [biplexMixedDataA,biplexMixedFrameStart,h,↓reduceIte]
    rw [(biplexBramFrame_pairs_eq p t0 index x y).1]
    simpa [biplexLocalPairA] using biplexSource_commutator_A p t0 index x y

/-- The original B path keeps its asymmetric raw bypass on both branches. -/
theorem biplexMixedFrame_B (p : FftStageNP) (t0 index : ℕ) (x y : ℕ → ℕ) :
    biplexMixedDataB p x y (syncImpulse t0) (biplexMixedFrameStart p t0+index)=
      biplexLocalPairB p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index := by
  cases h : fftStageNUsesBram p
  · simpa [biplexMixedDataB,biplexMixedFrameStart,h,biplexLocalPairB] using
      biplexSource_commutator_B p t0 index x y
  · simp only [biplexMixedDataB,biplexMixedFrameStart,h,↓reduceIte]
    rw [(biplexBramFrame_pairs_eq p t0 index x y).2]
    simpa [biplexLocalPairB] using biplexSource_commutator_B p t0 index x y

/-- The actual selected stage becomes the same source local arithmetic at its
own marker, and samples dynamic shift at that selected physical frame clock. -/
theorem biplexMixed_stage_frame (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 index port : ℕ) :
    fsnOutput p q o x y shift (syncImpulse t0)
        (biplexMixedFrameStart p t0+index+fsnSyncLatency p) port=
      biplexLocalNow p q o index (biplexLocalShift p shift (biplexMixedFrameStart p t0+index))
        (biplexLocalPairA p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index)
        (biplexLocalPairB p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index) port := by
  rw [biplexMixedArithmetic_eq,biplexMixedFrame_sync]
  have h := biplexLocal_frame p (biplexLocal_mixed_domain p d) q o
    (biplexMixedDataA p x y (syncImpulse t0)) (biplexMixedDataB p x y (syncImpulse t0)) shift
    (biplexMixedFrameStart p t0-1) index port
  have hstart : biplexMixedFrameStart p t0-1+1=biplexMixedFrameStart p t0 := by
    have := biplexMixedFrameStart_pos p t0
    omega
  rw [hstart] at h
  rw [h,biplexMixedFrame_A,biplexMixedFrame_B]

end Casper.FFT
