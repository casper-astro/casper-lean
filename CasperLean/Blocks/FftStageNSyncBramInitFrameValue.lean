/- Actual initialized BRAM-stage output at the source-selected frame clock. -/
import CasperLean.Blocks.FftStageNSyncBramInitUnified
import CasperLean.Blocks.FftStageNSyncValues
import CasperLean.FFT.BiplexMixedFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Each initialized branch has the same independently proved synchronous
stage domain as its original zero-resolved counterpart. -/
theorem fsbInitDomain_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramInitDomain p word) :
    FftStageNSyncDomain p := by
  cases d with
  | pass h => exact .bramPass word h
  | two h => exact .bramTwo word h
  | table h => exact .bramTable word h

/-- At the real selected-memory output clock, the actual initialized stage
computes the source local butterfly recurrence. The cutoff explicitly excludes
all earlier cycles with arbitrary initialized RAM data. -/
theorem fftStageNSyncBramInit_sem_frame (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t0 index port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ)
    (H : FftStageNSyncPrefix p ins T x y (syncImpulse t0)) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : biplexMixedFrameStart p t0+index+fsnSyncLatency p≤T) (hp : port<2)
    (hc : fsbInitSourceCutoff p≤biplexMixedFrameStart p t0+index+fsnSyncLatency p) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[biplexMixedFrameStart p t0+index+fsnSyncLatency p]?)).getD none=
    some (biplexLocalNow p q o index (biplexLocalShift p shift (biplexMixedFrameStart p t0+index))
      (biplexLocalPairA p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index)
      (biplexLocalPairB p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index) port) := by
  rw [fftStageNSyncBramInit_sem_data_after p word d init q o hq ho fuel T _ port ins x y shift
      (syncImpulse t0) H tyShift hsw hshift hv ht hp hc,
    fftStageN_sync_sem_data p (fsbInitDomain_sync p word d) q o hq ho fuel T _ port ins x y shift
      (syncImpulse t0) H tyShift hsw hshift hv ht hp,
    biplexMixed_stage_frame p (fsbInitDomain_sync p word d) q o x y shift t0 index port]

/-- The same physical frame result using the resolved source matrix columns.
The matrix-to-source numerical translation remains an explicit boundary. -/
theorem fftStageNSyncBramSourceBound_sem_frame (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (out : BusSpramTranslationOutput)
    (hcols : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hrows : out.rows=fftStageNDepth p) (hn : 0<out.columns)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t0 index port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ)
    (H : FftStageNSyncPrefix p ins T x y (syncImpulse t0)) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : biplexMixedFrameStart p t0+index+fsnSyncLatency p≤T) (hp : port<2)
    (hc : fsbInitSourceCutoff p≤biplexMixedFrameStart p t0+index+fsnSyncLatency p) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceBound p word out hcols)).clean) ins T)[port]?.bind
      (·[biplexMixedFrameStart p t0+index+fsnSyncLatency p]?)).getD none=
    some (biplexLocalNow p q o index (biplexLocalShift p shift (biplexMixedFrameStart p t0+index))
      (biplexLocalPairA p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index)
      (biplexLocalPairB p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index) port) := by
  rw [fftStageNSyncBramSourceBound_eq p word out hcols hrows hn]
  exact fftStageNSyncBramInit_sem_frame p word d (fsbSourceInit p word out hcols)
    q o hq ho fuel T t0 index port ins x y shift H tyShift hsw hshift hv ht hp hc

end Casper.Blocks
