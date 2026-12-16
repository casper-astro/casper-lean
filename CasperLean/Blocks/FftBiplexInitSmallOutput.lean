/- Physical size-two source-model output, retaining the actual unequal reorder latencies. -/
import CasperLean.Blocks.FftBiplexInitSmallValues
import CasperLean.Blocks.FftBiplexCoreSourceRun
import CasperLean.Blocks.FftBiplexCoreSourceFields
import CasperLean.FFT.FftBiplexOutputDecode

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

private theorem small_project (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T t stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs) (ht : t≤T) (word : ℕ)
    (hx : ((fbrAt (fbsUnscrambler p (biplexCoreInitSource (fftBiplexCoreParams p) plan) ins T) T
      (if (stream*(2*p.nInputs)+port)%2≠0 then 1 else 0))[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},word⟩) :
    ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+stream*(2*p.nInputs)+port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},Casper.field
        (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) word
          ((stream*(2*p.nInputs)+port)/2)⟩ := by
  rw [fftBiplexInitSource_sem_data p dr d plan q o hq ho fuel ins T stream port hs hp]
  exact fbsSplit_physical_value p _ ins T t stream port hs hp ht (fbrOutputBits_pos p d)
    _ (fbrCore_output_packed_width p) hx

/-- Source core coordinates for the eight physical size-two output positions.
The even output at position three reads coordinate six: the next frame. -/
def fbsSmallOutputIndex (frame j : ℕ) (out : Bool) : ℕ × ℕ :=
  match j,out with
  | 0,false => (4*frame,0)
  | 1,false => (4*frame+1,0)
  | 2,false => (4*frame+1,1)
  | _,false => (4*frame+6,0)
  | 0,true => (4*frame+3,0)
  | 1,true => (4*frame,1)
  | 2,true => (4*frame+2,1)
  | _,true => (4*frame+3,1)

/-- This index table is derived from the actual small-path skew expression;
it does not substitute the equal-latency natural-bin permutation. -/
theorem fbsSmallSkewFrame_index (source : ℕ → ℕ → ℕ) (frame j : ℕ)
    (hj : j<4) (out : Bool) :
    fbsSmallSkewFrame source frame j out=
      source (fbsSmallOutputIndex frame j out).1 (fbsSmallOutputIndex frame j out).2 := by
  have hd (r : ℕ) (hr : r<4) : (frame*4+r)/4=frame := by omega
  interval_cases j <;> cases out <;>
    simp [fbsSmallSkewFrame,fbsSmallOutputIndex,biplexUnscrambleFirst,biplexReorderIndex,
      biplexOutputBin,reverseBits,hd 1 (by omega),hd 2 (by omega),hd 3 (by omega),Nat.mul_add,Nat.add_assoc]

/-- Exact physical output words of the source-bound size-two FFT. This retains
the real one-sample skew and cross-frame access. It is a statement about the
transcribed model, not a claim of natural-order correctness or a toolchain bug. -/
theorem fftBiplexInitSource_sem_small_frame_history (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hsz : p.FFTSize=2) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (stream port : ℕ) (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (ht : fbrOutputFrameStart p marker+frame*4+j.val≤T) :
    let c := fftBiplexCoreParams p
    let linear := stream*(2*p.nInputs)+port
    let pos := fbsSmallOutputIndex frame j.val (linear%2≠0)
    let word := biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true)
      shift marker c.FFTSize pos.1 pos.2
    ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+linear]?.bind
      (·[fbrOutputFrameStart p marker+frame*4+j.val]?)).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},Casper.field
        (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) word (linear/2)⟩ := by
  have hx := fbsUnscrambler_init_small_frame p d plan hsz he hc q o hq ho
    ins T tyShift v shift rst marker frame j H G warm hr
    ((stream*(2*p.nInputs)+port)%2≠0) ht
  have hj : j.val<4 := by simpa [hsz] using j.isLt
  dsimp only at hx
  rw [fbsSmallSkewFrame_index _ frame j.val hj] at hx
  dsimp only
  simpa only [Nat.add_assoc,show (fftBiplexCoreParams p).FFTSize=p.FFTSize from rfl] using
    (small_project p dr d plan q o hq ho fuel ins T _ stream port hs hp ht _
      (by simpa only [decide_eq_true_eq,show (fftBiplexCoreParams p).FFTSize=p.FFTSize from rfl] using hx))

/-- Decoding the physical packed lane gives the same exact skewed local
machine value, with the original final width and binary point. -/
theorem fftBiplexInitSource_sem_small_decoded_history (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hsz : p.FFTSize=2) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (stream port : ℕ) (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (ht : fbrOutputFrameStart p marker+frame*4+j.val≤T) :
    let c := fftBiplexCoreParams p
    let linear := stream*(2*p.nInputs)+port
    let pos := fbsSmallOutputIndex frame j.val (linear%2≠0)
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+linear]?.bind
        (·[fbrOutputFrameStart p marker+frame*4+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits=
        biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true)
          shift marker (linear/2) c.FFTSize pos.1 pos.2 := by
  have h := fftBiplexInitSource_sem_small_frame_history p dr d plan hsz he hc q o hq ho
    fuel ins T tyShift v shift rst marker frame j stream port hs hp H G warm hr ht
  refine ⟨_,h,rfl,?_⟩
  exact fbrOutputDecode_field p _ _ (fbrOutputLane_lt p stream port hs hp)

end Casper.Blocks
