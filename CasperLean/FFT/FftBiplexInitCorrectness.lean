/- End-to-end physical FFT output identities for the generated synchronous
source, with actual finite-width residuals and explicit source domains. -/
import CasperLean.FFT.FftBiplexInitNaturalFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual generated FFT output in natural bin order equals the source-scaled
forward DFT plus its exact propagated arithmetic residual. The proof includes
the core, both actual RAM reorders, both barrels and the physical output splitter.
Actual source-loop callbacks may resolve arbitrary initial RAM contents. The
explicit warmup and genuine late marker remove dependence on those words and
on earlier sync pulses. Generated coefficients and arithmetic residuals remain
unchanged; no coefficient-accuracy assumption is inserted. -/
theorem fftBiplexInitSource_sem_forward_dft_error_history (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t=syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) (dynamic : ℕ → Bool) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits=
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrPhysicalComplex p v lane t0 (if out then 1 else 0) (2^p.FFTSize*frame+n)) j.val+
        biplexScaledResidualTrace p.FFTSize 1 ω gain (biplexScaledObservedResidual p.FFTSize ω gain M)
          (2^p.FFTSize*frame+2^(p.FFTSize-1)*(if out then 1 else 0)+
            reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1))) (j.val/2^(p.FFTSize-1)) := by
  let c := fftBiplexCoreParams p
  let lane := (stream*(2*p.nInputs)+port)/2
  let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
  have hsize : p.FFTSize-1+1=p.FFTSize := by omega
  obtain ⟨output,houtput,hty,hdecode⟩ := fftBiplexInitSource_sem_natural_frame_history p dr d plan hn he hc q o hq ho
    fuel ins T tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht
  refine ⟨output,houtput,hty,?_⟩
  rw [hdecode]
  have hroot : HalfNeg (p.FFTSize-1+1) (biplexForwardRoot p.FFTSize) := by
    rw [hsize]
    exact biplexForwardRoot_halfNeg p.FFTSize
  have h := biplexMixedUnscrambleFrame_scaled_dft_error c q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 lane (p.FFTSize-1) frame j.val out (biplexForwardRoot p.FFTSize) hroot
    (biplexSourceGain c dynamic) (by simpa only [hsize] using j.isLt)
  simpa only [c,hsize,biplexSourceGain_product,fbrMixedObserved_zero] using h

/-- End-to-end error bound at the actual physical natural-bin FFT output.
The finite budget consists of source gain mismatch, generated-ROM/twiddle
discrepancy and real converter residuals; no ideal child or small-error premise
is substituted for those operations. The budget uses supplied total frame
input/control functions. It does not certify a small numerical error. -/
theorem fftBiplexInitSource_sem_forward_dft_source_budget_history (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t=syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) (dynamic : ℕ → Bool) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexMixedFrameBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 lane frame k ω gain
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits-
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrPhysicalComplex p v lane t0 (if out then 1 else 0) (2^p.FFTSize*frame+n)) j.val‖≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  let lane := (stream*(2*p.nInputs)+port)/2
  let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
  have hsize : p.FFTSize-1+1=p.FFTSize := by omega
  obtain ⟨output,houtput,hty,hdecode⟩ := fftBiplexInitSource_sem_natural_frame_history p dr d plan hn he hc q o hq ho
    fuel ins T tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht
  refine ⟨output,houtput,hty,?_⟩
  rw [hdecode]
  have hl : lane<(fftBiplexCoreParams p).nInputs := fbrOutputLane_lt p stream port hs hp
  have h := fbrMixedUnscrambleFrame_forward_source_budget p d q o v shift t0 lane
    (p.FFTSize-1) frame j.val out hsize.symm hl dynamic (by simpa only [hsize] using j.isLt)
  simpa only [hsize] using h

end Casper.FFT
