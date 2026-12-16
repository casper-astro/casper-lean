/- Physical forward-DFT theorems for the complete source-bound FFT. -/
import CasperLean.FFT.FftBiplexCorrectness
import CasperLean.Blocks.FftBiplexCoreSource
import CasperLean.Blocks.BiplexCoreInitSourceCallbacks

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual source-resolved FFT physical output equals its scaled forward DFT
plus the exact source arithmetic residual. Only primitive numerical zero
conversion facts remain for RAM initialization; the original architecture,
packing, stage/core generation, wrapper and unscrambler execution are proved. -/
theorem fftBiplexInitSource_sem_forward_dft_error (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (cb : BiplexCoreInitSourceCallbacks (fftBiplexCoreParams p))
    (hz : ∀ k, BciSourceIndex (fftBiplexCoreParams p) k →
      cb.unsigned k () = .ok (fun _ _ => 0))
    (hr : ∀ k, BciSourceIndex (fftBiplexCoreParams p) k → ∀ w r b,
      cb.resolve k w r b 0 = 0) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) (dynamic : ℕ → Bool) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    ∃ output : TV,
      ((Netlist.sem fuel
        (fftBiplexInitSource p (biplexCoreInitSourcePlanOfCallbacks (fftBiplexCoreParams p) d cb)) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits=
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrPhysicalComplex p v lane t0 (if out then 1 else 0) (2^p.FFTSize*frame+n)) j.val+
        biplexScaledResidualTrace p.FFTSize 1 ω gain (biplexScaledObservedResidual p.FFTSize ω gain M)
          (2^p.FFTSize*frame+2^(p.FFTSize-1)*(if out then 1 else 0)+
            reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1))) (j.val/2^(p.FFTSize-1)) := by
  rw [fftBiplexInitSource_zero p d _ q o hq ho
    (biplexCoreInitSourcePlanOfCallbacks_zero (fftBiplexCoreParams p) d cb hz hr)]
  exact fftBiplex_sem_forward_dft_error p dr d hn he hc q o hq ho
    fuel ins T tyShift v shift t0 frame j stream port hs hp H G ht dynamic

/-- The same complete source-generated FFT has the finite source-operation
error budget. The bound retains actual ROM and converter discrepancies and
does not assert a small coefficient error. -/
theorem fftBiplexInitSource_sem_forward_dft_source_budget (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (cb : BiplexCoreInitSourceCallbacks (fftBiplexCoreParams p))
    (hz : ∀ k, BciSourceIndex (fftBiplexCoreParams p) k →
      cb.unsigned k () = .ok (fun _ _ => 0))
    (hr : ∀ k, BciSourceIndex (fftBiplexCoreParams p) k → ∀ w r b,
      cb.resolve k w r b 0 = 0) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) (dynamic : ℕ → Bool) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexMixedFrameBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 lane frame k ω gain
    ∃ output : TV,
      ((Netlist.sem fuel
        (fftBiplexInitSource p (biplexCoreInitSourcePlanOfCallbacks (fftBiplexCoreParams p) d cb)) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits-
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrPhysicalComplex p v lane t0 (if out then 1 else 0) (2^p.FFTSize*frame+n)) j.val‖≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  rw [fftBiplexInitSource_zero p d _ q o hq ho
    (biplexCoreInitSourcePlanOfCallbacks_zero (fftBiplexCoreParams p) d cb hz hr)]
  exact fftBiplex_sem_forward_dft_source_budget p dr d hn he hc q o hq ho
    fuel ins T tyShift v shift t0 frame j stream port hs hp H G ht dynamic

end Casper.FFT
