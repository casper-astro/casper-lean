/- Physical FFT error budgets with source scaling matched to physical controls. -/
import CasperLean.FFT.FftBiplexInputDecode
import CasperLean.FFT.BiplexMixedShiftSchedule

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- With a stable physical shift word, after the explicit control-fanout
startup bound, the actual physical output is bounded against the forward DFT
of original fitted input words with exactly the source-selected scale. Its
budget contains only real twiddle/converter error, not dynamic gain mismatch.
The existing source-domain and original numeric-initializer boundary remain. -/
theorem fftBiplex_sem_constant_shift_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p=true) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (word t0 frame : ℕ)
    (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v (fun _ => word) (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T)
    (hfit : FbrInputFrameFit p v t0 frame)
    (hwarm : ∀ k, 1 ≤ k → k ≤ p.FFTSize → butterflyDynamicFanLatency
      (fftStageNButterfly (biplexCoreStageParams (fftBiplexCoreParams p) k)) ≤ t0) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let dynamic := biplexShiftWordSchedule word
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedArithmeticBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      (fun _ => word) t0 lane frame k ω (biplexSourceGain c dynamic)
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits-
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2^p.FFTSize*frame+n)) j.val‖≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  obtain ⟨output,houtput,hty,hbound⟩ := fftBiplex_sem_forward_dft_input_words_budget p
    (fftBiplexRunDomain_sync p d hname q o hq ho) d hn he hc q o hq ho fuel ins T tyShift v
    (fun _ => word) t0 frame j stream port hs hp H G ht (biplexShiftWordSchedule word) hfit
  refine ⟨output,houtput,hty,?_⟩
  rw [biplexScaledBudget_congr _ _ _ p.FFTSize (fun k hk hN =>
    biplexMixedFrameBudget_const _ q o _ _ word t0 _ frame k _ hk (hwarm k hk hN))] at hbound
  exact hbound

/-- With hardcoded source masks, the physical dynamic-control stream is
irrelevant to scaling. The arithmetic-only budget needs no fanout startup
assumption; the actual source growth/cap and shift-mask precedence are retained. -/
theorem fftBiplex_sem_hardcoded_shift_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p=true) (he : p.syncEnableDefault=true)
    (hh : p.hardcodeShifts=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 frame : ℕ)
    (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T)
    (hfit : FbrInputFrameFit p v t0 frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    let dynamic := fun _ => false
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedArithmeticBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 lane frame k ω (biplexSourceGain c dynamic)
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits-
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic p.FFTSize)*
          dft (2^p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2^p.FFTSize*frame+n)) j.val‖≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  obtain ⟨output,houtput,hty,hbound⟩ := fftBiplex_sem_forward_dft_input_words_budget p
    (fftBiplexRunDomain_sync p d hname q o hq ho) d hn he hc q o hq ho fuel ins T tyShift v
    shift t0 frame j stream port hs hp H G ht (fun _ => false) hfit
  refine ⟨output,houtput,hty,?_⟩
  rw [biplexScaledBudget_congr _ _ _ p.FFTSize (fun k hk _ =>
    biplexMixedFrameBudget_hardcoded _ hh q o _ _ shift (fun _ => false) t0 _ frame k _ hk)] at hbound
  exact hbound

end Casper.FFT
