/- Physical fitted-word DFT statements for the source-initialized FFT. -/
import CasperLean.FFT.FftBiplexInitCorrectness
import CasperLean.FFT.FftBiplexInputDecode

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- After a genuine late marker and source warmup, an actual generated output
equals the scaled forward DFT of the selected fitted physical input words plus
the unchanged exact arithmetic residual. Earlier reset pulses and arbitrary
source RAM initialization are allowed. -/
theorem fftBiplexInitSource_sem_forward_dft_input_words_history (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t = syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (dynamic : ℕ → Bool) (hfit : FbrInputFrameFit p v t0 frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
        (·[fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val]?)).getD none =
          some output ∧
      output.ty = {w := 2 * fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits =
        (1 / 2 : ℂ) ^ (biplexSourceShiftCount c dynamic p.FFTSize) *
          dft (2 ^ p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2 ^ p.FFTSize * frame + n)) j.val +
        biplexScaledResidualTrace p.FFTSize 1 ω gain
          (biplexScaledObservedResidual p.FFTSize ω gain M)
          (2 ^ p.FFTSize * frame + 2 ^ (p.FFTSize - 1) *
            (if out then 1 else 0) +
            reverseBits (p.FFTSize - 1) (j.val % 2 ^ (p.FFTSize - 1)))
          (j.val / 2 ^ (p.FFTSize - 1)) := by
  obtain ⟨output, houtput, hty, hdecode⟩ :=
    fftBiplexInitSource_sem_forward_dft_error_history p dr d plan hn he hc q o hq ho fuel ins T
      tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht dynamic
  refine ⟨output, houtput, hty, ?_⟩
  rw [hdecode]
  have hlane : (stream * (2 * p.nInputs) + port) / 2 < fftBiplexBusNum p :=
    fbrOutputLane_lt p stream port hs hp
  rw [fbrPhysicalComplex_frame_dft_eq_inputWord p hc v t0 frame
    ((stream * (2 * p.nInputs) + port) / 2)
    (if decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0) then 1 else 0)
    j.val hlane hfit (biplexForwardRoot p.FFTSize)]

/-- The actual source-initialized FFT output obeys the finite source budget
relative to the original fitted physical input words. The budget retains
generated-ROM/root discrepancy, source gain mismatch and converter residuals. -/
theorem fftBiplexInitSource_sem_forward_dft_input_words_budget_history (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t = syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (dynamic : ℕ → Bool) (hfit : FbrInputFrameFit p v t0 frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexMixedFrameBudget c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame k ω gain
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
        (·[fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val]?)).getD none =
          some output ∧
      output.ty = {w := 2 * fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits -
        (1 / 2 : ℂ) ^ (biplexSourceShiftCount c dynamic p.FFTSize) *
          dft (2 ^ p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2 ^ p.FFTSize * frame + n)) j.val‖ ≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplexInitSource_sem_forward_dft_source_budget_history p dr d plan hn he hc q o hq ho
      fuel ins T tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht dynamic
  refine ⟨output, houtput, hty, ?_⟩
  rw [← fbrPhysicalComplex_frame_dft_eq_inputWord p hc v t0 frame
    ((stream * (2 * p.nInputs) + port) / 2)
    (if decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0) then 1 else 0)
    j.val (fbrOutputLane_lt p stream port hs hp) hfit
    (biplexForwardRoot p.FFTSize)]
  exact hbound

end Casper.FFT
