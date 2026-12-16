/- Physical source-initialized FFT bounds using one maximum local error per stage.
The actual late-reset execution allows arbitrary initial RAM and earlier sync. -/
import CasperLean.FFT.BiplexMixedHeadroomMax
import CasperLean.FFT.FftBiplexHeadroomBudget
import CasperLean.FFT.FftBiplexInitNaturalFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual physical natural-order output obeys the maximum-per-stage
numeric budget when its sampled source scaling matches the reference. Real
ROM/root discrepancy and operand headroom remain explicit. -/
theorem fftBiplexInitSource_sem_matched_shift_numeric_headroom_max_history (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p = true) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (hqnearest : q.mode ≠ .truncate)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t=syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (hfit : FbrInputFrameFit p v t0 frame)
    (dynamic : ℕ → Bool)
    (hhead : BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams p) q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0
      ((stream * (2 * p.nInputs) + port) / 2) frame)
    (hscale : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize → ∀ k < 2 ^ p.FFTSize,
      biplexMixedStageScale (fftBiplexCoreParams p) shift t0 (stage - 1)
        (2 ^ p.FFTSize * frame + k) =
          biplexSourceGain (fftBiplexCoreParams p) dynamic stage) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedNumericFrameMax c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame k dynamic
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
  let c := fftBiplexCoreParams p
  let lane := (stream * (2 * p.nInputs) + port) / 2
  let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
  have hsize : p.FFTSize - 1 + 1 = p.FFTSize := by omega
  obtain ⟨output, houtput, hty, hdecode⟩ := fftBiplexInitSource_sem_natural_frame_history p
    (fftBiplexRunDomain_sync p d hname q o hq ho) d plan hn he hc q o hq ho
    fuel ins T tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht
  refine ⟨output, houtput, hty, ?_⟩
  rw [hdecode]
  have hlane : lane < c.nInputs := fbrOutputLane_lt p stream port hs hp
  have h := biplexMixedUnscrambleFrame_forward_headroom_max c d q o
    (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    (p.FFTSize - 1) frame j.val out hsize.symm hlane dynamic
    (by simpa only [hsize] using j.isLt) hqnearest hhead hscale
  dsimp only at h
  simp only [hsize, c, fbrMixedObserved_zero] at h
  rw [fbrPhysicalComplex_frame_dft_eq_inputWord p hc v t0 frame lane
    (if out then 1 else 0) j.val hlane hfit (biplexForwardRoot p.FFTSize)] at h
  exact h

/-- Hardcoded source masks derive scale matching without control warmup. -/
theorem fftBiplexInitSource_sem_hardcoded_shift_numeric_headroom_max_history (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p = true) (he : p.syncEnableDefault = true)
    (hh : p.hardcodeShifts = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (hqnearest : q.mode ≠ .truncate)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t=syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (hfit : FbrInputFrameFit p v t0 frame)
    (hhead : BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams p) q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0
      ((stream * (2 * p.nInputs) + port) / 2) frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let dynamic := fun _ => false
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedNumericFrameMax c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame k dynamic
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
  apply fftBiplexInitSource_sem_matched_shift_numeric_headroom_max_history p d plan hn hname he hc q o
    hqnearest hq ho fuel ins T tyShift v shift rst t0 frame j stream port hs hp H G warm hr ht hfit
    (fun _ => false) hhead
  intro stage hs _ k _
  have he : stage - 1 + 1 = stage := Nat.sub_add_cancel hs
  simpa only [he] using biplexMixedStageScale_hardcoded (fftBiplexCoreParams p)
    hh (fun _ => false) shift t0 (stage - 1) (2 ^ p.FFTSize * frame + k)

end Casper.FFT
