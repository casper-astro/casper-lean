/- Physical forward-DFT budget with explicit source operand headroom. -/
import CasperLean.FFT.BiplexMixedHeadroomBudget
import CasperLean.FFT.FftBiplexShiftCorrectness

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Finite-frame operand headroom at each actual mixed-memory stage input.
The actual table B and actual output B are named by their generated traces. -/
def BiplexMixedNumericFrameHeadroom (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame : ℕ) : Prop :=
  ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
    1 < (biplexCoreStageParams p stage).inputBitWidth ∧
    ∀ j < 2 ^ p.FFTSize,
      BiplexMixedStageOperandHeadroom p q o x y shift t0 lane (stage - 1)
        (2 ^ p.FFTSize * frame + j)

/-- The physical generated FFT with hardcoded source shift masks has a
finite numeric budget under predecessor operand headroom. The source growth
cap and mask precedence determine the gain; actual ROM/root discrepancy
remains explicit and is not asserted small. -/
theorem fftBiplex_sem_hardcoded_shift_numeric_headroom_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p = true) (he : p.syncEnableDefault = true)
    (hh : p.hardcodeShifts = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (hqnearest : q.mode ≠ .truncate)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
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
    let ε := fun k => biplexMixedNumericFrameBudget c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame k dynamic
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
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
  let dynamic : ℕ → Bool := fun _ => false
  let ω := biplexForwardRoot p.FFTSize
  let εold := fun k => biplexMixedArithmeticBudget c q o
    (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame k ω
      (biplexSourceGain c dynamic)
  let εnew := fun k => biplexMixedNumericFrameBudget c q o
    (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame k dynamic
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplex_sem_hardcoded_shift_budget p d hn hname he hh hc q o hq ho
      fuel ins T tyShift v shift t0 frame j stream port hs hp H G ht hfit
  refine ⟨output, houtput, hty, ?_⟩
  have hlane : lane < c.nInputs := by
    have h := fbrOutputLane_lt p stream port hs hp
    simpa [lane, c, fftBiplexCoreParams] using h
  have hε : ∀ k, 1 ≤ k → k ≤ p.FFTSize → εold k ≤ εnew k := by
    intro k hk hN
    obtain ⟨hw, hframe⟩ := hhead k hk (by simpa [c, fftBiplexCoreParams] using hN)
    exact biplexMixedArithmeticBudget_le_numeric_frame c d q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame k dynamic
      hqnearest hk (by simpa [c, fftBiplexCoreParams] using hN)
      hw hlane hframe
  have hγ : ∀ k, 1 ≤ k → k ≤ p.FFTSize →
      0 ≤ biplexSourceGainBound c dynamic k := by
    intro k _ _
    unfold biplexSourceGainBound
    split_ifs <;> norm_num
  have hmono := biplexScaledBudget_mono_error
    (biplexSourceGainBound c dynamic) εold εnew p.FFTSize hγ hε
  exact le_trans hbound hmono

/-- A stable physical shift word, sampled after explicit control-fanout
startup, yields the same numeric budget with the real stage-bit schedule. -/
theorem fftBiplex_sem_constant_shift_numeric_headroom_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p = true) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (hqnearest : q.mode ≠ .truncate)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (word t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v (fun _ => word) (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (hfit : FbrInputFrameFit p v t0 frame)
    (hwarm : ∀ k, 1 ≤ k → k ≤ p.FFTSize → butterflyDynamicFanLatency
      (fftStageNButterfly (biplexCoreStageParams (fftBiplexCoreParams p) k)) ≤ t0)
    (hhead : BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams p) q o
      (fbrPacked p v false) (fbrPacked p v true) (fun _ => word) t0
      ((stream * (2 * p.nInputs) + port) / 2) frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let dynamic := biplexShiftWordSchedule word
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedNumericFrameBudget c q o (fbrPacked p v false)
      (fbrPacked p v true) (fun _ => word) t0 lane frame k dynamic
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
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
  let dynamic := biplexShiftWordSchedule word
  let ω := biplexForwardRoot p.FFTSize
  let εold := fun k => biplexMixedArithmeticBudget c q o
    (fbrPacked p v false) (fbrPacked p v true) (fun _ => word) t0 lane frame k ω
      (biplexSourceGain c dynamic)
  let εnew := fun k => biplexMixedNumericFrameBudget c q o
    (fbrPacked p v false) (fbrPacked p v true) (fun _ => word) t0 lane frame k dynamic
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplex_sem_constant_shift_budget p d hn hname he hc q o hq ho
      fuel ins T tyShift v word t0 frame j stream port hs hp H G ht hfit hwarm
  refine ⟨output, houtput, hty, ?_⟩
  have hlane : lane < c.nInputs := by
    have h := fbrOutputLane_lt p stream port hs hp
    simpa [lane, c, fftBiplexCoreParams] using h
  have hε : ∀ k, 1 ≤ k → k ≤ p.FFTSize → εold k ≤ εnew k := by
    intro k hk hN
    obtain ⟨hw, hframe⟩ := hhead k hk (by simpa [c, fftBiplexCoreParams] using hN)
    exact biplexMixedArithmeticBudget_le_numeric_frame c d q o
      (fbrPacked p v false) (fbrPacked p v true) (fun _ => word) t0 lane frame k dynamic
      hqnearest hk (by simpa [c, fftBiplexCoreParams] using hN)
      hw hlane hframe
  have hγ : ∀ k, 1 ≤ k → k ≤ p.FFTSize →
      0 ≤ biplexSourceGainBound c dynamic k := by
    intro k _ _
    unfold biplexSourceGainBound
    split_ifs <;> norm_num
  have hmono := biplexScaledBudget_mono_error
    (biplexSourceGainBound c dynamic) εold εnew p.FFTSize hγ hε
  exact le_trans hbound hmono

end Casper.FFT
