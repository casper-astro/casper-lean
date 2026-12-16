/- Physical FFT error bounds with headroom derived from finite input norms. -/
import CasperLean.FFT.BiplexRangeInduction
import CasperLean.FFT.FftBiplexHeadroomMax

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Format/control inequalities and a norm bound on the original physical
input frame suffice for all actual mixed-memory operand headroom conditions. -/
theorem fbrMixedFrameHeadroom_of_range (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane frame : ℕ) (γ R : ℕ → ℝ)
    (hq : q.mode ≠ .truncate) (hl : lane < fftBiplexBusNum p)
    (hfit : FbrInputFrameFit p v t0 frame)
    (C : BiplexMixedRangeConditions (fftBiplexCoreParams p) shift t0 frame γ R)
    (hinput : ∀ j < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v lane t0 pol (2 ^ p.FFTSize * frame + j)‖ ≤ R 0) :
    BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams p) q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame := by
  have hzero : ∀ j < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖biplexMixedObservedComplex (fftBiplexCoreParams p) q o
        (fbrPacked p v false) (fbrPacked p v true) shift t0 lane 0
        (2 ^ p.FFTSize * frame + j) pol‖ ≤ R 0 := by
    intro j hj pol hp
    rw [fbrMixedObserved_zero]
    rw [fbrPhysicalComplex_eq_inputWord p hc v lane t0 pol
      (2 ^ p.FFTSize * frame + j) hl (by
        intro odd k hk
        simpa only [Nat.add_assoc] using hfit odd k j hk hj)]
    exact hinput j hj pol hp
  have H := biplexMixedRangeConditions_headroom (fftBiplexCoreParams p) d q o
    (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame γ R hq hl C hzero
  intro stage hs hN
  have he : stage - 1 + 1 = stage := Nat.sub_add_cancel hs
  have hk : stage - 1 + 1 ≤ (fftBiplexCoreParams p).FFTSize := by omega
  refine ⟨?_, ?_⟩
  · simpa only [he] using C.widths (stage - 1) hk
  · exact H (stage - 1) hk

/-- The actual physical FFT obeys the finite maximum error budget from
external input norms and source format/control inequalities. Intermediate
operand headroom is derived by induction across the actual source stages. -/
theorem fftBiplex_sem_hardcoded_shift_input_norm_budget (p : FftBiplexP)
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
    (γ R : ℕ → ℝ)
    (C : BiplexMixedRangeConditions (fftBiplexCoreParams p) shift t0 frame γ R)
    (hinput : ∀ k < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v ((stream * (2 * p.nInputs) + port) / 2) t0 pol
        (2 ^ p.FFTSize * frame + k)‖ ≤ R 0) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let dynamic := fun _ => false
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedNumericFrameMax c q o (fbrPacked p v false)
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
  apply fftBiplex_sem_hardcoded_shift_numeric_headroom_max p d hn hname he hh hc q o
    hqnearest hq ho fuel ins T tyShift v shift t0 frame j stream port hs hp H G ht hfit
  exact fbrMixedFrameHeadroom_of_range p d hc q o v shift t0
    ((stream * (2 * p.nInputs) + port) / 2) frame γ R hqnearest
    (fbrOutputLane_lt p stream port hs hp) hfit C hinput

/-- The actual physical FFT obeys the finite maximum error budget from
external input norms and source format/control inequalities. Intermediate
operand headroom is derived by induction across the actual source stages. -/
theorem fftBiplex_sem_constant_shift_input_norm_budget (p : FftBiplexP)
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
    (γ R : ℕ → ℝ)
    (C : BiplexMixedRangeConditions (fftBiplexCoreParams p) (fun _ => word) t0 frame γ R)
    (hinput : ∀ k < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v ((stream * (2 * p.nInputs) + port) / 2) t0 pol
        (2 ^ p.FFTSize * frame + k)‖ ≤ R 0) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let dynamic := biplexShiftWordSchedule word
    let ω := biplexForwardRoot p.FFTSize
    let ε := fun k => biplexMixedNumericFrameMax c q o (fbrPacked p v false)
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
  apply fftBiplex_sem_constant_shift_numeric_headroom_max p d hn hname he hc q o
    hqnearest hq ho fuel ins T tyShift v word t0 frame j stream port hs hp H G ht hfit hwarm
  exact fbrMixedFrameHeadroom_of_range p d hc q o v (fun _ => word) t0
    ((stream * (2 * p.nInputs) + port) / 2) frame γ R hqnearest
    (fbrOutputLane_lt p stream port hs hp) hfit C hinput

end Casper.FFT
