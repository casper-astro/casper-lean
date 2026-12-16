/- Static ROM and rounding budget for the actual source-initialized FFT. -/
import CasperLean.FFT.FftBiplexInitHeadroomMax
import CasperLean.FFT.BiplexShiftedTotalBudget

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual initialized FFT obeys a static coefficient/rounding budget
from original physical input norms and one explicit source-format radius.
Every stage shifts once, so the reference is the forward DFT scaled by 2^-N.
The bound contains only actual generated coefficient discrepancies, the source
format and the input magnitude allowance; it contains no observed internal
operand or converter residual. Arbitrary initial RAM words and earlier reset
pulses remain allowed, with the explicit source warmup and late marker. -/
theorem fftBiplexInitSource_sem_shifted_static_rom_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hname : fftBiplexDataNamesUnique p = true) (he : p.syncEnableDefault = true)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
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
    (r : ℝ) (hr0 : 0 ≤ r) (hw : 1 < p.inputBitWidth)
    (hradius : r ≤ biplexShiftedInputRadius (fftBiplexCoreParams p))
    (hinput : ∀ k < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v ((stream * (2 * p.nInputs) + port) / 2) t0 pol
        (2 ^ p.FFTSize * frame + k)‖ ≤ r) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let ω := biplexForwardRoot p.FFTSize
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
        (·[fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val]?)).getD none =
          some output ∧
      output.ty = {w := 2 * fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits -
        (1 / 2 : ℂ) ^ p.FFTSize *
          dft (2 ^ p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2 ^ p.FFTSize * frame + n)) j.val‖ ≤
        ((3 * (p.FFTSize : ℝ) - 1) / 2) * ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range (p.FFTSize - 2),
            biplexShiftedCoefficientMax c (k + 3) * biplexShiftedRange c r (k + 2) := by
  let c := fftBiplexCoreParams p
  let lane := (stream * (2 * p.nInputs) + port) / 2
  have hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits := by simp [hfixed]
  have safe : BiplexShiftedRangeSafe c r :=
    (biplexShiftedRangeSafe_iff_radius c r).2 ⟨hr0,hw,hradius⟩
  have hl : lane < fftBiplexBusNum p := fbrOutputLane_lt p stream port hs hp
  have hhead := fbrMixedFrameHeadroom_of_shifted_range p d hn hfixed hh hall hc q o v
    shift t0 lane frame r hqnearest hl hfit safe hinput
  obtain ⟨output,houtput,hty,hbound⟩ :=
    fftBiplexInitSource_sem_hardcoded_shift_numeric_headroom_max_history p d plan hn hname
      he hh hc q o hqnearest hq ho fuel ins T tyShift v shift rst t0 frame j stream port
      hs hp H G warm hr ht hfit hhead
  refine ⟨output,houtput,hty,?_⟩
  have hfixed' : c.bitgrowth = false := hfixed
  have hh' : c.hardcodeShifts = true := hh
  have hall' : ∀ stage, 1 ≤ stage → stage ≤ c.FFTSize →
      c.shiftSchedule.getD (stage - 1) 0 = 1 := hall
  rw [biplexShiftedGain_count c hfixed' hh' hall' (fun _ => false) p.FFTSize (Nat.le_refl _)] at hbound
  rw [biplexShiftedGain_budget_sum c hfixed' hh' hall' (fun _ => false) _ p.FFTSize (Nat.le_refl _)] at hbound
  rw [←biplexShiftedStageBudget_sum c r p.FFTSize (by omega)]
  apply hbound.trans
  apply Finset.sum_le_sum
  intro k hk
  have hkN : k + 1 ≤ p.FFTSize := by have := Finset.mem_range.mp hk; omega
  exact fbrMixedNumericFrameMax_le_shiftedStageBudget p d hn hfixed hh hall q o v shift t0 lane frame
    (k + 1) (fun _ => false) r safe hqnearest hl hfit hinput (by omega) hkN

end Casper.FFT
