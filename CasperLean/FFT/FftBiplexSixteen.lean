/- Concrete sixteen-point source domains and physical input streams. -/
import CasperLean.FFT.FftBiplexShiftedRangeExamples
import CasperLean.FFT.BiplexShiftedGain

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The 16-point source generator satisfies every synchronous fixed-point
stage domain, including its actual memory choice at each of four depths. -/
theorem fftBiplexSixteen_core_domain :
    BiplexCoreSyncDomain (fftBiplexCoreParams fftBiplexSixteenShiftedP) := by
  constructor
  all_goals try decide
  intro k hk hN hr
  change k ≤ 4 at hN
  interval_cases k <;>
    norm_num [biplexCoreStageParams, fftStageNUsesBram, biplexCoreStageBram,
      fftBiplexCoreParams, fftBiplexSixteenShiftedP, fftBiplexBusNum,
      fftBiplexMultSpec] at hr

/-- The complete literal source wrapper succeeds with this 16-point core
and its actual synchronous unscrambler. -/
theorem fftBiplexSixteen_run_domain :
    FftBiplexRunDomain fftBiplexSixteenShiftedP :=
  fftBiplexRunDomain_sync fftBiplexSixteenShiftedP fftBiplexSixteen_core_domain
    (by decide) .roundInf .saturate rfl rfl

/-- All four half shifts are hardcoded, so the source ignores the dynamic
control word even while its fanout registers are filling. -/
theorem fftBiplexSixteen_shift_domain :
    BiplexCoreSyncShiftDomain (fftBiplexCoreParams fftBiplexSixteenShiftedP) {w := 4} := by
  constructor <;> intro k hk hN hg hh <;> change true = false at hh <;> contradiction

/-- Arbitrary raw physical words at the even and odd input ports. -/
def fftBiplexSixteenValues (x : Bool → ℕ → ℕ) : Bool → ℕ → ℕ → TV :=
  fun odd _ t => ⟨{w := 36}, x odd t⟩

/-- Physical order is sync, unused dynamic shift, even word and odd word.
The Boolean reset stream may contain arbitrary earlier pulses. -/
def fftBiplexSixteenInputs (x : Bool → ℕ → ℕ) (rst : ℕ → Bool)
    (T : ℕ) : Array FbrStream :=
  #[(Array.range (T + 1)).map fun t => some (syncTV (rst t)),
    (Array.range (T + 1)).map fun _ => some ⟨{w := 4}, 0⟩,
    (Array.range (T + 1)).map fun t => some ⟨{w := 36}, x false t⟩,
    (Array.range (T + 1)).map fun t => some ⟨{w := 36}, x true t⟩]

/-- The actual physical ports meet the full finite-prefix contract for any
Boolean reset history and any raw input words. -/
theorem fftBiplexSixteen_input_prefix (x : Bool → ℕ → ℕ) (rst : ℕ → Bool)
    (T : ℕ) :
    FftBiplexPhysicalPrefix fftBiplexSixteenShiftedP
      (fftBiplexSixteenInputs x rst T) T {w := 4}
      (fftBiplexSixteenValues x) (fun _ => 0) rst := by
  constructor
  · intro t ht
    simp [fftBiplexSixteenInputs, show t < T + 1 by omega]
  · intro t ht
    simp [fftBiplexSixteenInputs, show t < T + 1 by omega]
  · intro odd j hj t ht
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst j
    cases odd <;>
      simp [fftBiplexSixteenInputs, fftBiplexSixteenValues, fftBiplexSixteenShiftedP,
        fbrDataPort, fbrBusSource, show t < T + 1 by omega]
  · intro odd j hj t ht
    rfl

/-- The full source reference scale is exactly one sixteenth, for any
dynamic reference stream. -/
theorem fftBiplexSixteen_scale (dynamic : ℕ → Bool) :
    (1 / 2 : ℂ) ^
      (biplexSourceShiftCount (fftBiplexCoreParams fftBiplexSixteenShiftedP)
        dynamic fftBiplexSixteenShiftedP.FFTSize) = 1 / 16 := by
  have hcount := biplexShiftedGain_count
    (fftBiplexCoreParams fftBiplexSixteenShiftedP)
    (by decide) (by decide)
    (by intro stage hs hN; change stage ≤ 4 at hN; interval_cases stage <;> decide)
    dynamic fftBiplexSixteenShiftedP.FFTSize (by decide)
  rw [hcount]
  norm_num [fftBiplexSixteenShiftedP]

end Casper.FFT
