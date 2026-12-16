/- A concrete eight-point generated FFT with a complete source-domain witness.
All three stages use hardcoded divide-by-two; numerical ROM error remains
explicit in the physical output budget. No simulation is used as a proof. -/
import CasperLean.FFT.FftBiplexShiftCorrectness
import CasperLean.Blocks.FftBiplexSyncValues

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- One stream of two 18+18-bit complex inputs, eight-point transform, with
source hardcoded half shifts at every stage. Other masks use their declared values. -/
def fftBiplexEightP : FftBiplexP :=
  {FFTSize:=3,hardcodeShifts:=true,shiftSchedule:=[1,1,1]}

/-- Every generator/domain condition is proved for this concrete configuration. -/
theorem fftBiplexEight_core_domain : BiplexCoreSyncDomain (fftBiplexCoreParams fftBiplexEightP) := by
  constructor
  all_goals try decide
  intro k hk hN hr
  change k≤3 at hN
  interval_cases k <;>
    norm_num [biplexCoreStageParams,fftStageNUsesBram,biplexCoreStageBram,
      fftBiplexCoreParams,fftBiplexEightP,fftBiplexBusNum,fftBiplexMultSpec] at hr

/-- Source masks establish the actual core and unscrambler initializers. -/
theorem fftBiplexEight_run_domain : FftBiplexRunDomain fftBiplexEightP :=
  fftBiplexRunDomain_sync fftBiplexEightP fftBiplexEight_core_domain (by decide)
    .roundInf .saturate rfl rfl

/-- This source mode does not consume the dynamic shift selector. -/
theorem fftBiplexEight_shift_domain :
    BiplexCoreSyncShiftDomain (fftBiplexCoreParams fftBiplexEightP) {w:=3} := by
  constructor <;> intro k hk hN hg hh <;> change true=false at hh <;> contradiction

/-- Arbitrary physical data words for the two input polarizations. -/
def fftBiplexEightValues (x : Bool → ℕ → ℕ) : Bool → ℕ → ℕ → TV :=
  fun odd _ t => ⟨{w:=36},x odd t⟩

/-- Actual physical input port order: sync, unused shift, even data, odd data. -/
def fftBiplexEightInputs (x : Bool → ℕ → ℕ) (T t0 : ℕ) : Array FbrStream :=
  #[(Array.range (T+1)).map fun t => some (syncTV (syncImpulse t0 t)),
    (Array.range (T+1)).map fun _ => some ⟨{w:=3},0⟩,
    (Array.range (T+1)).map fun t => some ⟨{w:=36},x false t⟩,
    (Array.range (T+1)).map fun t => some ⟨{w:=36},x true t⟩]

/-- The explicit physical streams satisfy the full wrapper input contract. -/
theorem fftBiplexEight_input_prefix (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    FftBiplexPhysicalPrefix fftBiplexEightP (fftBiplexEightInputs x T t0) T {w:=3}
      (fftBiplexEightValues x) (fun _ => 0) (syncImpulse t0) := by
  constructor
  · intro t ht
    simp [fftBiplexEightInputs,show t<T+1 by omega]
  · intro t ht
    simp [fftBiplexEightInputs,show t<T+1 by omega]
  · intro odd j hj t ht
    have hj0 : j=0 := by change j<1 at hj; omega
    subst j
    cases odd <;>
      simp [fftBiplexEightInputs,fftBiplexEightValues,fftBiplexEightP,fbrDataPort,fbrBusSource,
        show t<T+1 by omega]
  · intro odd j hj t ht
    rfl

/-- The three actual source half shifts give exactly one eighth DFT scaling. -/
theorem fftBiplexEight_scale :
    (1/2 : ℂ)^(biplexSourceShiftCount (fftBiplexCoreParams fftBiplexEightP)
      (fun _ => false) fftBiplexEightP.FFTSize)=1/8 := by
  norm_num [biplexSourceShiftCount,biplexSourceDown,biplexCoreStageParams,biplexCoreStageGrowth,
    biplexCoreStageDownshift,fftBiplexCoreParams,fftBiplexEightP]

/-- Explicit signed 18-bit real and imaginary interpretation of a port word. -/
def fftBiplexEightDecode (bits : ℕ) : ℂ := biplexPackedComplex 1 18 17 bits 0

/-- The source-operation error budget for this concrete configuration. -/
noncomputable def fftBiplexEightBudget (x : Bool → ℕ → ℕ) (t0 frame : ℕ) : ℝ :=
  let p := fftBiplexEightP
  let c := fftBiplexCoreParams p
  let gain := biplexSourceGain c (fun _ => false)
  biplexScaledBudget (biplexSourceGainBound c (fun _ => false))
    (fun k => biplexMixedArithmeticBudget c .roundInf .saturate
      (fbrPacked p (fftBiplexEightValues x) false) (fbrPacked p (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 frame k (biplexForwardRoot 3) gain) 3

/-- For every fitted input frame, either actual physical output of this
generated eight-point FFT differs from one eighth of that polarization's
forward DFT by at most its explicit source arithmetic budget. All generator,
name, shift-tree and physical-input obligations are discharged here. No
ideal-ROM or small-error claim is added. -/
theorem fftBiplexEight_sem_forward_dft_budget (fuel T t0 frame : ℕ)
    (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val ≤ T) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?)).getD none=some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          fftBiplexEightBudget x t0 frame := by
  have hf : FbrInputFrameFit fftBiplexEightP (fftBiplexEightValues x) t0 frame := by
    intro pol k n hk hn
    exact hfit pol n hn
  have hb := fftBiplex_sem_hardcoded_shift_budget fftBiplexEightP fftBiplexEight_core_domain
    (by decide) (by decide) rfl rfl (by simp [fftBiplexEightP]) .roundInf .saturate rfl rfl
    fuel (fftBiplexEightInputs x T t0) T {w:=3} (fftBiplexEightValues x) (fun _ => 0)
    t0 frame j 0 (if odd then 1 else 0) (by decide) (by cases odd <;> decide)
    (fftBiplexEight_input_prefix x T t0) fftBiplexEight_shift_domain ht hf
  dsimp only at hb
  simp only [fftBiplexEight_scale] at hb
  cases odd <;>
    simpa [fftBiplexEightP,fftBiplexEightValues,fftBiplexEightBudget,
      fbrInputWordComplex,fftBiplexEightDecode,fbrOutputDecode,fftBiplexOutputBits,
      fftBiplexBinPt,fftBiplexCoreParams,biplexCoreBinPt,Nat.add_assoc] using hb

/-- The same concrete generated circuit emits exactly one physical sync pulse,
one clock before its first natural-bin frame, independently of data bits. -/
theorem fftBiplexEight_sem_sync (fuel T t0 t : ℕ) (x : Bool → ℕ → ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[0]?.bind
      (·[t]?)).getD none=
      some (syncTV (decide (t=fbrOutputFrameStart fftBiplexEightP t0-1))) := by
  exact fftBiplex_sem_sync_frame_marker fftBiplexEightP fftBiplexEight_core_domain
    (by decide) rfl (by simp [fftBiplexEightP]) .roundInf .saturate rfl rfl
    fuel (fftBiplexEightInputs x T t0) T {w:=3} (fftBiplexEightValues x) (fun _ => 0)
    t0 (fftBiplexEight_input_prefix x T t0) fftBiplexEight_shift_domain t ht

end Casper.FFT
