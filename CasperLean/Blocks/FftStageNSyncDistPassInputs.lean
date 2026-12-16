/- The source's first-stage pass-through child, with actual commutator inputs. -/
import CasperLean.Blocks.FftStageNSyncDistTableOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage one needs no coefficient-table configuration restriction. -/
structure FftStageNSyncDistPassDomain (p : FftStageNP) : Prop where
  stage_one : p.FFTStage=1
  fft_pos : 0<p.FFTSize
  inputs_pos : 0<p.nInputs
  input_width_pos : 0<p.inputBitWidth
  input_bp : fftStageNBinPt p ≤ p.inputBitWidth
  synchronous : p.async=false
  distributed : fftStageNUsesBram p=false
  fixed_point : p.floatingPoint=false

/-- The pass-through stage needs presence and width, but no raw data fit. -/
structure FftStageNSyncDistPassPrefix (p : FftStageNP) (ins : Array FSDStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))

theorem fsdPass_type (p : FftStageNP) (d : FftStageNSyncDistPassDomain p) :
    (fftStageNButterfly p).twiddleType="twiddle_pass_through" := by
  simp [fftStageNButterfly,ButterflyP.twiddleType,fftStageNCoeffs,d.stage_one]

/-- Original pass-through child binding, using its actual runner. -/
theorem fsdPass_subSem (p : FftStageNP) (d : FftStageNSyncDistPassDomain p) :
    subSem (twiddle (fftStageNButterfly p).twiddleType (butterflyTwiddleParams (fftStageNButterfly p)))=
      .ok butterflyPassTwSem := by
  rw [fsdPass_type p d]
  have h := twiddlePassThrough_subSem (butterflyTwiddleParams (fftStageNButterfly p)) d.inputs_pos
  rw [show (butterflyTwiddleParams (fftStageNButterfly p)).async=false from d.synchronous] at h
  exact h

/-- Stage-one generation discharges every child initializer from the source masks. -/
theorem fftStageN_sync_dist_pass_generate (p : FftStageNP) (d : FftStageNSyncDistPassDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsdRaw (fftStageNSyncDistResolved p)) := by
  have hbf := butterfly_generate_clean (fftStageNButterfly p) d.synchronous (by change p.nInputs≠0; have := d.inputs_pos; omega)
    (by change p.FFTSize≠0; have := d.fft_pos; omega) (by rw [fsdPass_type p d]; decide) butterflyPassTwSem (fsdPass_subSem p d)
    q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q)
    (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow _ q o)
  have hd := busDelayComplex_generate (List.replicate p.nInputs p.inputBitWidth) (fftStageNDepth p) false true
  rw [←fsdDelayParams_eq p d.synchronous] at hd
  exact fftStageN_sync_dist_generate p (by have := d.inputs_pos; omega) (by have := d.fft_pos; omega)
    (by rw [d.stage_one]; omega) (by rw [d.stage_one]; exact d.fft_pos) d.synchronous d.distributed d.fixed_point
    _ _ _ hd (syncDelay_eq _) hbf

theorem fftStageN_sync_dist_pass_sem (p : FftStageNP) (d : FftStageNSyncDistPassDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSDStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [fftStageN_sync_dist_pass_generate p d q o hq ho]
  exact fsdRaw_run _ _ _

/-- The actual pass-through child preserves both already-commutated data words. -/
theorem fsdPass_input_prefix (p : FftStageNP) (d : FftStageNSyncDistPassDomain p) (q o : ℤ)
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPassPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o butterflyPassTwSem (fsdButterflyInputs p ins T) T
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsdDataA p x y rst) (fsdDataB p x y rst) := by
  refine ⟨rfl,?_,?_,?_⟩
  · rw [butterflyArithmeticBWidth,fsdPass_type p d]
    simp [fsdPackedWidth,fftStageNButterfly]
  · intro s hs
    rw [butterflyPassTwiddle_sample _ _ _ _ _ _ 0 (by omega) hs]
    simpa [fsdButterflyInputs] using fsdDelay1_value p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs
  · intro s hs
    rw [butterflyPassTwiddle_sample _ _ _ _ _ _ 1 (by omega) hs]
    simpa [fsdButterflyInputs] using fsdDmux0_value p d.synchronous d.inputs_pos d.input_width_pos ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs

/-- Arbitrary Boolean reset pulses retain the true enclosing countdown semantics. -/
theorem fsdPass_sync_prefix (p : FftStageNP) (q o : ℤ) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hr : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))) :
    ∀ s ≤ T, ((butterflyRunTwiddle (fftStageNButterfly p) q o butterflyPassTwSem
      (fsdButterflyInputs p ins T) T)[2]?.bind (·[s]?)).getD none=some (syncTV (fsdSync p rst s)) := by
  intro s hs
  rw [butterflyPassTwiddle_sample _ _ _ _ _ _ 2 (by omega) hs]
  exact fsdButterflyInputs_sync p ins T rst hr s hs

end Casper.Blocks
