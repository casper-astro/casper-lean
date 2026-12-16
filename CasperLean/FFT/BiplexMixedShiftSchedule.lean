/- Source reference scaling derived from stable physical shift words. -/
import CasperLean.FFT.BiplexMixedBudget
import CasperLean.FFT.BiplexLocalWords

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage-indexed shift bits of one physical control word. Source growth and
hardcoded masks still take priority through `biplexSourceDown`. -/
def biplexShiftWordSchedule (word stage : ℕ) : Bool :=
  decide (word / 2^(stage-1) % 2 = 1)

/-- Either selected memory path begins its complete frame after the marker. -/
theorem biplexMixedFrameStart_ge (p : FftStageNP) (t0 : ℕ) :
    t0 ≤ biplexMixedFrameStart p t0 := by
  cases h : fftStageNUsesBram p <;>
    simp only [biplexMixedFrameStart,h,Bool.false_eq_true,↓reduceIte,fsbFrameStart,fsdFrameStart] <;>
    omega

/-- With a stable physical shift word, after its own fanout registers fill,
the actual source control is exactly the corresponding stage bit. The startup
condition is a clock inequality, not an assumed arithmetic-stage equality. -/
theorem biplexMixedStageControl_const (p : BiplexCoreP) (word t0 k index : ℕ)
    (hwarm : butterflyDynamicFanLatency
      (fftStageNButterfly (biplexCoreStageParams p (k+1))) ≤ t0) :
    biplexMixedStageControl p (fun _ => word) t0 k index = word / 2^k % 2 := by
  let sp := biplexCoreStageParams p (k+1)
  have hstart := biplexMixedFrameStart_ge sp (t0+biplexCoreSyncLatency p k)
  dsimp only [sp] at hstart
  unfold biplexMixedStageControl
  rw [biplexLocalShift_after _ _ _ (by omega)]
  simp [biplexCoreStageParams]

/-- The reference schedule extracted from a stable input word agrees with the
actual gain, including source growth and hardcoded-mask precedence. -/
theorem biplexMixedStageScale_const (p : BiplexCoreP) (word t0 k index : ℕ)
    (hwarm : butterflyDynamicFanLatency
      (fftStageNButterfly (biplexCoreStageParams p (k+1))) ≤ t0) :
    biplexMixedStageScale p (fun _ => word) t0 k index =
      biplexSourceGain p (biplexShiftWordSchedule word) (k+1) := by
  apply biplexMixedStageScale_eq_reference
  intro _ _
  rw [biplexMixedStageControl_const p word t0 k index hwarm]
  simp [biplexShiftWordSchedule]

/-- Hardcoded source shifts never depend on the physical dynamic-control
stream, including while that stream's fanout is still filling. -/
theorem biplexMixedStageScale_hardcoded (p : BiplexCoreP)
    (hh : p.hardcodeShifts=true) (dynamic : ℕ → Bool) (shift : ℕ → ℕ)
    (t0 k index : ℕ) :
    biplexMixedStageScale p shift t0 k index=biplexSourceGain p dynamic (k+1) := by
  apply biplexMixedStageScale_eq_reference
  intro _ hfalse
  change p.hardcodeShifts=false at hfalse
  simp [hh] at hfalse

/-- Once source scaling matches, the only local residual terms are the real
twiddle discrepancy and the real output converter. -/
theorem biplexMixedScaledResidual_matching (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs)
    (hs : biplexMixedStageScale p shift t0 k index=gain (k+1)) :
    biplexScaledObservedResidual p.FFTSize ω gain
      (biplexMixedObservedComplex p q o x y shift t0 lane) (k+1) index port=
      gain (k+1)*(if port=0 then biplexMixedStageTwiddleError p q o x y shift t0 lane k index ω
        else -biplexMixedStageTwiddleError p q o x y shift t0 lane k index ω)+
        biplexMixedStageOutputError p q o x y shift t0 lane k index port := by
  rw [biplexMixedScaledResidual_source p q o x y shift t0 lane k index port ω gain hw hb hp hl]
  rw [hs]
  simp

/-- The existing source error envelope loses its gain-mismatch term when the
reference equals the sampled physical scale. -/
theorem biplexMixedStageErrorEnvelope_matching (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hs : biplexMixedStageScale p shift t0 k index=gain (k+1)) :
    biplexMixedStageErrorEnvelope p q o x y shift t0 lane k index port ω gain=
      ‖gain (k+1)‖ * ‖biplexMixedStageTwiddleError p q o x y shift t0 lane k index ω‖+
        ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖ := by
  unfold biplexMixedStageErrorEnvelope
  dsimp only
  rw [hs]
  split_ifs <;> simp only [sub_self,zero_mul,norm_zero,zero_add,norm_mul,norm_neg]

/-- Finite arithmetic-only budget: actual twiddle error and actual converter
error, with no scaling-mismatch allowance. It is not a small-error assertion. -/
noncomputable def biplexMixedArithmeticBudget (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage : ℕ) (ω : ℂ) (gain : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range (2^p.FFTSize), ∑ port ∈ Finset.range 2,
    (‖gain stage‖ * ‖biplexMixedStageTwiddleError p q o x y shift t0 lane (stage-1)
      (2^p.FFTSize*frame+j) ω‖+
      ‖biplexMixedStageOutputError p q o x y shift t0 lane (stage-1)
        (2^p.FFTSize*frame+j) port‖)

/-- A stable physical control word removes scaling mismatch throughout the
whole finite source frame, without assumptions about ROM or conversion error. -/
theorem biplexMixedFrameBudget_const (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (word t0 lane frame stage : ℕ) (ω : ℂ) (hk : 1 ≤ stage)
    (hwarm : butterflyDynamicFanLatency
      (fftStageNButterfly (biplexCoreStageParams p stage)) ≤ t0) :
    biplexMixedFrameBudget p q o x y (fun _ => word) t0 lane frame stage ω
        (biplexSourceGain p (biplexShiftWordSchedule word))=
      biplexMixedArithmeticBudget p q o x y (fun _ => word) t0 lane frame stage ω
        (biplexSourceGain p (biplexShiftWordSchedule word)) := by
  have he : stage-1+1=stage := by omega
  unfold biplexMixedFrameBudget biplexMixedArithmeticBudget
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro port _
  have hs := biplexMixedStageScale_const p word t0 (stage-1) (2^p.FFTSize*frame+j)
    (by simpa only [he] using hwarm)
  simpa only [he] using biplexMixedStageErrorEnvelope_matching p q o x y (fun _ => word)
    t0 lane (stage-1) (2^p.FFTSize*frame+j) port ω
    (biplexSourceGain p (biplexShiftWordSchedule word)) hs

/-- Hardcoded masks remove gain mismatch across the frame without requiring
any startup or stability condition on the unused dynamic-control input. -/
theorem biplexMixedFrameBudget_hardcoded (p : BiplexCoreP) (hh : p.hardcodeShifts=true)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (dynamic : ℕ → Bool)
    (t0 lane frame stage : ℕ) (ω : ℂ) (hk : 1 ≤ stage) :
    biplexMixedFrameBudget p q o x y shift t0 lane frame stage ω (biplexSourceGain p dynamic)=
      biplexMixedArithmeticBudget p q o x y shift t0 lane frame stage ω (biplexSourceGain p dynamic) := by
  have he : stage-1+1=stage := by omega
  unfold biplexMixedFrameBudget biplexMixedArithmeticBudget
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro port _
  simpa only [he] using biplexMixedStageErrorEnvelope_matching p q o x y shift
    t0 lane (stage-1) (2^p.FFTSize*frame+j) port ω (biplexSourceGain p dynamic)
    (biplexMixedStageScale_hardcoded p hh dynamic shift t0 (stage-1) _)

/-- Only the real stages up to the requested output contribute to a budget. -/
theorem biplexScaledBudget_congr (γ ε δ : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ N → ε k=δ k) :
    biplexScaledBudget γ ε N=biplexScaledBudget γ δ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [biplexScaledBudget,biplexScaledBudget,ih (fun k hk hN => h k hk (by omega)),
      h (N+1) (by omega) (by omega)]

end Casper.FFT
