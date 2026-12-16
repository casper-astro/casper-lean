/- Source butterfly arithmetic after two operand histories have converged. -/
import CasperLean.Blocks.FftStageNSyncBramInitOperandHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbInitHistoryArithmetic (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (shift a b : ℕ → ℕ) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o a b t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o a b t
  else butterflyDynamicData (fftStageNButterfly p) q o
    (fun s => shift s / 2^(p.FFTStage-1)%2) a b t

/-- The source-selected arithmetic branch forgets earlier operand history
once its real add, optional mux, and conversion registers have passed. -/
theorem fsbInit_arithmetic_history (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (shift a₁ b₁ a₂ b₂ : ℕ → ℕ) (C T t : ℕ)
    (ha : ∀ s, C ≤ s → s≤T → a₁ s=a₂ s)
    (hb : ∀ s, C ≤ s → s≤T → b₁ s=b₂ s)
    (ht : t≤T) (hc : C+butterflySyncLatency (fftStageNButterfly p)≤t) :
    fsbInitHistoryArithmetic p q o shift a₁ b₁ t=fsbInitHistoryArithmetic p q o shift a₂ b₂ t := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hcut : C+butterflyPassAddL (fftStageNButterfly p)+1+
          (fftStageNButterfly p).convLatency≤t := by
        simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg,hh] at hc ⊢
        omega
      have he := fsbInitDynamic_suffix (fftStageNButterfly p) q o
        (fun s => shift s/2^(p.FFTStage-1)%2) a₁ b₁ a₂ b₂ C T t ha hb ht hcut
      simp [fsbInitHistoryArithmetic,hg,hh,he]
    · have hcut : C+butterflyPassAddL (fftStageNButterfly p)+
          (fftStageNButterfly p).convLatency≤t := by
        simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg,hh] at hc ⊢
        omega
      have he := fsbInitStatic_suffix (fftStageNButterfly p) q o a₁ b₁ a₂ b₂ C T t ha hb ht hcut
      simp [fsbInitHistoryArithmetic,hg,hh,he]
  · have hcut : C+butterflyPassAddL (fftStageNButterfly p)+
        (fftStageNButterfly p).convLatency≤t := by
      simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg] at hc ⊢
      omega
    have he := fsbInitGrowth_suffix (fftStageNButterfly p) q o a₁ b₁ a₂ b₂ C T t ha hb ht hcut
    simp [fsbInitHistoryArithmetic,hg,he]

end Casper.Blocks
