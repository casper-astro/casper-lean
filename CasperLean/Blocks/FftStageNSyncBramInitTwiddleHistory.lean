/- Actual twiddle results after data and reset histories have converged. -/
import CasperLean.Blocks.FftStageNSyncBramInitFrameHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- The original stage-two twiddle applies the same delayed source operand
and physical phase selector after a common reset; its saturating endpoint is
preserved by the exact source operation. -/
theorem fsbInit_stageTwoB_history (p : ButterflyP) (ha : p.async=false)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (b₁ b₂ : ℕ → ℕ) (r₁ r₂ : ℕ → Bool) (C R T t : ℕ)
    (hb : ∀ s, C ≤ s → s≤T → b₁ s=b₂ s)
    (hr : ∀ s, R ≤ s → s≤T → r₁ s=r₂ s) (hp : r₁ R=true)
    (ht : t≤T) (hc : max C (R+1)+butterflyStageTwoLatency p≤t) :
    butterflyStageTwoB p b₁ r₁ t=butterflyStageTwoB p b₂ r₂ t := by
  let L := butterflyStageTwoLatency p
  let M := twiddleStageTwoMca (butterflyTwiddleParams p)
  have hL : L=p.bramLatency+M := by
    simp [L,M,butterflyStageTwoLatency,twiddleStageTwoLatency,twiddleStageTwoMca,butterflyTwiddleParams]
  have hl' : L≤t := by omega
  have hdata := hb (t-L) (by omega) (by omega)
  have hsel := fsbInit_stageTwo_select_after_reset (butterflyTwiddleParams p)
    (by simpa [butterflyTwiddleParams] using ha) r₁ r₂ R T (t-M) hr hp (by omega) (by
      simp [butterflyTwiddleParams]; omega)
  rw [butterflyStageTwoB_after p b₁ r₁ hm hl t hl',
    butterflyStageTwoB_after p b₂ r₂ hm hl t hl']
  simp [hsel,hdata,L,M,twiddleStageTwoNegNow,busNegateOutput,busNegateLaneValue,delayed]

/-- The table multiplier and converter consume the same settled data sample
and the same real machine coefficient after the common reset. -/
theorem fsbInit_table_output_history (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage≤p.FFTSize) (q : BusConvertQuant) (o : Ovf)
    (b₁ b₂ : ℕ → TV) (r₁ r₂ : ℕ → Bool) (C R T t : ℕ)
    (hb : ∀ s, C ≤ s → s≤T → (b₁ s).bits=(b₂ s).bits)
    (hr : ∀ s, R ≤ s → s≤T → r₁ s=r₂ s) (hp : r₁ R=true)
    (ht : t≤T) (hc : max C (R+1)+tgTableLatency p≤t) :
    tgTableOutput p stage q o b₁ r₁ (fun _ => false) t=
      tgTableOutput p stage q o b₂ r₂ (fun _ => false) t := by
  let s := t-tgTableLatency p
  have hdata : C ≤ s := by dsimp [s]; omega
  have hphase : R+1 ≤ s := by dsimp [s]; omega
  have hst : s ≤ T := by dsimp [s]; omega
  have hct : s+tgTableCoeffLatency p≤T := by
    have hcl : tgTableCoeffLatency p≤tgTableLatency p := by simp [tgTableLatency]; omega
    have hsl : s+tgTableLatency p=t := by dsimp [s]; omega
    omega
  have hcoef := fsbInit_coeff_value_after_reset (twiddleGeneralCoeffParams p)
    (by simpa [twiddleGeneralCoeffParams] using ha) stage hs (by simpa [twiddleGeneralCoeffParams] using hf)
    r₁ r₂ R T (s+tgTableCoeffLatency p) hr hp hct (by
      simp [coeffGenStageLatency_eq,twiddleGeneralCoeffParams,tgTableCoeffLatency]; omega)
  rw [show t=s+tgTableLatency p by dsimp [s]; omega,fsbTable_sample,fsbTable_sample]
  change _ = _
  simp [tgTableCoefficient,hb s hdata hst,hcoef]

end Casper.Blocks
