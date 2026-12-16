import CasperLean.Generated.EmittedCoefficients

namespace Casper.Generated
open Casper.FFT Casper.Blocks Casper.Fixed
set_option maxRecDepth 8192

/-- Two signed BP17 components after the shared address and saturating sign logic. -/
def sixteenComponents (a : Fin 8) : ℤ × ℤ :=
  let p := {fftBiplexEightResolvedCosinP with tableBits := 3}
  let value q := ofBits true 18 (cosinRunSharedResolvedLookup p
    (sixteenStage4.getD #[]) q a.val)
  (value false,value true)

private def components : Array (ℤ × ℤ) :=
  #[(131071,0),(121095,-50159),(92682,-92682),(50159,-121095),
    (0,-131071),(-50159,-121095),(-92682,-92682),(-121095,-50159)]

theorem sixteenComponents_table (a : Fin 8) : sixteenComponents a = components.getD a.val (0,0) := by
  unfold sixteenComponents
  rw [sixteenStage4_eq]
  fin_cases a <;> decide

private theorem radical_bounds :
    (92681:ℝ) ≤ 65536 * Real.sqrt 2 ∧ 65536 * Real.sqrt 2 ≤ 92683 ∧
    121094 ≤ 65536 * Real.sqrt (2+Real.sqrt 2) ∧ 65536 * Real.sqrt (2+Real.sqrt 2) ≤ 121096 ∧
    50158 ≤ 65536 * Real.sqrt (2-Real.sqrt 2) ∧ 65536 * Real.sqrt (2-Real.sqrt 2) ≤ 50160 := by
  have lo : (14142135/10000000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi : Real.sqrt 2 ≤ (14142136/10000000 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have a : (121094/65536 : ℝ) ≤ Real.sqrt (2+Real.sqrt 2) := Real.le_sqrt_of_sq_le (by linarith)
  have b : Real.sqrt (2+Real.sqrt 2) ≤ (121096/65536 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have c : (50158/65536 : ℝ) ≤ Real.sqrt (2-Real.sqrt 2) := Real.le_sqrt_of_sq_le (by linarith)
  have d : Real.sqrt (2-Real.sqrt 2) ≤ (50160/65536 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

noncomputable def sixteenEmittedPhase (a : Fin 8) : ℂ :=
  ⟨((sixteenComponents a).1:ℝ)/131072, ((sixteenComponents a).2:ℝ)/131072⟩

/-- All reachable phase pins in the last-stage leaf of the emitted 16-point design.
The endpoint includes the generator's one-LSB clipping of +1. -/
theorem sixteen_phase_error (a : Fin 8) :
    ‖sixteenEmittedPhase a -
      (⟨Real.cos (a.val*Real.pi/8),-Real.sin (a.val*Real.pi/8)⟩ : ℂ)‖ ≤ (2/131072:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  unfold sixteenEmittedPhase
  rw [sixteenComponents_table]
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := radical_bounds
  have angle3 : (3:ℝ)*Real.pi/8=Real.pi/2-Real.pi/8 := by ring
  have angle5 : (5:ℝ)*Real.pi/8=Real.pi-(3*Real.pi/8) := by ring
  have angle6 : (6:ℝ)*Real.pi/8=Real.pi-Real.pi/4 := by ring
  have angle7 : (7:ℝ)*Real.pi/8=Real.pi-Real.pi/8 := by ring
  have angle4 : (4:ℝ)*Real.pi/8=Real.pi/2 := by ring
  have angle2 : (2:ℝ)*Real.pi/8=Real.pi/4 := by ring
  fin_cases a <;>
    norm_num [components,angle2,angle3,angle4,angle5,angle6,angle7,Real.cos_pi_sub,
      Real.sin_pi_sub,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,
      Real.cos_pi_div_eight,Real.sin_pi_div_eight,Real.cos_pi_div_four,Real.sin_pi_div_four]
      <;> apply le_trans (add_le_add (b := (1/131072:ℝ)) (d := (1/131072:ℝ)) _ _) <;>
        first | (rw [abs_le]; constructor <;> linarith) | norm_num

end Casper.Generated
