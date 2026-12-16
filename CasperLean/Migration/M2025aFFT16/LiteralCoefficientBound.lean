import CasperLean.FFT.FftBiplexSixteenCorrectness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum.RealSqrt

namespace Casper.Migration.M2025aFFT16
open Casper.Blocks Casper.FFT Casper.HW Casper.HW.Netlist Casper.Fixed

noncomputable def root16Cos : ℝ := Real.sqrt (2 + Real.sqrt 2) / 2
noncomputable def root16Sin : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2
noncomputable def root8Diag : ℝ := Real.sqrt 2 / 2

/-- Direct connection to the existing Complex.exp source root, retaining the
forward sign. This is not a new algebraic reference substituted for that root. -/
theorem root16_power_trig (n : ℕ) :
    (biplexForwardRoot 4)^n =
      ⟨Real.cos ((n : ℝ)*Real.pi/8), -Real.sin ((n : ℝ)*Real.pi/8)⟩ := by
  have he : (biplexForwardRoot 4)^n =
      Complex.exp (((-((n : ℝ)*Real.pi/8) : ℝ) : ℂ)*Complex.I) := by
    rw [biplexForwardRoot, ←Complex.exp_nat_mul]
    congr 1
    push_cast
    norm_num
    ring
  rw [he, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      sub_zero, add_zero, Real.cos_neg]
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      zero_add, add_zero, Real.sin_neg]

noncomputable def root16Values : List ℂ :=
  [1, ⟨root16Cos,-root16Sin⟩, ⟨root8Diag,-root8Diag⟩,
   ⟨root16Sin,-root16Cos⟩, -Complex.I, ⟨-root16Sin,-root16Cos⟩,
   ⟨-root8Diag,-root8Diag⟩, ⟨-root16Cos,-root16Sin⟩]

theorem root16_power_values (n : ℕ) (hn : n < 8) :
    (biplexForwardRoot 4)^n = root16Values[n]! := by
  interval_cases n
  · norm_num [root16Values]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    norm_num [root16Values,root16Cos,root16Sin,Real.cos_pi_div_eight,Real.sin_pi_div_eight]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    norm_num [root16Values,root8Diag,show (2 : ℝ)*Real.pi/8=Real.pi/4 by ring,
      Real.cos_pi_div_four,Real.sin_pi_div_four]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    rw [show (3 : ℝ)*Real.pi/8=Real.pi/2-Real.pi/8 by ring,
      Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
    norm_num [root16Values,root16Cos,root16Sin,Real.cos_pi_div_eight,Real.sin_pi_div_eight]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    norm_num [root16Values,show (4 : ℝ)*Real.pi/8=Real.pi/2 by ring] <;> apply Complex.ext <;> norm_num
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    rw [show (5 : ℝ)*Real.pi/8=Real.pi/8+Real.pi/2 by ring,
      Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
    norm_num [root16Values,root16Cos,root16Sin,Real.cos_pi_div_eight,Real.sin_pi_div_eight]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    rw [show (6 : ℝ)*Real.pi/8=Real.pi-Real.pi/4 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub]
    norm_num [root16Values,root8Diag,Real.cos_pi_div_four,Real.sin_pi_div_four]
  · rw [root16_power_trig]
    norm_num only [Nat.cast_ofNat]
    rw [show (7 : ℝ)*Real.pi/8=Real.pi-Real.pi/8 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub]
    norm_num [root16Values,root16Cos,root16Sin,Real.cos_pi_div_eight,Real.sin_pi_div_eight]

/-- Rational, kernel-checked half-LSB component enclosures. No Float evaluation. -/
theorem root16_component_rounding :
    |(92682 : ℝ)/131072-root8Diag| ≤ 1/262144 ∧
    |(121095 : ℝ)/131072-root16Cos| ≤ 1/262144 ∧
    |(50159 : ℝ)/131072-root16Sin| ≤ 1/262144 := by
  have hs : (Real.sqrt 2)^2=(2 : ℝ) := by norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hslo : (1414213562373/1000000000000 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hshi : Real.sqrt 2 ≤ (1414213562374/1000000000000 : ℝ) := by nlinarith
  have hc0 : 0 ≤ Real.sqrt (2+Real.sqrt 2) := Real.sqrt_nonneg _
  have hcs : (Real.sqrt (2+Real.sqrt 2))^2=2+Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hrad : (0 : ℝ) ≤ 2-Real.sqrt 2 := by nlinarith
  have ht0 : 0 ≤ Real.sqrt (2-Real.sqrt 2) := Real.sqrt_nonneg _
  have hts : (Real.sqrt (2-Real.sqrt 2))^2=2-Real.sqrt 2 := Real.sq_sqrt hrad
  have diaglo : (185363/131072 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have diaghi : Real.sqrt 2 ≤ (185365/131072 : ℝ) := by nlinarith
  have coslo : (242189/131072 : ℝ) ≤ Real.sqrt (2+Real.sqrt 2) := by nlinarith
  have coshi : Real.sqrt (2+Real.sqrt 2) ≤ (242191/131072 : ℝ) := by nlinarith
  have sinlo : (100317/131072 : ℝ) ≤ Real.sqrt (2-Real.sqrt 2) := by nlinarith
  have sinhi : Real.sqrt (2-Real.sqrt 2) ≤ (100319/131072 : ℝ) := by nlinarith
  dsimp [root8Diag,root16Cos,root16Sin]
  repeat' constructor
  all_goals rw [abs_le]
  all_goals constructor <;> nlinarith

/-- Literal signed-IQ pairs observed in the existing model, ordered by root
exponent. This definition does NOT assert source Float-word identity. -/
def capturedNaturalPairs : List (ℤ × ℤ) :=
  [(131071,0),(121095,-50159),(92682,-92682),(50159,-121095),
   (0,-131071),(-50159,-121095),(-92682,-92682),(-121095,-50159)]

noncomputable def capturedNaturalCoefficient (k : ℕ) : ℂ :=
  let q := capturedNaturalPairs.getD k (0,0)
  ⟨(q.1 : ℝ)/131072,(q.2 : ℝ)/131072⟩

private theorem negated_half_error (a b : ℝ)
    (h : |a-b| ≤ (1/262144 : ℝ)) :
    |-a-(-b)| ≤ (1/262144 : ℝ) := by
  rw [show -a-(-b)=-(a-b) by ring,abs_neg]
  exact h

private theorem complex_half_error (z : ℂ)
    (hr : |z.re| ≤ (1/262144 : ℝ))
    (hi : |z.im| ≤ (1/262144 : ℝ)) :
    ‖z‖ ≤ (1/131072 : ℝ) := by
  calc
    ‖z‖ ≤ |z.re|+|z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1/262144+1/262144 := add_le_add hr hi
    _ = 1/131072 := by norm_num

/-- Kernel finite bound for the literal captured coefficients relative to the
ACTUAL Complex.exp source root. Float/source-word and emitted-ROM identities
remain separate antecedents; no native_decide or approximate trig is used. -/
theorem capturedNaturalCoefficient_one_lsb (k : ℕ) (hk : k < 8) :
    ‖capturedNaturalCoefficient k-(biplexForwardRoot 4)^k‖ ≤
      (1/131072 : ℝ) := by
  have hd := root16_component_rounding.1
  have hc := root16_component_rounding.2.1
  have hs := root16_component_rounding.2.2
  rw [root16_power_values k hk]
  interval_cases k
  · norm_num [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,
      Complex.norm_def,Complex.normSq_apply]
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values] using hc
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hs)
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values] using hd
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hd)
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values] using hs
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hc)
  · norm_num [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,
      Complex.norm_def,Complex.normSq_apply]
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hs)
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hc)
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hd)
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hd)
  · apply complex_half_error
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hc)
    · simpa [capturedNaturalCoefficient,capturedNaturalPairs,root16Values,neg_div] using
        (negated_half_error _ _ hs)

def capturedFrameExponent (stage index : ℕ) : ℕ :=
  (if stage=3 then [0,0,4,4,2,2,6,6] else [0,4,2,6,1,5,3,7]).getD index 0

noncomputable def capturedFrameCoefficient (stage index : ℕ) : ℂ :=
  capturedNaturalCoefficient (capturedFrameExponent stage index)

theorem captured_stage3_one_lsb (index : ℕ) (hi : index < 8) :
    ‖capturedFrameCoefficient 3 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexSixteenShiftedP)
        (biplexForwardRoot 4) 2 index‖ ≤ (1/131072 : ℝ) := by
  interval_cases index <;> first
  | exact capturedNaturalCoefficient_one_lsb 0 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 4 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 2 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 6 (by decide)

theorem captured_stage4_one_lsb (index : ℕ) (hi : index < 8) :
    ‖capturedFrameCoefficient 4 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexSixteenShiftedP)
        (biplexForwardRoot 4) 3 index‖ ≤ (1/131072 : ℝ) := by
  interval_cases index <;> first
  | exact capturedNaturalCoefficient_one_lsb 0 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 4 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 2 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 6 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 1 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 5 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 3 (by decide)
  | exact capturedNaturalCoefficient_one_lsb 7 (by decide)

#print axioms capturedNaturalCoefficient_one_lsb
#print axioms captured_stage3_one_lsb
#print axioms captured_stage4_one_lsb

#print axioms root16_power_trig
#print axioms root16_power_values
#print axioms root16_component_rounding

end Casper.Migration.M2025aFFT16
