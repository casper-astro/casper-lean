import CasperLean.Program.Spectrometer

namespace Casper.Program
open Casper.Generated Casper.FFT
open scoped ComplexConjugate

/-- Power comes five clocks after the tagged FFT bin. The mathematical reference
uses precisely the eight input events after the epoch marker in this lane/frame. -/
theorem scheduled_power (t0 f : ℕ) (j : Fin 8) (adc tap report : ℕ → ℕ)
    (frame : unpackIQ (tap (t0+46+8*f+j)) =
      (frameTree 3 id j).eval (fun i => unpackIQ (adc (t0+1+8*f+i))))
    (pipe : ∀ t, report (t+5) = powerBits (unpackIQ (tap t)))
    (bound : ∀ i<8, ‖fftBiplexEightDecode (adc (t0+1+8*f+i))‖ ≤ 1/4) :
    |(report (t0+51+8*f+j):ℝ)/2^36 -
      ‖dft 8 (biplexForwardRoot 3) (fun i => fftBiplexEightDecode (adc (t0+1+8*f+i))) j/8‖^2|
      ≤ (3/131072:ℝ)*(1/2+3/131072) := by
  rw [show t0+51+8*f+j = (t0+46+8*f+j)+5 by omega]
  exact fft8_power_bin _ j _ _ frame (pipe _) bound

/-- One FIR/polyphase lane with explicitly supplied history indices. -/
def tapSum (n : ℕ) (coeff : ℕ → ℂ) (history : ℕ → ℕ) (x : ℕ → ℂ) :=
  ∑ i ∈ Finset.range n, coeff i * x (history i)

theorem fir_input_budget (n : ℕ) (coeff : ℕ → ℂ) (history : ℕ → ℕ) (x : ℕ → ℂ) (B : ℝ)
    (hx : ∀ i<n, ‖x (history i)‖ ≤ B) :
    ‖tapSum n coeff history x‖ ≤ (∑ i ∈ Finset.range n, ‖coeff i‖)*B := by
  unfold tapSum
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by rw [norm_mul]; gcongr; exact hx i (Finset.mem_range.mp hi)

theorem fir_admits_fft (n : ℕ) (coeff : ℕ → ℂ) (history : ℕ → ℕ) (x : ℕ → ℂ)
    (actual : ℂ) (B q : ℝ) (hx : ∀ i<n, ‖x (history i)‖ ≤ B)
    (quant : ‖actual-tapSum n coeff history x‖ ≤ q)
    (budget : (∑ i ∈ Finset.range n, ‖coeff i‖)*B + q ≤ 1/4) :
    ‖actual‖ ≤ 1/4 := by
  have hh := fir_input_budget n coeff history x B hx
  have ht : ‖actual‖ ≤ ‖actual-tapSum n coeff history x‖+‖tapSum n coeff history x‖ := by
    simpa only [dist_eq_norm,sub_zero] using dist_triangle actual (tapSum n coeff history x) 0
  linarith

/-- Conjugate the second antenna. Bounds cover arbitrary independent errors. -/
theorem visibility_error (a b u v : ℂ) (A B ea eb : ℝ) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hu : ‖u-a‖ ≤ ea) (hv : ‖v-b‖ ≤ eb) :
    ‖u*conj v-a*conj b‖ ≤ ea*(B+eb)+A*eb := by
  have hs := abs_norm_sub_norm_le v b
  have hvb : ‖v‖ ≤ B+eb := by linarith [(abs_le.mp (hs.trans hv)).2]
  rw [show u*conj v-a*conj b=(u-a)*conj v+a*conj (v-b) by rw [map_sub]; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj]
  exact add_le_add (mul_le_mul hu hvb (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul ha hv (norm_nonneg _) ((norm_nonneg _).trans ha))
end Casper.Program
