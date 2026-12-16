import CasperLean.Generated.UniformWords

namespace Casper.Program
open Casper.Generated Casper.FFT

/-- Scientific power error requires a magnitude bound on the ideal channel. -/
theorem power_error (z u : ℂ) (B e : ℝ) (hz : ‖z‖ ≤ B) (he : ‖u-z‖ ≤ e) :
    |‖u‖^2-‖z‖^2| ≤ e*(2*B+e) := by
  have h := abs_norm_sub_norm_le u z
  have ht := (abs_le.mp (h.trans he)).2
  have hsum : ‖u‖+‖z‖ ≤ 2*B+e := by linarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖u‖+‖z‖)]
  exact mul_le_mul (h.trans he) hsum (by positivity) (le_trans (norm_nonneg _) he)

/-- Raw unsigned UFix_37_36 emitted by the power block. Signed input components
are in LSBs at binary point 17. The output conversion wraps at 2^37. -/
def powerBits (v : IQ) : ℕ := ((4*(v.1*v.1+v.2*v.2)) % (2^37:ℤ)).toNat

theorem power_no_wrap (v : IQ)
    (hr : -65536 ≤ v.1 ∧ v.1 ≤ 65535) (hi : -65536 ≤ v.2 ∧ v.2 ≤ 65535) :
    (powerBits v : ℝ)/(2:ℝ)^36 = ‖iq v / 131072‖^2 := by
  have sq (x : ℤ) (h : -65536 ≤ x ∧ x ≤ 65535) : x*x ≤ 65536^2 := by
    nlinarith [mul_nonneg (show 0 ≤ x+65536 by omega) (show 0 ≤ 65536-x by omega)]
  have h0 : 0 ≤ 4*(v.1*v.1+v.2*v.2) := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have hb : 4*(v.1*v.1+v.2*v.2) < 2^37 := by linarith [sq _ hr,sq _ hi]
  unfold powerBits
  rw [Int.emod_eq_of_lt h0 hb, ←Int.cast_natCast, Int.toNat_of_nonneg h0,
    norm_div, div_pow, Complex.sq_norm]
  push_cast
  norm_num [iq,Complex.normSq_apply]
  ring

/-- Both most-negative inputs cause exactly 2 in UFix_37_36, which wraps to zero. -/
theorem power_full_scale_wrap : powerBits (-131072,-131072)=0 := by decide

/-- Output power in physical units for the actual eight-bin recurrence. The two
pin equalities identify the implementation observations established in the RTL replay. -/
theorem fft8_power_bin (x : ℕ → ℕ) (k : Fin 8) (out raw : ℕ)
    (pins : unpackIQ out = (frameTree 3 id k).eval (fun i => unpackIQ (x i)))
    (power : raw = powerBits (unpackIQ out))
    (hx : ∀ i<8, ‖fftBiplexEightDecode (x i)‖ ≤ 1/4) :
    |(raw:ℝ)/2^36 -
       ‖dft 8 (biplexForwardRoot 3) (fun i => fftBiplexEightDecode (x i)) k/(8:ℂ)‖^2|
       ≤ (3/131072:ℝ)*(1/2+3/131072) := by
  let v := fun i => unpackIQ (x i)
  have hv (i : ℕ) (h : i<8) : ‖iq (v i)‖ ≤ 32768 := by
    have a := hx i h
    rw [← unpackIQ_physical, norm_div] at a
    norm_num at a
    dsimp [v]; linarith
  rw [frameTree_eval] at pins
  change unpackIQ out = uniformFFT 3 v k at pins
  have g := uniformFFT_guard 3 (by decide) v k hv
  have fft := uniformFFT_forward 3 (Or.inl rfl) v k hv
  have bounded := (uniformFFT_bounds 3 (by decide) v k hv).1
  rw [idealFFT_scaled,fftB_eq_dft _ _ _ _ (biplexForwardRoot_halfNeg _) k.isLt] at bounded
  let Z := dft 8 (biplexForwardRoot 3) (fun i => iq (v i)) k / (8:ℂ)
  have scale : dft 8 (biplexForwardRoot 3) (fun i => fftBiplexEightDecode (x i)) k / 8 =
      Z / 131072 := by
    simp only [Z, dft, div_right_comm _ (8:ℂ) 131072, Finset.sum_div]
    congr 1
    funext i
    dsimp only [v]
    rw [← unpackIQ_physical]
    ring
  have hz : ‖Z/131072‖ ≤ (1/4:ℝ) := by
    rw [norm_div]; norm_num
    have hz0 : ‖Z‖ ≤ 32768 := by
      dsimp [Z]; norm_num at bounded ⊢; exact bounded
    linarith
  have he : ‖iq (uniformFFT 3 v k)/131072 - Z/131072‖ ≤ (3/131072:ℝ) := by
    rw [←sub_div,norm_div]; norm_num
    have he0 : ‖iq (uniformFFT 3 v k) - Z‖ ≤ 3 := by
      dsimp [Z]; norm_num at fft ⊢; exact fft
    linarith
  rw [power,pins,power_no_wrap _ g.1 g.2,scale]
  convert power_error _ _ _ _ hz he using 1; norm_num

/-- The same per-bin error adds over an identified finite integration window. -/
theorem integration_error (n : ℕ) (y p : ℕ → ℝ) (e : ℝ)
    (h : ∀ i<n, |y i-p i| ≤ e) :
    |∑ i ∈ Finset.range n, y i - ∑ i ∈ Finset.range n, p i| ≤ n*e := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |y i-p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, e := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = _ := by simp
end Casper.Program
