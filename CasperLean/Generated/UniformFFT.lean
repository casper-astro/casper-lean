import CasperLean.Generated.UniformArithmetic

namespace Casper.Generated
open Casper.FFT

/-- One lane of the integer radix-two tree, in physical integer LSBs. -/
def uniformFFT : ℕ → (ℕ → IQ) → ℕ → IQ
  | 0,x,_ => x 0
  | m+1,x,k =>
    let j := k % 2^m
    intButterfly (m+1) j (decide (k%2^(m+1) < 2^m))
      (uniformFFT m (fun i => x (2*i)) j)
      (uniformFFT m (fun i => x (2*i+1)) j)

/-- Normalized exact butterfly tree, with the forward root at each level. -/
noncomputable def idealFFT : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0,x,_ => x 0
  | m+1,x,k =>
    let j := k % 2^m
    mix (decide (k%2^(m+1) < 2^m)) (idealFFT m (fun i => x (2*i)) j)
      (biplexForwardRoot (m+1)^j * idealFFT m (fun i => x (2*i+1)) j)

private theorem root_square (m : ℕ) : biplexForwardRoot (m+1)^2=biplexForwardRoot m := by
  unfold biplexForwardRoot
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  ring

theorem idealFFT_scaled (m : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    idealFFT m x k = fftB m (biplexForwardRoot m) x k / (2:ℂ)^m := by
  induction m generalizing x k with
  | zero => simp [idealFFT,fftB]
  | succ m ih =>
    simp only [idealFFT,fftB,ih,mix,decide_eq_true_eq]
    split <;> rw [root_square] <;> simp only [pow_succ (2:ℂ)] <;> unfold ev od <;> ring

private theorem mix_norm (add : Bool) (u v : ℂ) : ‖mix add u v‖ ≤ (‖u‖+‖v‖)/2 := by
  simpa [mix] using mix_dist add u v 0 0

def frameBudget : ℕ → ℚ
  | 0 => 0
  | m+1 => frameBudget m + (if m+1≤2 then 3/4 else 3/2)

private theorem frameBudget_small (m : ℕ) (hm : m≤4) : (frameBudget m:ℝ) ≤ 9/2 := by
  interval_cases m <;> norm_num [frameBudget]

/-- Simultaneous ideal headroom and forward error, assuming only the norm
of each original input in this subtransform. No internal range premise. -/
theorem uniformFFT_bounds (m : ℕ) (hm : m≤4) (x : ℕ → IQ) (k : ℕ)
    (hx : ∀ i<2^m, ‖iq (x i)‖ ≤ 32768) :
    ‖idealFFT m (fun i => iq (x i)) k‖ ≤ 32768 ∧
    ‖iq (uniformFFT m x k) - idealFFT m (fun i => iq (x i)) k‖ ≤ (frameBudget m:ℝ) := by
  induction m generalizing x k with
  | zero => simpa [idealFFT,uniformFFT,frameBudget] using hx 0 (by decide)
  | succ m ih =>
    let j := k%2^m
    let choose := decide (k%2^(m+1)<2^m)
    let A := uniformFFT m (fun i => x (2*i)) j
    let B := uniformFFT m (fun i => x (2*i+1)) j
    let E := idealFFT m (fun i => iq (x (2*i))) j
    let O := idealFFT m (fun i => iq (x (2*i+1))) j
    let W := biplexForwardRoot (m+1)^j
    obtain ⟨hE,ha⟩ := ih (by omega) (fun i => x (2*i)) j (fun i hi => hx _ (by rw [pow_succ]; omega))
    obtain ⟨hO,hb⟩ := ih (by omega) (fun i => x (2*i+1)) j (fun i hi => hx _ (by rw [pow_succ]; omega))
    change ‖E‖ ≤ _ at hE
    change ‖O‖ ≤ _ at hO
    change ‖iq A-E‖ ≤ _ at ha
    change ‖iq B-O‖ ≤ _ at hb
    have hw : ‖W‖=1 := by simp [W,norm_pow,biplexForwardRoot_norm]
    have hbsize : ‖iq B‖ ≤ 49152 := by
      have hh : ‖iq B‖ ≤ ‖iq B-O‖+‖O‖ := by
        simpa only [dist_eq_norm,sub_zero] using dist_triangle (iq B) O 0
      have hbudget := frameBudget_small m (by omega)
      linarith
    have hj : j < 2^m := Nat.mod_lt _ (by positivity)
    have localError := intButterfly_error (m+1) j ⟨by omega,hm⟩ (by simpa using hj) choose A B hbsize
    change ‖iq (intButterfly _ _ _ _ _) - mix choose (iq A) (W*iq B)‖ ≤ _ at localError
    change ‖mix choose E (W*O)‖ ≤ _ ∧ ‖iq (intButterfly _ _ _ _ _) - mix choose E (W*O)‖ ≤ _
    constructor
    · have h := mix_norm choose E (W*O)
      rw [norm_mul,hw,one_mul] at h
      linarith
    · have hmix := mix_dist choose (iq A) (W*iq B) E (W*O)
      rw [←mul_sub, norm_mul, hw, one_mul] at hmix
      apply (show ‖_ - _‖ ≤ ‖_ - mix choose (iq A) (W*iq B)‖ + ‖mix choose (iq A) (W*iq B) - _‖ from
        by simpa only [dist_eq_norm] using dist_triangle (iq (intButterfly (m+1) j choose A B)) (mix choose (iq A) (W*iq B)) (mix choose E (W*O))).trans
      unfold frameBudget
      split <;> rename_i h <;> simp only [h,↓reduceIte] at localError <;> push_cast <;> linarith

/-- All actual integer operands stay in the signed-17 box of the RTL cuts,
including positive quarter scale, under the original disk hypothesis. -/
theorem uniformFFT_guard (m : ℕ) (hm : m≤4) (x : ℕ → IQ) (k : ℕ)
    (hx : ∀ i<2^m, ‖iq (x i)‖ ≤ 32768) :
    let v := uniformFFT m x k
    (-65536 ≤ v.1 ∧ v.1 ≤ 65535) ∧ (-65536 ≤ v.2 ∧ v.2 ≤ 65535) := by
  let v := uniformFFT m x k
  let z := idealFFT m (fun i => iq (x i)) k
  obtain ⟨h1,h2⟩ := uniformFFT_bounds m hm x k hx
  have ht : ‖iq v‖ ≤ ‖iq v-z‖ + ‖z‖ := by
    simpa only [dist_eq_norm,sub_zero] using dist_triangle (iq v) z 0
  change ‖z‖ ≤ _ at h1
  change ‖iq v-z‖ ≤ _ at h2
  have bound : ‖iq v‖ ≤ 65535 := by have h := frameBudget_small m hm; linarith
  have r := abs_le.mp ((Complex.abs_re_le_norm (iq v)).trans bound)
  have i := abs_le.mp ((Complex.abs_im_le_norm (iq v)).trans bound)
  change (-65535:ℝ) ≤ v.1 ∧ (v.1:ℝ) ≤ 65535 at r
  change (-65535:ℝ) ≤ v.2 ∧ (v.2:ℝ) ≤ 65535 at i
  constructor
  · exact_mod_cast (show (-65536:ℝ) ≤ v.1 ∧ (v.1:ℝ) ≤ 65535 from ⟨by linarith [r.1],r.2⟩)
  · exact_mod_cast (show (-65536:ℝ) ≤ v.2 ∧ (v.2:ℝ) ≤ 65535 from ⟨by linarith [i.1],i.2⟩)

/-- The two supported emitted designs, expressed in integer LSBs at natural bin k. -/
theorem uniformFFT_forward (m : ℕ) (size : m=3 ∨ m=4) (x : ℕ → IQ) (k : Fin (2^m))
    (hx : ∀ i<2^m, ‖iq (x i)‖ ≤ 32768) :
    ‖iq (uniformFFT m x k) - dft (2^m) (biplexForwardRoot m) (fun i => iq (x i)) k/(2:ℂ)^m‖
      ≤ (if m=3 then 3 else (9/2:ℝ)) := by
  have h := (uniformFFT_bounds m (by omega) x k hx).2
  rw [idealFFT_scaled,fftB_eq_dft _ _ _ _ (biplexForwardRoot_halfNeg _) k.isLt] at h
  rcases size with rfl|rfl <;> norm_num [frameBudget] at h ⊢ <;> exact h

end Casper.Generated
