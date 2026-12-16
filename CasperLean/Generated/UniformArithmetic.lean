import CasperLean.Generated.IntegerDFT
import CasperLean.FFT.BiplexComplexTwoRoot

namespace Casper.Generated
open Casper.FFT

/-- Signed nearest rounding, with ties away from zero. All quantities are integer LSBs. -/
def roundD (d z : ℤ) : ℤ := (z + (if 0 ≤ z then d/2 else d/2-1)) / d

def roundPair (d : ℤ) (a : IQ) : IQ := (roundD d a.1, roundD d a.2)

def rotated (level j : ℕ) (b : IQ) : IQ :=
  if level ≤ 2 then (if j=0 then b else (b.2,-b.1)) else
    let c := certWeights.getD (((16 / 2^level)*j)%16) (0,0)
    roundPair 131072 (prodRe c b, prodIm c b)

def intButterfly (level j : ℕ) (add : Bool) (a b : IQ) : IQ :=
  let t := rotated level j b
  roundPair 2 (if add then (a.1+t.1,a.2+t.2) else (a.1-t.1,a.2-t.2))

noncomputable def mix (add : Bool) (a b : ℂ) : ℂ := (if add then a+b else a-b)/2

private theorem norm_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem round_residue (d z : ℤ) (hd : d=2 ∨ d=131072) :
    -(d/2) ≤ roundD d z*d-z ∧ roundD d z*d-z ≤ d/2 := by
  rcases hd with rfl | rfl <;> unfold roundD <;> split_ifs <;> omega

theorem roundPair_error (d : ℤ) (a : IQ) (hd : d=2 ∨ d=131072) :
    ‖iq (roundPair d a) - iq a / (d:ℂ)‖ ≤ (3/4:ℝ) := by
  let e := iq (roundPair d a) - iq a / (d:ℂ)
  have coord (z : ℤ) : |(roundD d z:ℝ)-(z:ℝ)/d| ≤ 1/2 := by
    obtain ⟨lo,hi⟩ := round_residue d z hd
    rcases hd with rfl|rfl
    · have L : -(1:ℝ) ≤ (roundD 2 z:ℝ)*2-z := by exact_mod_cast lo
      have H : (roundD 2 z:ℝ)*2-z ≤ 1 := by exact_mod_cast hi
      rw [abs_le]; norm_num; constructor <;> linarith
    · have L : -(65536:ℝ) ≤ (roundD 131072 z:ℝ)*131072-z := by exact_mod_cast lo
      have H : (roundD 131072 z:ℝ)*131072-z ≤ 65536 := by exact_mod_cast hi
      rw [abs_le]; norm_num; constructor <;> linarith
  have hr : |e.re| ≤ 1/2 := by
    rcases hd with rfl | rfl <;> simpa [e,iq,roundPair,Complex.div_re,Complex.normSq_apply] using coord a.1
  have hi : |e.im| ≤ 1/2 := by
    rcases hd with rfl | rfl <;> simpa [e,iq,roundPair,Complex.div_im,Complex.normSq_apply] using coord a.2
  change ‖e‖ ≤ _
  have h1 := sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
  have h2 := sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
  rw [Complex.norm_def, Real.sqrt_le_iff]
  constructor
  · norm_num
  · unfold Complex.normSq
    dsimp
    nlinarith

theorem mix_dist (add : Bool) (a b u v : ℂ) :
    ‖mix add a b - mix add u v‖ ≤ (‖a-u‖+‖b-v‖)/2 := by
  cases add <;> simp only [mix, Bool.false_eq_true, ↓reduceIte, ← sub_div, norm_div, Complex.norm_ofNat]
  · rw [show a-b-(u-v)=(a-u)-(b-v) by ring]
    gcongr
    exact norm_sub_le _ _
  · rw [show a+b-(u+v)=(a-u)+(b-v) by ring]
    gcongr
    exact norm_add_le _ _

private theorem prod_iq (c b : IQ) : iq (prodRe c b,prodIm c b) = iq c * iq b := by
  apply Complex.ext <;> simp [iq, prodRe, prodIm, Complex.mul_re, Complex.mul_im]

theorem rotate_error (level j : ℕ) (hl : 1 ≤ level ∧ level ≤ 4)
    (hj : j < 2^(level-1)) (b : IQ) (hb : ‖iq b‖ ≤ 49152) :
    ‖iq (rotated level j b) - biplexForwardRoot level ^ j * iq b‖ ≤
      (if level≤2 then 0 else (3/2:ℝ)) := by
  by_cases small : level ≤ 2
  · have hq : biplexForwardRoot 2 = -Complex.I := by
      simpa using biplexForwardRoot_quarter 2 (by decide)
    have dl : level=1 ∨ level=2 := by omega
    rcases dl with rfl|rfl
    · have : j=0 := by norm_num at hj; omega
      subst j; simp [rotated]
    · have dj : j=0 ∨ j=1 := by norm_num at hj; omega
      rcases dj with rfl|rfl <;> simp [rotated,hq,iq,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
  · let idx := 16/2^level*j
    let c := rootInt idx
    have root : biplexForwardRoot 4 ^ idx = biplexForwardRoot level ^ j := by
      have dl : level=3 ∨ level=4 := by omega
      rcases dl with rfl|rfl <;> simp [idx,root8_via_sixteen,pow_mul]
    have h := approxRoot16_correct idx
    rw [←rootInt_value, root] at h
    have hr := roundPair_error 131072 (prodRe c b,prodIm c b) (Or.inr rfl)
    push_cast at hr
    rw [prod_iq, show iq c * iq b / 131072 = iq c / 131072 * iq b by ring] at hr
    simp only [rotated, small, ↓reduceIte, ← rootInt_table]
    change ‖iq (roundPair 131072 (prodRe c b, prodIm c b)) - _‖ ≤ _
    apply (norm_triangle _ (iq c/131072*iq b) _).trans
    rw [← sub_mul, norm_mul]
    have he := mul_le_mul h hb (norm_nonneg _) (by norm_num)
    linarith

theorem intButterfly_error (level j : ℕ) (hl : 1 ≤ level ∧ level ≤ 4)
    (hj : j < 2^(level-1)) (add : Bool) (a b : IQ) (hb : ‖iq b‖ ≤ 49152) :
    ‖iq (intButterfly level j add a b) - mix add (iq a) (biplexForwardRoot level ^ j * iq b)‖ ≤
      (if level≤2 then 3/4 else (3/2:ℝ)) := by
  let t := rotated level j b
  have hr : ‖iq (intButterfly level j add a b) - mix add (iq a) (iq t)‖ ≤ 3/4 := by
    cases add <;> dsimp [intButterfly, mix]
    · have h := roundPair_error 2 (a.1-t.1,a.2-t.2) (Or.inl rfl)
      have he : iq (a.1-t.1,a.2-t.2)=iq a-iq t := by apply Complex.ext <;> simp [iq]
      simpa [he] using h
    · have h := roundPair_error 2 (a.1+t.1,a.2+t.2) (Or.inl rfl)
      have he : iq (a.1+t.1,a.2+t.2)=iq a+iq t := by apply Complex.ext <;> simp [iq]
      simpa [he] using h
  have h := mix_dist add (iq a) (iq t) (iq a) (biplexForwardRoot level ^ j * iq b)
  simp only [sub_self,norm_zero,zero_add] at h
  have ht := rotate_error level j hl hj b hb
  change ‖iq t - _‖ ≤ _ at ht
  apply (norm_triangle _ (mix add (iq a) (iq t)) _).trans
  split <;> rename_i hc <;> simp only [hc, ↓reduceIte] at ht <;> linarith

end Casper.Generated
