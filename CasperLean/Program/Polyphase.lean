import CasperLean.Program.Composition
import CasperLean.Generated.EmittedCoefficients

namespace Casper.Program
open Casper.Generated Casper.FFT

def bankA := (readCoe (include_str "../../assurance/program/branches/casper_branch_pfb8/sysgen/casper_branch_pfb8_dist_mem_gen_i0_vivado.coe")).getD #[]
def bankB := (readCoe (include_str "../../assurance/program/branches/casper_branch_pfb8/sysgen/casper_branch_pfb8_dist_mem_gen_i1_vivado.coe")).getD #[]
theorem pfb_images : bankA = #[11,53,183,452,859,1336,1762,2014,0,0,0,0,0,0,0,0] ∧
    bankB = #[2014,1762,1336,859,452,183,53,11,0,0,0,0,0,0,0,0] := by decide +kernel
theorem pfb_gain : ∀ j : Fin 8, bankA.getD j 0 + bankB.getD j 0 ≤ 2025 := by decide +kernel

def evenHalf (z : ℤ) : ℤ := z/2 + if z%4=3 then 1 else 0
def weighted (j : Fin 8) (a b : IQ) : IQ :=
  let c : ℤ := bankA.getD j 0
  let d : ℤ := bankB.getD j 0
  (c*a.1+d*b.1,c*a.2+d*b.2)
def firWord (j : Fin 8) (a b : IQ) : IQ :=
  let v := weighted j a b
  (evenHalf v.1,evenHalf v.2)

private theorem coord (z : ℤ) : |(evenHalf z:ℝ)-(z:ℝ)/2| ≤ 1/2 := by
  have h : -1 ≤ 2*evenHalf z-z ∧ 2*evenHalf z-z ≤ 1 := by
    unfold evenHalf; split_ifs <;> omega
  have hh : (-1:ℝ) ≤ 2*(evenHalf z:ℝ)-z ∧ 2*(evenHalf z:ℝ)-z ≤ 1 := by exact_mod_cast h
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem fir_round_error (j : Fin 8) (a b : IQ) :
    ‖iq (firWord j a b) - iq (weighted j a b)/2‖ ≤ 1 := by
  let v := weighted j a b
  let e := iq (firWord j a b) - iq v/2
  have hr : |e.re| ≤ 1/2 := by simpa [e,v,firWord,iq,Complex.div_re,Complex.normSq_apply] using coord v.1
  have hi : |e.im| ≤ 1/2 := by simpa [e,v,firWord,iq,Complex.div_im,Complex.normSq_apply] using coord v.2
  change ‖e‖ ≤ _
  linarith [Complex.norm_le_abs_re_add_abs_im e]

theorem fir_headroom (j : Fin 8) (a b : IQ) (ha : ‖iq a‖ ≤ 32) (hb : ‖iq b‖ ≤ 32) :
    ‖iq (weighted j a b)/2‖ ≤ 32400 ∧ ‖iq (firWord j a b)‖ ≤ 32768 := by
  let c : ℕ := bankA.getD j 0
  let d : ℕ := bankB.getD j 0
  have eqn : iq (weighted j a b) = (c:ℂ)*iq a+(d:ℂ)*iq b := by
    change iq ((c:ℤ)*a.1+(d:ℤ)*b.1,(c:ℤ)*a.2+(d:ℤ)*b.2) = _
    apply Complex.ext <;> simp only [iq,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.natCast_re,Complex.natCast_im,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      <;> ring
  have br : (c:ℝ)+(d:ℝ) ≤ 2025 := by exact_mod_cast pfb_gain j
  have cap : ‖iq (weighted j a b)/2‖ ≤ 32400 := by
    rw [eqn,norm_div,Complex.norm_ofNat]
    have h := norm_add_le ((c:ℂ)*iq a) ((d:ℂ)*iq b)
    simp only [norm_mul,Complex.norm_natCast] at h
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) c),
              mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) d)]
  have h := fir_round_error j a b
  have t := dist_triangle (iq (firWord j a b)) (iq (weighted j a b)/2) 0
  simp only [dist_eq_norm,sub_zero] at t
  exact ⟨cap,by linarith⟩

/-- Normalizing by N cancels the growth of the sum of N per-sample errors. -/
theorem dft8_stable (u v : ℕ → ℂ) (k : Fin 8) (e : ℝ) (h : ∀ i<8, ‖u i-v i‖ ≤ e) :
    ‖dft 8 (biplexForwardRoot 3) u k/8 - dft 8 (biplexForwardRoot 3) v k/8‖ ≤ e := by
  rw [←sub_div,norm_div,Complex.norm_ofNat]
  unfold dft
  rw [←Finset.sum_sub_distrib]
  have hs := norm_sum_le (Finset.range 8) (fun i => u i*biplexForwardRoot 3^(i*(k:ℕ))-v i*biplexForwardRoot 3^(i*(k:ℕ)))
  have hb : ∑ i ∈ Finset.range 8, ‖u i*biplexForwardRoot 3^(i*(k:ℕ))-v i*biplexForwardRoot 3^(i*(k:ℕ))‖ ≤ 8*e := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 8, e := Finset.sum_le_sum fun i hi => by
        rw [←sub_mul,norm_mul,norm_pow,biplexForwardRoot_norm,one_pow,mul_one]
        exact h _ (Finset.mem_range.mp hi)
      _ = _ := by simp
  linarith

/-- The ideal reference uses the actual BP11 coefficient words and exact input
history. The four-LSB complex budget includes both PFB and FFT rounding. -/
theorem channelized_forward (old new : ℕ → IQ) (phase : ℕ → Fin 8) (k : Fin 8)
    (ha : ∀ i<8, ‖iq (old i)‖ ≤ 32) (hb : ∀ i<8, ‖iq (new i)‖ ≤ 32) :
    let x := fun i => firWord (phase i) (old i) (new i)
    let target := fun i => iq (weighted (phase i) (old i) (new i))/2
    ‖iq (uniformFFT 3 x k) - dft 8 (biplexForwardRoot 3) target k/8‖ ≤ 4 := by
  dsimp only
  let x := fun i => firWord (phase i) (old i) (new i)
  let target := fun i => iq (weighted (phase i) (old i) (new i))/2
  have h := uniformFFT_forward 3 (Or.inl rfl) x k
    (fun i hi => (fir_headroom _ _ _ (ha i hi) (hb i hi)).2)
  norm_num at h
  have hs := dft8_stable (fun i => iq (x i)) target k 1 (fun i _ => fir_round_error _ _ _)
  have ht := dist_triangle (iq (uniformFFT 3 x k)) (dft 8 (biplexForwardRoot 3) (fun i => iq (x i)) k/8)
    (dft 8 (biplexForwardRoot 3) target k/8)
  simp only [dist_eq_norm] at ht
  change ‖iq (uniformFFT 3 x k)-dft 8 (biplexForwardRoot 3) target k/8‖ ≤ 4
  linarith
end Casper.Program
