/- Numerical facts for the actual integer quantizer/overflow implementation. -/
import CasperLean.FFT.BiplexLocalWords

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Strict upper endpoint of the signed two's-complement representable interval. -/
def BiplexSignedRange (w : ℕ) (z : ℤ) : Prop :=
  -(2:ℤ)^(w-1)≤z ∧ z<(2:ℤ)^(w-1)

/-- Either implemented overflow policy is inert on the proved signed interval. -/
theorem biplexFit_exact (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0<w)
    (hz : BiplexSignedRange w z) : fit o true w z=z := by
  obtain ⟨hlo,hhi⟩ := hz
  have hp := pow_width w hw
  have hh : (0:ℤ)<2^(w-1) := by positivity
  cases o with
  | saturate => simp only [fit,lo,hi,↓reduceIte]; omega
  | wrap =>
    by_cases h : 0≤z
    · have hm : z%(2:ℤ)^w=z := Int.emod_eq_of_lt h (by omega)
      simp [fit,hm,show ¬(2:ℤ)^(w-1)≤z by omega]
    · have hm : z%(2:ℤ)^w=z+2^w := by
        calc
          z%(2:ℤ)^w=(z+2^w)%(2:ℤ)^w := by simp
          _=z+2^w := Int.emod_eq_of_lt (by omega) (by omega)
      simp [fit,hm,show (2:ℤ)^(w-1)≤z+2^w by omega]

/-- Decoding the actual encoded result retains overflow exactly. -/
theorem biplexDecode_fit (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0<w) :
    ofBits true w (toBits w (fit o true w z))=fit o true w z :=
  ofBits_toBits_fit_signed o w z hw

/-- No-overflow decoding is exact for either policy, including negative integers. -/
theorem biplexDecode_exact (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0<w)
    (hz : BiplexSignedRange w z) : ofBits true w (toBits w (fit o true w z))=z := by
  rw [biplexDecode_fit o w z hw,biplexFit_exact o w z hw hz]

/-- Every implemented quantizer selects the floor or ceiling integer. -/
theorem biplexRound_floor_or_ceil (q : Quant) (z : ℤ) (c : ℕ) :
    round q z c=z/(2:ℤ)^c ∨ round q z c=z/(2:ℤ)^c+1 := by
  have hlo := Int.emod_nonneg (z/(2:ℤ)^c) (by norm_num : (2:ℤ)≠0)
  have hhi := Int.emod_lt_of_pos (z/(2:ℤ)^c) (by norm_num : (0:ℤ)<2)
  cases q <;> simp only [Fixed.round,reduceCtorEq,↓reduceIte]
  all_goals try simp only [true_or]
  all_goals split_ifs <;> omega

/-- Divisible inputs have no rounding error under any implemented quantizer. -/
theorem biplexRound_exact (q : Quant) (z : ℤ) (c : ℕ) (h : (2:ℤ)^c ∣ z) :
    round q z c=z/(2:ℤ)^c := by
  have hm : z%(2:ℤ)^c=0 := Int.emod_eq_zero_of_dvd h
  simp [Fixed.round,hm,show (0:ℤ)<2^c by positivity]

/-- Truncate is floor division, so its scaled error is nonpositive and strictly
larger than minus one output unit, even for negative source integers. -/
theorem biplexRound_truncate_error (z : ℤ) (c : ℕ) :
    -(2:ℤ)^c<(2:ℤ)^c*round .truncate z c-z ∧
      (2:ℤ)^c*round .truncate z c-z≤0 := by
  have hp : (0:ℤ)<2^c := by positivity
  have h0 := Int.emod_nonneg z (ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos z hp
  have he := Int.mul_ediv_add_emod z ((2:ℤ)^c)
  simp only [Fixed.round,↓reduceIte]
  constructor <;> nlinarith

/-- All non-truncating modes use nearest rounding with their specified tie
rule. The scaled absolute error is at most half an output unit. -/
theorem biplexRound_nearest_error (q : Quant) (hq : q≠.truncate) (z : ℤ) (c : ℕ) :
    -(2:ℤ)^c≤2*((2:ℤ)^c*round q z c-z) ∧
      2*((2:ℤ)^c*round q z c-z)≤(2:ℤ)^c := by
  have hp : (0:ℤ)<2^c := by positivity
  have h0 := Int.emod_nonneg z (ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos z hp
  have he := Int.mul_ediv_add_emod z ((2:ℤ)^c)
  by_cases hlo : 2*(z%(2:ℤ)^c)<(2:ℤ)^c
  · simp only [Fixed.round,hq,↓reduceIte,hlo]
    constructor <;> nlinarith
  · by_cases hhi : (2:ℤ)^c<2*(z%(2:ℤ)^c)
    · simp only [Fixed.round,hq,↓reduceIte,hlo,hhi]
      constructor <;> nlinarith
    · rcases biplexRound_floor_or_ceil q z c with h | h <;> rw [h] <;>
        constructor <;> nlinarith

/-- Numerator/denominator of the exact binary-point rescaling. Both are
positive powers of two, and at least one is one. -/
def biplexQuantNum (inputBp outputBp : ℤ) : ℤ := 2^(outputBp-inputBp).toNat
def biplexQuantDen (inputBp outputBp : ℤ) : ℤ := 2^(inputBp-outputBp).toNat

/-- Exact integer residual of requantization; the BP increase branch is zero. -/
def biplexQuantError (q : Quant) (z inputBp outputBp : ℤ) : ℤ :=
  biplexQuantDen inputBp outputBp*requant q z inputBp outputBp-
    z*biplexQuantNum inputBp outputBp

theorem biplexRequant_up_error (q : Quant) (z inputBp outputBp : ℤ) (h : inputBp≤outputBp) :
    biplexQuantError q z inputBp outputBp=0 := by
  simp [biplexQuantError,biplexQuantNum,biplexQuantDen,requant,h,
    Int.toNat_eq_zero.mpr (by omega : inputBp-outputBp≤0)]

theorem biplexRequant_truncate_error (z inputBp outputBp : ℤ) :
    -biplexQuantDen inputBp outputBp<biplexQuantError .truncate z inputBp outputBp ∧
      biplexQuantError .truncate z inputBp outputBp≤0 := by
  by_cases h : inputBp≤outputBp
  · rw [biplexRequant_up_error _ _ _ _ h]
    constructor
    · have hp : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
      omega
    · have hp : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
      omega
  · simpa [biplexQuantError,biplexQuantNum,biplexQuantDen,requant,h,
      Int.toNat_eq_zero.mpr (by omega : outputBp-inputBp≤0)] using
      biplexRound_truncate_error z (inputBp-outputBp).toNat

theorem biplexRequant_nearest_error (q : Quant) (hq : q≠.truncate) (z inputBp outputBp : ℤ) :
    -biplexQuantDen inputBp outputBp≤2*biplexQuantError q z inputBp outputBp ∧
      2*biplexQuantError q z inputBp outputBp≤biplexQuantDen inputBp outputBp := by
  by_cases h : inputBp≤outputBp
  · rw [biplexRequant_up_error _ _ _ _ h]
    constructor
    · have hp : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
      omega
    · have hp : (0:ℤ)<biplexQuantDen inputBp outputBp := by unfold biplexQuantDen; positivity
      omega
  · simpa [biplexQuantError,biplexQuantNum,biplexQuantDen,requant,h,
      Int.toNat_eq_zero.mpr (by omega : outputBp-inputBp≤0)] using
      biplexRound_nearest_error q hq z (inputBp-outputBp).toNat

/-- Divisibility removes rounding; this equality is directly composable across
binary points without assuming that either binary point is nonnegative. -/
theorem biplexRequant_exact (q : Quant) (z inputBp outputBp : ℤ)
    (h : biplexQuantDen inputBp outputBp ∣ z) :
    biplexQuantDen inputBp outputBp*requant q z inputBp outputBp=
      z*biplexQuantNum inputBp outputBp := by
  by_cases hb : inputBp≤outputBp
  · have he := biplexRequant_up_error q z inputBp outputBp hb
    unfold biplexQuantError at he
    omega
  · have hn : (outputBp-inputBp).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    simp only [requant,hb,↓reduceIte]
    rw [biplexRound_exact q z _ h]
    simp only [biplexQuantNum,hn,pow_zero,mul_one,biplexQuantDen]
    exact Int.mul_ediv_cancel' h

end Casper.FFT
