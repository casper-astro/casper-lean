/- Rational fixed-point interpretation, without idealizing machine coefficients. -/
import CasperLean.FFT.BiplexNumericalLanes

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact rational meaning of a decoded integer with an arbitrary signed BP. -/
def biplexDyadic (bp z : ℤ) : ℚ := (z:ℚ)*(2:ℚ)^(-bp)

theorem biplexDyadic_add (bp a b : ℤ) :
    biplexDyadic bp (a+b)=biplexDyadic bp a+biplexDyadic bp b := by
  simp [biplexDyadic,add_mul]

theorem biplexDyadic_sub (bp a b : ℤ) :
    biplexDyadic bp (a-b)=biplexDyadic bp a-biplexDyadic bp b := by
  simp [biplexDyadic,sub_mul]

theorem biplexDyadic_mul (bpa bpb a b : ℤ) :
    biplexDyadic (bpa+bpb) (a*b)=biplexDyadic bpa a*biplexDyadic bpb b := by
  simp only [biplexDyadic,Int.cast_mul,neg_add,zpow_add₀ (by norm_num : (2:ℚ)≠0)]
  ring

/-- Binary-point rescaling agrees exactly with rational dyadic scaling. -/
theorem biplexQuant_scale (inputBp outputBp : ℤ) :
    (biplexQuantNum inputBp outputBp:ℚ)*(2:ℚ)^(-outputBp)=
      (biplexQuantDen inputBp outputBp:ℚ)*(2:ℚ)^(-inputBp) := by
  have h := Int.toNat_sub_toNat_neg (outputBp-inputBp)
  have he : ((outputBp-inputBp).toNat:ℤ)-outputBp=
      ((inputBp-outputBp).toNat:ℤ)-inputBp := by
    rw [neg_sub] at h
    omega
  simp only [biplexQuantNum,biplexQuantDen,Int.cast_pow,Int.cast_ofNat]
  rw [←zpow_natCast (2:ℚ) (outputBp-inputBp).toNat,
    ←zpow_natCast (2:ℚ) (inputBp-outputBp).toNat,
    ←zpow_add₀ (by norm_num : (2:ℚ)≠0),←zpow_add₀ (by norm_num : (2:ℚ)≠0)]
  congr 1

/-- The integer rescaling equation is a fixed-point rational equality. -/
theorem biplexDyadic_of_scaled (inputBp outputBp x y : ℤ)
    (h : biplexQuantDen inputBp outputBp*y=x*biplexQuantNum inputBp outputBp) :
    biplexDyadic outputBp y=biplexDyadic inputBp x := by
  have hd : (biplexQuantDen inputBp outputBp:ℚ)≠0 := by
    unfold biplexQuantDen
    positivity
  have he : (biplexQuantDen inputBp outputBp:ℚ)*(y:ℚ)=
      (x:ℚ)*(biplexQuantNum inputBp outputBp:ℚ) := by exact_mod_cast h
  apply mul_left_cancel₀ hd
  unfold biplexDyadic
  calc
    (biplexQuantDen inputBp outputBp:ℚ)*((y:ℚ)*2^(-outputBp))=
        ((biplexQuantDen inputBp outputBp:ℚ)*(y:ℚ))*2^(-outputBp) := by ring
    _=((x:ℚ)*(biplexQuantNum inputBp outputBp:ℚ))*2^(-outputBp) := by rw [he]
    _=(x:ℚ)*((biplexQuantNum inputBp outputBp:ℚ)*2^(-outputBp)) := by ring
    _=(x:ℚ)*((biplexQuantDen inputBp outputBp:ℚ)*2^(-inputBp)) := by rw [biplexQuant_scale]
    _=(biplexQuantDen inputBp outputBp:ℚ)*((x:ℚ)*2^(-inputBp)) := by ring

/-- Checked range and exact discarded bits give exact rational conversion. -/
theorem biplexDyadic_encoded_exact (o : Ovf) (q : Quant) (w : ℕ) (inputBp outputBp z : ℤ)
    (hw : 0<w) (hr : BiplexSignedRange w (requant q z inputBp outputBp))
    (hd : biplexQuantDen inputBp outputBp ∣ z) :
    biplexDyadic outputBp (biplexDecoded o q w inputBp outputBp z)=biplexDyadic inputBp z :=
  biplexDyadic_of_scaled inputBp outputBp z _ (biplexDecoded_exact o q w inputBp outputBp z hw hr hd)

/-- Rational decoding of an actual packed complex result. -/
def biplexComplexDecoded (c : CmultSyncCfg) (word : ℕ) : ℚ × ℚ :=
  (biplexDyadic c.bpo (ofBits true c.wo (word/2^c.wo%2^c.wo)),
   biplexDyadic c.bpo (ofBits true c.wo (word%2^c.wo)))

/-- Complex multiplication is exact over rationals under explicit range and
fractional-divisibility checks. The inputs are the decoded actual raw words,
so an encoded ROM coefficient is retained rather than replaced by an ideal root. -/
theorem biplexComplex_exact (c : CmultSyncCfg) (hc : c.conj=false) (hw : 0<c.wo)
    (ar ai br bi : ℕ)
    (hr : BiplexSignedRange c.wo (requant c.q (cmReal c ar ai br bi) (c.bpa+c.bpb) c.bpo))
    (hi : BiplexSignedRange c.wo (requant c.q (cmImag c ar ai br bi) (c.bpa+c.bpb) c.bpo))
    (hdr : biplexQuantDen (c.bpa+c.bpb) c.bpo ∣ cmReal c ar ai br bi)
    (hdi : biplexQuantDen (c.bpa+c.bpb) c.bpo ∣ cmImag c ar ai br bi) :
    biplexComplexDecoded c (cmOutput c ar ai br bi).bits=
      let A := (biplexDyadic c.bpa (cmVal c.wa ar),biplexDyadic c.bpa (cmVal c.wa ai))
      let B := (biplexDyadic c.bpb (cmVal c.wb br),biplexDyadic c.bpb (cmVal c.wb bi))
      (A.1*B.1-A.2*B.2,A.2*B.1+A.1*B.2) := by
  obtain ⟨her,hei⟩ := cmOutput_decoded c hw ar ai br bi
  have hR := biplexDyadic_encoded_exact c.o c.q c.wo (c.bpa+c.bpb) c.bpo _ hw hr hdr
  have hI := biplexDyadic_encoded_exact c.o c.q c.wo (c.bpa+c.bpb) c.bpo _ hw hi hdi
  rw [biplexDecoded_eq c.o c.q c.wo _ _ _ hw] at hR hI
  unfold biplexComplexDecoded
  rw [her,hei,hR,hI]
  simp only [cmReal,cmImag,hc,Bool.not_false,
    Bool.false_eq_true,↓reduceIte,biplexDyadic_sub,biplexDyadic_add,biplexDyadic_mul]

end Casper.FFT
