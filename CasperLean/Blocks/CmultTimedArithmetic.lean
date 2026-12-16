/- Pure primitive arithmetic for the pipelined synchronous complex multiplier. -/
import CasperLean.Blocks.CmultTimedProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Type produced by each full-precision signed product. -/
def cmultProductTy (c : CmultSyncCfg) : Ty :=
  {w := c.wa+c.wb, arith := .signed, bp := c.bpa+c.bpb}

/-- Type produced by either full-precision signed sum/difference. -/
def cmultSumTy (c : CmultSyncCfg) : Ty :=
  {w := c.wa+c.wb+1, arith := .signed, bp := c.bpa+c.bpb}

/-- A-side raw bits connected to multiplier `q`: rr, ii, ir, otherwise ri. -/
def cmultProductABits (ar ai q : ℕ) : ℕ :=
  if q = 0 then ar else if q = 1 then ai else if q = 2 then ai else ar

/-- B-side raw bits connected to multiplier `q`: rr, ii, ir, otherwise ri. -/
def cmultProductBBits (br bi q : ℕ) : ℕ :=
  if q = 0 then br else if q = 1 then bi else if q = 2 then br else bi

/-- The full-precision encoded product at one of the actual four product nodes. -/
def cmultProductValue (c : CmultSyncCfg) (ar ai br bi q : ℕ) : TV :=
  ⟨cmultProductTy c, toBits (c.wa+c.wb)
    (cmVal c.wa (cmultProductABits ar ai q) * cmVal c.wb (cmultProductBBits br bi q))⟩

/-- The full-precision encoded real or imaginary sum. -/
def cmultSumValue (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool) : TV :=
  ⟨cmultSumTy c, toBits (c.wa+c.wb+1)
    (if imag then cmImag c ar ai br bi else cmReal c ar ai br bi)⟩

/-- The corresponding quantized and overflow-fitted component. -/
def cmultConvertValue (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool) : TV :=
  ⟨{w := c.wo, arith := .signed, bp := c.bpo},
    cmWord c (if imag then cmImag c ar ai br bi else cmReal c ar ai br bi)⟩

/-- The actual Mult primitive has the canonical product value, for any latency. -/
theorem cmultProduct_eval (c : CmultSyncCfg) (ar ai br bi q M : ℕ) :
    Prim.evalComb (.mult M true false)
      [cmLane c.wa c.bpa (cmultProductABits ar ai q),
       cmLane c.wb c.bpb (cmultProductBBits br bi q)] =
      some (cmultProductValue c ar ai br bi q) := by
  simp [Prim.evalComb,cmLane,TV.val,cmVal,cmultProductValue,cmultProductTy]

/-- The encoded product is fitted and decodes to the exact signed product. -/
theorem cmultProduct_fitted_val (c : CmultSyncCfg) (ar ai br bi q : ℕ)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa)
    (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb) :
    SignedFitted (cmultProductValue c ar ai br bi q) ∧
      (cmultProductValue c ar ai br bi q).val =
        cmVal c.wa (cmultProductABits ar ai q) * cmVal c.wb (cmultProductBBits br bi q) := by
  have ha : cmultProductABits ar ai q < 2^c.wa := by
    unfold cmultProductABits
    split_ifs <;> assumption
  have hb : cmultProductBBits br bi q < 2^c.wb := by
    unfold cmultProductBBits
    split_ifs <;> assumption
  obtain ⟨z, he, _, _, hf, hv⟩ := evalComb_mult_signed
    (cmLane c.wa c.bpa (cmultProductABits ar ai q))
    (cmLane c.wb c.bpb (cmultProductBBits br bi q))
    ⟨hwa,rfl,rfl,ha⟩ ⟨hwb,rfl,rfl,hb⟩ 0 true false
  rw [cmultProduct_eval] at he
  cases Option.some.inj he
  exact ⟨hf,by simpa [cmLane,TV.val,cmVal] using hv⟩

private theorem cmt_encode_signed (z : TV) (hz : SignedFitted z) :
    z = ⟨{w := z.ty.w, arith := .signed, bp := z.ty.bp}, toBits z.ty.w z.val⟩ := by
  cases z with
  | mk ty bits =>
    cases ty with
    | mk w a bp b =>
      rcases hz with ⟨_,hs,hb,hbits⟩
      simp only at hs hb hbits ⊢
      subst a
      subst b
      simp [TV.val,toBits_ofBits,Nat.mod_eq_of_lt hbits]

private theorem cmt_sum_spec (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool) (A : ℕ)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa)
    (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb) :
    Prim.evalComb (.addFull (if imag then c.conj else !c.conj) A)
      [cmultProductValue c ar ai br bi (if imag then 2 else 0),
       cmultProductValue c ar ai br bi (if imag then 3 else 1)] =
        some (cmultSumValue c ar ai br bi imag) ∧
    SignedFitted (cmultSumValue c ar ai br bi imag) ∧
    (cmultSumValue c ar ai br bi imag).val =
      (if imag then cmImag c ar ai br bi else cmReal c ar ai br bi) := by
  let x := cmultProductValue c ar ai br bi (if imag then 2 else 0)
  let y := cmultProductValue c ar ai br bi (if imag then 3 else 1)
  have hx := cmultProduct_fitted_val c ar ai br bi (if imag then 2 else 0) hwa hwb har hai hbr hbi
  have hy := cmultProduct_fitted_val c ar ai br bi (if imag then 3 else 1) hwa hwb har hai hbr hbi
  have hbp : x.ty.bp = y.ty.bp := by rfl
  obtain ⟨z,he,hw,hbz,hf,hv⟩ := evalComb_addFull_signed x y hx.1 hy.1 hbp
    (if imag then c.conj else !c.conj) A
  have hr : (if (if imag then c.conj else !c.conj) then x.val - y.val else x.val + y.val) =
      (if imag then cmImag c ar ai br bi else cmReal c ar ai br bi) := by
    rw [hx.2,hy.2]
    cases imag <;> simp [cmultProductABits,cmultProductBBits,cmReal,cmImag]
  have hz : z = cmultSumValue c ar ai br bi imag := by
    have hez := cmt_encode_signed z hf
    rw [hw,hbz,hv,hr] at hez
    simpa [x,y,cmultProductValue,cmultProductTy,cmultSumValue,cmultSumTy] using hez
  subst z
  exact ⟨he,hf,hv.trans hr⟩

/-- Actual full-precision AddSub primitive on the appropriate product pair. -/
theorem cmultSum_eval (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool) (A : ℕ)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa)
    (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb) :
    Prim.evalComb (.addFull (if imag then c.conj else !c.conj) A)
      [cmultProductValue c ar ai br bi (if imag then 2 else 0),
       cmultProductValue c ar ai br bi (if imag then 3 else 1)] =
        some (cmultSumValue c ar ai br bi imag) :=
  (cmt_sum_spec c ar ai br bi imag A hwa hwb har hai hbr hbi).1

/-- The sum/difference is fitted and decodes to the exact mathematical component. -/
theorem cmultSum_fitted_val (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa)
    (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb) :
    SignedFitted (cmultSumValue c ar ai br bi imag) ∧
      (cmultSumValue c ar ai br bi imag).val =
        (if imag then cmImag c ar ai br bi else cmReal c ar ai br bi) :=
  (cmt_sum_spec c ar ai br bi imag 0 hwa hwb har hai hbr hbi).2

/-- Actual Convert primitive applied to a full-precision component. -/
theorem cmultConvert_eval (c : CmultSyncCfg) (ar ai br bi : ℕ) (imag : Bool) (C : ℕ)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa)
    (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb) :
    Prim.evalComb (.xconvert .signed c.wo c.bpo c.q c.o C)
      [cmultSumValue c ar ai br bi imag] = some (cmultConvertValue c ar ai br bi imag) := by
  have hv := (cmultSum_fitted_val c ar ai br bi imag hwa hwb har hai hbr hbi).2
  simp only [Prim.evalComb,cmultConvertValue,cmWord]
  rw [hv]
  rfl

private theorem cmt_val_zero (w : ℕ) : cmVal w 0 = 0 := by
  simp [cmVal,ofBits]

private theorem cmt_requant_zero (q : Quant) (bin bout : ℤ) : requant q 0 bin bout = 0 := by
  unfold requant
  split_ifs
  · simp
  · simp [Casper.Fixed.round,show (0 : ℤ) < 2^((bin-bout).toNat) by positivity]

private theorem cmt_fit_zero (o : Ovf) (w : ℕ) : fit o true w 0 = 0 := by
  have hp : (0 : ℤ) < 2^(w-1) := by positivity
  cases o with
  | wrap => simp [fit,show ¬ (2 : ℤ)^(w-1) ≤ 0 by omega]
  | saturate =>
    simp [fit,lo,hi,min_eq_right (show (0 : ℤ) ≤ 2^(w-1)-1 by omega)]

theorem cmultProduct_zero (c : CmultSyncCfg) (q : ℕ) :
    cmultProductValue c 0 0 0 0 q = ⟨cmultProductTy c,0⟩ := by
  simp [cmultProductValue,cmultProductABits,cmultProductBBits,cmt_val_zero,toBits]

theorem cmultSum_zero (c : CmultSyncCfg) (imag : Bool) :
    cmultSumValue c 0 0 0 0 imag = ⟨cmultSumTy c,0⟩ := by
  cases imag <;> simp [cmultSumValue,cmReal,cmImag,cmt_val_zero,toBits]

/-- Zero remains zero for every quantization and overflow mode, even at width zero. -/
theorem cmWord_zero (c : CmultSyncCfg) : cmWord c 0 = 0 := by
  simp [cmWord,cmt_requant_zero,cmt_fit_zero,toBits]

theorem cmultConvert_zero (c : CmultSyncCfg) (imag : Bool) :
    cmultConvertValue c 0 0 0 0 imag = ⟨{w := c.wo,arith := .signed,bp := c.bpo},0⟩ := by
  cases imag <;> simp [cmultConvertValue,cmReal,cmImag,cmt_val_zero,cmWord_zero]

theorem cmOutput_zero (c : CmultSyncCfg) :
    cmOutput c 0 0 0 0 = ⟨{w := c.wo+c.wo},0⟩ := by
  simp [cmOutput,cmReal,cmImag,cmt_val_zero,cmWord_zero]

end Casper.Blocks
