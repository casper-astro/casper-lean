import CasperLean.Blocks.FirColContract
import CasperLean.Blocks.FirTapArithmetic

/-!
Exact numerical and timing contracts for the complete resolved FIR column.
The principal contract admits arbitrary fixed per-input types, integer binary
points, and raw bit histories. Multipliers encode their outputs, so their
outputs are fitted even when an arbitrary represented input is not. The stronger
unwrapped dot-product corollary states the necessary operand encoding premises.
-/

namespace Casper.FirCol

open Casper.HW Casper.Fixed Casper.Blocks
open Casper.Blocks.AdderTreeFamily

abbrev InputTypes := Nat → FirTap.Lane → Ty
abbrev InputBits := Nat → FirTap.Lane → Nat → Nat

def inputWord (ty : InputTypes) (bits : InputBits)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) : TV :=
  ⟨ty i lane, bits i lane t⟩

def typedInputs (ty : InputTypes) (bits : InputBits) : Inputs :=
  fun i lane t => some (inputWord ty bits i lane t)

theorem typed_inputs_total (c : Config) (ty : InputTypes) (bits : InputBits) :
    TotalInputs c (typedInputs ty bits) := by
  intro i hi lane t
  exact ⟨inputWord ty bits i lane t, rfl⟩

/-- Output metadata depends on the resolved mode and operand types, not bits. -/
def productType (c : Config) (r : TapInheritance) (ty : InputTypes)
    (i : Nat) (lane : FirTap.Lane) : Ty :=
  (productWord c r i lane ⟨ty i lane, 0⟩).ty

theorem productWord_type (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (ty : Ty) (bits : Nat) :
    (productWord c r i lane ⟨ty, bits⟩).ty =
      (productWord c r i lane ⟨ty, 0⟩).ty := by
  unfold productWord
  cases lane.precision (tapConfig c r i) <;> rfl

theorem product_input_type (c : Config) (r : TapInheritance)
    (ty : InputTypes) (bits : InputBits) (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    (productWord c r i lane (inputWord ty bits i lane t)).ty =
      productType c r ty i lane :=
  productWord_type c r i lane (ty i lane) (bits i lane t)

theorem productWord_fitted (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) (hw : 0 < c.coeffWidth) :
    FixedFitted (productWord c r i lane v) := by
  refine ⟨?_, FirTap.product_bits_bound _ _ _⟩
  intro hs
  unfold productWord
  cases lane.precision (tapConfig c r i) with
  | full =>
      refine ⟨rfl, ?_⟩
      change 0 < c.coeffWidth + v.ty.w
      omega
  | user a q o => exact ⟨rfl, by change 0 < (18 : Nat); decide⟩

theorem product_type_positive (c : Config) (r : TapInheritance) (ty : InputTypes)
    (i : Nat) (lane : FirTap.Lane) (hw : 0 < c.coeffWidth) :
    0 < (productType c r ty i lane).w ∧
      (productType c r ty i lane).bool = false := by
  unfold productType productWord
  cases lane.precision (tapConfig c r i) with
  | full =>
      constructor
      · change 0 < c.coeffWidth + (ty i lane).w
        omega
      · rfl
  | user a q o => exact ⟨by change 0 < (18 : Nat); decide, rfl⟩

def productTypes (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) : List Ty :=
  (List.range c.nInputs).map fun i => productType c r ty i lane

def sumType (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) : Ty :=
  treeFixedTyList (productTypes c r ty lane)

def sumBP (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) : Int :=
  maxBpList (productTypes c r ty lane)

def alignedProduct (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (B : Int) (i s : Nat) : Int :=
  (productWord c r i lane (inputWord ty bits i lane s)).val *
    2 ^ (B - (productType c r ty i lane).bp).toNat

/-- An independently specified weighted frame. Each multiplication has its
actual resolved coefficient saturation, precision, quantization, and overflow;
the tree adds these product codes exactly at their common finest binary point. -/
def frameSum (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (s : Nat) : Int :=
  ((List.range c.nInputs).map fun i =>
    alignedProduct c r ty bits lane (sumBP c r ty lane) i s).sum

def sumWord (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (t : Nat) : TV :=
  ⟨sumType c r ty lane, toBits (sumType c r ty lane).w
    (if sumLatency c ≤ t then frameSum c r ty bits lane (t - sumLatency c) else 0)⟩

theorem sum_type_binary_point (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) :
    (sumType c r ty lane).bp = sumBP c r ty lane := by
  exact treeFixedTyList_bp _ (by simpa [productTypes] using hn)

theorem sum_type_signed_iff (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) :
    (sumType c r ty lane).arith = .signed ↔
      ∃ i < c.nInputs, (productType c r ty i lane).arith = .signed := by
  rw [sumType, treeFixedTyList_signed_iff _ (by simpa [productTypes] using hn)]
  simp [productTypes]

theorem sum_type_numeric (c : Config) (r : TapInheritance) (ty : InputTypes)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    0 < (sumType c r ty lane).w ∧ (sumType c r ty lane).bool = false := by
  apply pairTree_forall addFullTy id {w := 0}
    (fun t => 0 < t.w ∧ t.bool = false)
    (fun a b _ _ => ⟨addFullTy_width_pos a b, rfl⟩) (fun _ h => h)
    (productTypes c r ty lane) (by simpa [productTypes] using hn)
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  exact product_type_positive c r ty i lane hw

/-- Product latency and present-zero startup, for every prefix. No desired
output behavior is a premise: this follows directly from the independent tap
arithmetic and its optional-history specification. -/
theorem productSpec_fixed_rep (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (i : Nat) (lane : FirTap.Lane) (B : Int) (T : Nat)
    (hw : 0 < c.coeffWidth) :
    FixedRep T B (productType c r ty i lane) c.multLatency
      (alignedProduct c r ty bits lane B i)
      (productSpec c r (typedInputs ty bits) i lane) := by
  intro t ht
  by_cases hm : c.multLatency ≤ t
  · let v := productWord c r i lane (inputWord ty bits i lane (t - c.multLatency))
    refine ⟨v, ?_, product_input_type c r ty bits i lane _,
      productWord_fitted c r i lane _ hw, ?_⟩
    · simp [productSpec, FirTap.delaySpec, typedInputs, hm, v]
    · simp [hm, alignedProduct, v]
  · let v := productWord c r i lane (inputWord ty bits i lane t)
    have hfit : FixedFitted v := productWord_fitted c r i lane _ hw
    refine ⟨{v with bits := 0}, ?_, product_input_type c r ty bits i lane t,
      hfit.zero_fitted.1, ?_⟩
    · simp [productSpec, FirTap.delaySpec, typedInputs, hm, v]
    · rw [hfit.zero_fitted.2]
      simp [hm]

def fixedProductLanes (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) : List FixedLane :=
  (List.range c.nInputs).map fun i =>
    (productType c r ty i lane,
      alignedProduct c r ty bits lane (sumBP c r ty lane) i,
      productSpec c r (typedInputs ty bits) i lane)

/-- All internal full-precision additions and balanced odd-tail delays are
discharged by the accepted tree induction, using proved product facts. -/
theorem sum_fixed_rep (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (T : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    FixedRep T (sumBP c r ty lane) (sumType c r ty lane) (sumLatency c)
      (frameSum c r ty bits lane) (sumSpec c r (typedInputs ty bits) lane) := by
  let zs := fixedProductLanes c r ty bits lane
  have hzlen : zs.length = c.nInputs := by simp [zs, fixedProductLanes]
  have hzpos : 0 < zs.length := by omega
  have hz : ∀ z ∈ zs, FixedLaneOk T (sumBP c r ty lane) c.multLatency z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    constructor
    · exact le_maxBpList (productTypes c r ty lane) (productType c r ty i lane)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · exact productSpec_fixed_rep c r ty bits i lane (sumBP c r ty lane) T hw
  have htree := (fixedLaneTree_ok T (sumBP c r ty lane) c.addLatency zs
    hzpos c.multLatency hz).2
  have htypes : zs.map (·.1) = productTypes c r ty lane := by
    simp [zs, fixedProductLanes, productTypes, List.map_map]
  have hstreams : zs.map (·.2.2) =
      (List.range c.nInputs).map (fun i => productSpec c r (typedInputs ty bits) i lane) := by
    simp [zs, fixedProductLanes, List.map_map]
  have hsignal : (fixedLaneTree c.addLatency zs).2.1 = frameSum c r ty bits lane := by
    funext s
    rw [fixedLaneTree_signal _ _ hzpos]
    simp [zs, fixedProductLanes, frameSum, List.map_map, Function.comp_def]
  rw [fixedLaneTree_ty, htypes, fixedLaneTree_stream, hstreams, hsignal, hzlen] at htree
  exact htree

/-- Principal numerical theorem: actual hierarchical execution returns a
present, fitted word of the exact recursively inferred type. Its decoded value
is the complete aligned product sum from the single contributing input frame,
or zero throughout pipeline fill. Arbitrarily long operation is quantified. -/
theorem sum_numeric_contract (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    ∃ v, execute c r (typedInputs ty bits) sync (.sum lane) t = some v ∧
      v.ty = sumType c r ty lane ∧ FixedFitted v ∧
      v.val = if sumLatency c ≤ t then frameSum c r ty bits lane (t - sumLatency c) else 0 := by
  obtain ⟨v, hv, hty, hf, hval⟩ := sum_fixed_rep c r ty bits lane t hn hw t le_rfl
  refine ⟨v, ?_, hty, hf, ?_⟩
  · rw [execute_correct]
    exact hv
  · simpa [sum_type_binary_point c r ty lane hn] using hval

theorem sum_word_contract (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    execute c r (typedInputs ty bits) sync (.sum lane) t =
      some (sumWord c r ty bits lane t) := by
  obtain ⟨v, hv, hty, hf, hval⟩ := sum_numeric_contract c r ty bits sync lane t hn hw
  rw [hv, hf.eq_toBits_val, hty, hval]
  rfl

theorem sum_word_fitted (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    FixedFitted (sumWord c r ty bits lane t) ∧
      (sumWord c r ty bits lane t).val =
        if sumLatency c ≤ t then frameSum c r ty bits lane (t - sumLatency c) else 0 := by
  let sync : FirTap.Lane → Stream := fun _ _ => none
  obtain ⟨v, hv, hty, hf, hval⟩ := sum_numeric_contract c r ty bits sync lane t hn hw
  have he : v = sumWord c r ty bits lane t := by
    rw [hf.eq_toBits_val, hty, hval]
    rfl
  simpa [he] using And.intro hf hval

theorem sum_delivery (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    ∃ v, execute c r (typedInputs ty bits) sync (.sum lane) (s + sumLatency c) = some v ∧
      v.ty = sumType c r ty lane ∧ FixedFitted v ∧
      v.val = frameSum c r ty bits lane s := by
  simpa using sum_numeric_contract c r ty bits sync lane (s + sumLatency c) hn hw

theorem sum_startup_zero (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) (ht : t < sumLatency c) :
    execute c r (typedInputs ty bits) sync (.sum lane) t =
      some ⟨sumType c r ty lane, 0⟩ := by
  rw [sum_word_contract c r ty bits sync lane t hn hw]
  simp [sumWord, show ¬sumLatency c ≤ t by omega, toBits]

/-- The forwarding outputs keep raw input metadata and bits after exactly one
clock. Their latency is independent of both arithmetic pipeline settings. -/
theorem forward_typed_contract (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (i : Nat)
    (lane : FirTap.Lane) (t : Nat) (hi : i < c.nInputs) :
    execute c r (typedInputs ty bits) sync (.forward i lane) t =
      some ⟨ty i lane, if 1 ≤ t then bits i lane (t - 1) else 0⟩ := by
  rw [execute_correct]
  simp only [spec, hi, ↓reduceIte, forwardSpec, FirTap.delaySpec, typedInputs,
    Option.bind_some]
  by_cases ht : 1 ≤ t <;> simp [ht, inputWord]

theorem coefficient_saturation (c : Config) (r : TapInheritance) (i : Nat)
    (hw : 0 < c.coeffWidth) :
    (coefficientWord c r i).val =
      max (lo ((r i).coeffArith = .signed ∧ ¬(r i).coeffBool) c.coeffWidth)
        (min (hi ((r i).coeffArith = .signed ∧ ¬(r i).coeffBool) c.coeffWidth)
          (c.coefficient i)) :=
  FirTap.coefficient_saturation (tapConfig c r i) hw

/-- Full precision still wraps arbitrary non-fitted represented input words;
this unconditional formula does not smuggle in input encoding assumptions. -/
theorem product_full_wrap (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) (hw : 0 < c.coeffWidth)
    (hm : lane.precision (tapConfig c r i) = .full) :
    (productWord c r i lane v).val =
      fit .wrap ((coefficientWord c r i).ty.arith = .signed ∨ v.ty.arith = .signed)
        (c.coeffWidth + v.ty.w) ((coefficientWord c r i).val * v.val) := by
  unfold productWord
  rw [hm]
  exact FirTap.product_full_decoded _ _ (by change 0 < c.coeffWidth + v.ty.w; omega)

theorem product_user_quantization (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) (a : Arith) (q : Quant) (o : Ovf)
    (hm : lane.precision (tapConfig c r i) = .user a q o) :
    (productWord c r i lane v).val = fit o (a = .signed) 18
      (requant q ((coefficientWord c r i).val * v.val)
        (c.coeffBP + v.ty.bp) 17) := by
  unfold productWord
  rw [hm]
  exact FirTap.product_user_decoded _ _ _ _ _

/-- All seven rounding modes, including every signed half-way tie rule. -/
theorem product_user_rounding (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) (a : Arith) (q : Quant) (o : Ovf)
    (hm : lane.precision (tapConfig c r i) = .user a q o) :
    (productWord c r i lane v).val = fit o (a = .signed) 18
      (let z := (coefficientWord c r i).val * v.val
       let bp := c.coeffBP + v.ty.bp
       if 17 ≥ bp then z * 2 ^ (17 - bp).toNat
       else
         let shift := (bp - 17).toNat
         let divisor := (2 : Int) ^ shift
         let quotient := z / divisor
         let remainder := z % divisor
         if q = .truncate then quotient
         else if 2 * remainder < divisor then quotient
         else if divisor < 2 * remainder then quotient + 1
         else match q with
           | .truncate | .roundDown => quotient
           | .roundUp => quotient + 1
           | .roundEven => quotient + quotient % 2
           | .roundOdd => quotient + 1 - quotient % 2
           | .roundInf => if 0 ≤ z then quotient + 1 else quotient
           | .roundZero => if z < 0 then quotient + 1 else quotient) := by
  calc
    (productWord c r i lane v).val =
        (FirTap.product (.user a q o) (coefficientWord c r i) v).val :=
      congrArg (fun mode => (FirTap.product mode (coefficientWord c r i) v).val) hm
    _ = _ := by
      have h := FirTap.product_user_rounding a q o (coefficientWord c r i) v
      have hbp : (coefficientWord c r i).ty.bp = c.coeffBP := rfl
      rw [hbp] at h
      cases q <;> exact h

/-- Exact coefficient-times-input arithmetic with headroom discharged from
ordinary operand encoding, including mixed signed/unsigned multiplication. -/
theorem product_full_exact (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) (hw : 0 < c.coeffWidth)
    (hb : (r i).coeffBool = false) (hv : FirTap.Fitted v)
    (hm : lane.precision (tapConfig c r i) = .full) :
    (productWord c r i lane v).val =
      fit .saturate ((r i).coeffArith = .signed) c.coeffWidth (c.coefficient i) * v.val := by
  unfold productWord coefficientWord
  rw [hm]
  exact FirTap.coefficient_product_exact (tapConfig c r i) v hw hb hv

def fullPrecisionFrame (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (s : Nat) : Int :=
  ((List.range c.nInputs).map fun i =>
    (fit .saturate ((r i).coeffArith = .signed) c.coeffWidth (c.coefficient i) *
      (inputWord ty bits i lane s).val) *
      2 ^ (sumBP c r ty lane - (productType c r ty i lane).bp).toNat).sum

theorem full_precision_frame_sum (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (lane : FirTap.Lane) (s : Nat) (hw : 0 < c.coeffWidth)
    (hbool : ∀ i < c.nInputs, (r i).coeffBool = false)
    (hfit : ∀ i < c.nInputs, FirTap.Fitted (inputWord ty bits i lane s))
    (hmode : ∀ i < c.nInputs, lane.precision (tapConfig c r i) = .full) :
    frameSum c r ty bits lane s = fullPrecisionFrame c r ty bits lane s := by
  unfold frameSum fullPrecisionFrame
  congr 1
  apply List.map_congr_left
  intro i hi
  have hil := List.mem_range.mp hi
  unfold alignedProduct
  rw [product_full_exact c r i lane _ hw (hbool i hil) (hfit i hil) (hmode i hil)]

theorem full_precision_delivery (c : Config) (r : TapInheritance) (ty : InputTypes)
    (bits : InputBits) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth)
    (hbool : ∀ i < c.nInputs, (r i).coeffBool = false)
    (hfit : ∀ i < c.nInputs, FirTap.Fitted (inputWord ty bits i lane s))
    (hmode : ∀ i < c.nInputs, lane.precision (tapConfig c r i) = .full) :
    ∃ v, execute c r (typedInputs ty bits) sync (.sum lane) (s + sumLatency c) = some v ∧
      v.ty = sumType c r ty lane ∧ FixedFitted v ∧
      v.val = fullPrecisionFrame c r ty bits lane s := by
  rw [← full_precision_frame_sum c r ty bits lane s hw hbool hfit hmode]
  exact sum_delivery c r ty bits sync lane s hn hw

end Casper.FirCol
