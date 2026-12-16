import CasperLean.Blocks.CmultFamilyArithmetic

/-!
Numerical nodes of the resolved `casper_library_bus/bus_mult` family at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.
Scalar `Mult` respects each lane's signedness and output type. Complex/complex
fixed lanes use `casper_library_multipliers/cmult` when all three type selectors
are signed (`1`), and `typed_complex_product` (widening non-signed inputs to
`(width + 1)` signed before four full-precision products, add/sub, and typed
`Convert`) otherwise; in both paths, fixed complex arithmetic respects
`signedA`, `signedB`, and `signedOut` (CASPER-087 fixed upstream).
Floating primitives use the accepted cmult model's explicit integer-only
rounding, signed-zero, infinity, NaN, and subnormal-flushing convention.
Exact vendor equivalence remains an external correspondence boundary.
-/

namespace Casper.BusMultFamily

open Casper.CmultFamily

inductive ArithmeticMode where
  | fixedScalar
  | fixedComplex
  | floatingScalar
  | floatingComplex
  deriving DecidableEq, Repr

structure LaneFormat where
  widthA : Nat
  widthB : Nat
  widthOut : Nat
  pointA : Int
  pointB : Int
  pointOut : Int
  signedA : Bool
  signedB : Bool
  signedOut : Bool
  quantization : Quant
  overflow : Overflow
  floatFormat : FloatFormat
  mode : ArithmeticMode
  deriving DecidableEq, Repr

def LaneFormat.outputWidth (f : LaneFormat) : Nat :=
  match f.mode with
  | .fixedScalar => f.widthOut
  | .fixedComplex => f.widthOut + f.widthOut
  | .floatingScalar => f.floatFormat.width
  | .floatingComplex => f.floatFormat.width + f.floatFormat.width

def decodeFixed (signed : Bool) (width raw : Nat) : Int :=
  if signed then signedDecode width raw else (raw % 2 ^ width : Nat)

def unsignedUpper (width : Nat) : Int := (2 : Int) ^ width - 1

/-- Unsigned scalar conversion is distinct from the signed `cmult` converter.
All binary points are integers; in particular negative points are retained. -/
def convertUnsigned (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  if width = 0 then .error .invalidWidth
  else
    let y := requantize quant value inPoint outPoint
    match overflow with
    | .wrap => .ok (wordBits width y)
    | .saturate =>
        if y < 0 then .ok 0
        else if unsignedUpper width < y then .ok (wordBits width (unsignedUpper width))
        else .ok (wordBits width y)
    | .flagError =>
        if y < 0 ∨ unsignedUpper width < y then .error (.overflow y width)
        else .ok (wordBits width y)

/-- Public unsigned conversion uses the mathematical quantization cases,
range clipping, and Euclidean low-word encoding, independently of the nodes. -/
def convertUnsignedSpec (quant : Quant) (overflow : Overflow) (width : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  let y := requantizeSpec quant value inPoint outPoint
  if width = 0 then .error .invalidWidth
  else match overflow with
    | .wrap => .ok ((y % (2 : Int) ^ width).toNat)
    | .saturate =>
        let clipped := if y < 0 then 0
          else if (2 : Int) ^ width - 1 < y then (2 : Int) ^ width - 1 else y
        .ok ((clipped % (2 : Int) ^ width).toNat)
    | .flagError =>
        if y < 0 ∨ (2 : Int) ^ width - 1 < y then .error (.overflow y width)
        else .ok ((y % (2 : Int) ^ width).toNat)

theorem convertUnsigned_eq_spec (q : Quant) (o : Overflow) (w : Nat)
    (a b z : Int) :
    convertUnsigned q o w a b z = convertUnsignedSpec q o w a b z := by
  by_cases hw : w = 0
  · simp [convertUnsigned, convertUnsignedSpec, hw]
  · cases o with
    | wrap =>
        simp [convertUnsigned, convertUnsignedSpec, hw, requantize_eq_spec, wordBits]
    | flagError =>
        simp [convertUnsigned, convertUnsignedSpec, hw, requantize_eq_spec,
          wordBits, unsignedUpper]
    | saturate =>
        by_cases hlo : requantizeSpec q z a b < 0
        · simp [convertUnsigned, convertUnsignedSpec, hw, requantize_eq_spec,
            hlo]
        · by_cases hhi : (2 : Int) ^ w - 1 < requantizeSpec q z a b
          · simp [convertUnsigned, convertUnsignedSpec, hw, requantize_eq_spec,
              wordBits, unsignedUpper, hlo, hhi]
          · simp [convertUnsigned, convertUnsignedSpec, hw, requantize_eq_spec,
              wordBits, unsignedUpper, hlo, hhi]

def convertScalar (signed : Bool) (q : Quant) (o : Overflow) (w : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  if signed then convertFixed q o w inPoint outPoint value
  else convertUnsigned q o w inPoint outPoint value

def convertScalarSpec (signed : Bool) (q : Quant) (o : Overflow) (w : Nat)
    (inPoint outPoint value : Int) : Except ArithmeticError Nat :=
  if signed then convertFixedSpec q o w inPoint outPoint value
  else convertUnsignedSpec q o w inPoint outPoint value

theorem convertScalar_eq_spec (signed : Bool) (q : Quant) (o : Overflow) (w : Nat)
    (a b z : Int) :
    convertScalar signed q o w a b z = convertScalarSpec signed q o w a b z := by
  cases signed <;> simp [convertScalar, convertScalarSpec,
    convertFixed_eq_spec, convertUnsigned_eq_spec]

theorem decodeFixed_unsigned_range (width raw : Nat) :
    0 ≤ decodeFixed false width raw ∧
      decodeFixed false width raw ≤ unsignedUpper width := by
  have hbits := Nat.mod_lt raw (Nat.two_pow_pos width)
  change (0 : Int) ≤ (raw % 2 ^ width : Nat) ∧
    (raw % 2 ^ width : Nat) ≤ ((2 ^ width : Nat) : Int) - 1
  omega

theorem decodeFixed_signed_range (width raw : Nat) (hw : 0 < width) :
    signedLower width ≤ decodeFixed true width raw ∧
      decodeFixed true width raw ≤ signedUpper width :=
  signedDecode_range width raw hw

theorem convertUnsigned_output_bounded (q : Quant) (o : Overflow) (w : Nat)
    (a b z : Int) (bits : Nat)
    (result : convertUnsigned q o w a b z = .ok bits) : bits < 2 ^ w := by
  by_cases hw : w = 0
  · simp [convertUnsigned, hw] at result
  · cases o with
    | wrap =>
        simp [convertUnsigned, hw] at result
        rw [← result]
        exact wordBits_bounded _ _
    | saturate =>
        by_cases hlo : requantize q z a b < 0
        · simp [convertUnsigned, hw, hlo] at result
          rw [← result]
          exact Nat.two_pow_pos w
        · by_cases hhi : unsignedUpper w < requantize q z a b
          · simp [convertUnsigned, hw, hlo, hhi] at result
            rw [← result]
            exact wordBits_bounded _ _
          · simp [convertUnsigned, hw, hlo, hhi] at result
            rw [← result]
            exact wordBits_bounded _ _
    | flagError =>
        by_cases hbad : requantize q z a b < 0 ∨ unsignedUpper w < requantize q z a b
        · simp [convertUnsigned, hw, hbad] at result
        · simp [convertUnsigned, hw, hbad] at result
          rw [← result]
          exact wordBits_bounded _ _

theorem convertScalar_output_bounded (signed : Bool) (q : Quant) (o : Overflow)
    (w : Nat) (a b z : Int) (bits : Nat)
    (result : convertScalar signed q o w a b z = .ok bits) : bits < 2 ^ w := by
  cases signed with
  | false => exact convertUnsigned_output_bounded q o w a b z bits result
  | true => exact convertFixed_output_bounded q o w a b z bits result

theorem quantize_zero (q : Quant) (drop : Nat) : quantize q 0 drop = 0 := by
  have hp : (0 : Int) < 2 ^ drop := Int.pow_pos (by decide)
  have hn : ¬ (2 : Int) ^ drop < 0 := by omega
  have hz : (2 : Int) ^ drop ≠ 0 := by omega
  cases q <;> simp [quantize, hn, hz]

theorem requantize_zero (q : Quant) (inPoint outPoint : Int) :
    requantize q 0 inPoint outPoint = 0 := by
  unfold requantize
  split <;> simp [quantize_zero]

theorem convertScalar_zero (signed : Bool) (q : Quant) (o : Overflow)
    (width : Nat) (hw : 0 < width) (inPoint outPoint : Int) :
    convertScalar signed q o width inPoint outPoint 0 = .ok 0 := by
  have hzero : width ≠ 0 := by omega
  have hs : (0 : Int) < 2 ^ (width - 1) := Int.pow_pos (by decide)
  have hu : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hsl : ¬ (0 : Int) < -(2 : Int) ^ (width - 1) := by omega
  have hsu : ¬ (2 : Int) ^ (width - 1) - 1 < 0 := by omega
  have huu : ¬ (2 : Int) ^ width - 1 < 0 := by omega
  cases signed <;> cases o <;>
    simp [convertScalar, convertUnsigned, convertFixed, requantize_zero,
      hzero, signedLower, signedUpper, unsignedUpper, hsu, huu, wordBits] <;> omega

abbrev LaneProducts := Sum (Products Int) (Products Nat)
abbrev LaneSums := Sum (Int × Int) (Nat × Nat)
abbrev LaneResult := Except ArithmeticError Nat

def packResults (width : Nat) (real imag : LaneResult) : LaneResult := do
  let re ← real
  let im ← imag
  pure (packComplex width re im)

theorem packResults_bounded (width bits : Nat) (real imag : LaneResult)
    (h : packResults width real imag = .ok bits) :
    bits < 2 ^ (width + width) := by
  cases real with
  | error error =>
      change Except.error error = Except.ok bits at h
      cases h
  | ok re =>
      cases imag with
      | error error =>
          change Except.error error = Except.ok bits at h
          cases h
      | ok im =>
          change Except.ok (packComplex width re im) = Except.ok bits at h
          have hb := Except.ok.inj h
          rw [← hb]
          exact packComplex_bounded width re im

/-- Literal scalar product, or the four product nodes of `cmult` / `typed_complex_product`.
The products are ordered rr, ii, ir, ri. Fixed complex lanes decode each operand
according to its signedness (`signedA`, `signedB`), matching both `cmult` (all signed)
and `typed_complex_product` (exact unsigned-to-signed widening). -/
def productStage (f : LaneFormat) (a b : Nat) : LaneProducts :=
  match f.mode with
  | .fixedScalar =>
      .inl ⟨decodeFixed f.signedA f.widthA a * decodeFixed f.signedB f.widthB b, 0, 0, 0⟩
  | .fixedComplex =>
      let aa := unpackComplex f.widthA a
      let bb := unpackComplex f.widthB b
      .inl (fourProducts (decodeFixed f.signedA f.widthA aa.1) (decodeFixed f.signedA f.widthA aa.2)
        (decodeFixed f.signedB f.widthB bb.1) (decodeFixed f.signedB f.widthB bb.2))
  | .floatingScalar => .inr ⟨mulFloat f.floatFormat a b, 0, 0, 0⟩
  | .floatingComplex =>
      let aa := unpackComplex f.floatFormat.width a
      let bb := unpackComplex f.floatFormat.width b
      .inr ⟨mulFloat f.floatFormat aa.1 bb.1, mulFloat f.floatFormat aa.2 bb.2,
        mulFloat f.floatFormat aa.2 bb.1, mulFloat f.floatFormat aa.1 bb.2⟩

/-- Scalar lanes have no adder. Complex lanes wire rr-ii and ir+ri;
the parent always sets conjugated=off. -/
def sumStage (f : LaneFormat) : LaneProducts → LaneSums
  | .inl p =>
      .inl (if f.mode = .fixedComplex then (p.rr - p.ii, p.ir + p.ri) else (p.rr, 0))
  | .inr p =>
      .inr (if f.mode = .floatingComplex then
        (subFloat f.floatFormat p.rr p.ii, addFloat f.floatFormat p.ir p.ri)
        else (p.rr, 0))

/-- User-defined scalar conversion or two typed complex converts (`cmult` when all
three types are signed, `typed_complex_product` otherwise); floating products
bypass the fixed-point converter. The output Reinterpret is bit-preserving. -/
def convertStage (f : LaneFormat) : LaneSums → LaneResult
  | .inl sums =>
      if f.mode = .fixedComplex then
        packResults f.widthOut
          (convertScalar f.signedOut f.quantization f.overflow f.widthOut
            (f.pointA + f.pointB) f.pointOut sums.1)
          (convertScalar f.signedOut f.quantization f.overflow f.widthOut
            (f.pointA + f.pointB) f.pointOut sums.2)
      else convertScalar f.signedOut f.quantization f.overflow f.widthOut
        (f.pointA + f.pointB) f.pointOut sums.1
  | .inr sums =>
      .ok (if f.mode = .floatingComplex then
        packComplex f.floatFormat.width sums.1 sums.2 else sums.1)

def arithmeticImpl (f : LaneFormat) (a b : Nat) : LaneResult :=
  convertStage f (sumStage f (productStage f a b))

/-- Independent pointwise public contract. It does not call any arithmetic
stage: fixed modes use mathematical products/sums and the independently
specified quantizer, while floating modes spell out the primitive sequence. -/
def arithmeticSpec (f : LaneFormat) (a b : Nat) : LaneResult :=
  match f.mode with
  | .fixedScalar =>
      convertScalarSpec f.signedOut f.quantization f.overflow f.widthOut
        (f.pointA + f.pointB) f.pointOut
        (decodeFixed f.signedA f.widthA a * decodeFixed f.signedB f.widthB b)
  | .fixedComplex =>
      let aa := unpackComplex f.widthA a
      let bb := unpackComplex f.widthB b
      let ar := decodeFixed f.signedA f.widthA aa.1
      let ai := decodeFixed f.signedA f.widthA aa.2
      let br := decodeFixed f.signedB f.widthB bb.1
      let bi := decodeFixed f.signedB f.widthB bb.2
      do
        let re ← convertScalarSpec f.signedOut f.quantization f.overflow f.widthOut
          (f.pointA + f.pointB) f.pointOut (ar * br - ai * bi)
        let im ← convertScalarSpec f.signedOut f.quantization f.overflow f.widthOut
          (f.pointA + f.pointB) f.pointOut (ai * br + ar * bi)
        pure (packComplex f.widthOut re im)
  | .floatingScalar =>
      .ok (encodePrimitiveFloat f.floatFormat
        (mulFP (decodePrimitiveFloat f.floatFormat a)
          (decodePrimitiveFloat f.floatFormat b)))
  | .floatingComplex =>
      let aa := unpackComplex f.floatFormat.width a
      let bb := unpackComplex f.floatFormat.width b
      let rr := mulFloat f.floatFormat aa.1 bb.1
      let ii := mulFloat f.floatFormat aa.2 bb.2
      let ir := mulFloat f.floatFormat aa.2 bb.1
      let ri := mulFloat f.floatFormat aa.1 bb.2
      .ok (packComplex f.floatFormat.width
        (subFloat f.floatFormat rr ii) (addFloat f.floatFormat ir ri))

theorem arithmetic_composition (f : LaneFormat) (a b : Nat) :
    convertStage f (sumStage f (productStage f a b)) = arithmeticSpec f a b := by
  cases hm : f.mode <;>
    simp [productStage, sumStage, convertStage, arithmeticSpec, hm,
      fourProducts, convertScalar_eq_spec, mulFloat, packResults]

theorem arithmeticImpl_contract (f : LaneFormat) (a b : Nat) :
    arithmeticImpl f a b = arithmeticSpec f a b :=
  arithmetic_composition f a b

/-- Non-vacuous numerical operation for every positive-width scalar format,
all signedness choices, integer binary points, quantizers, and overflow modes. -/
theorem fixed_scalar_zero_productive (f : LaneFormat)
    (mode : f.mode = .fixedScalar) (hw : 0 < f.widthOut) :
    arithmeticImpl f 0 0 = .ok 0 := by
  have za : signedDecode f.widthA 0 = 0 := by
    have hp := Nat.two_pow_pos (f.widthA - 1)
    simp [signedDecode, show ¬ 2 ^ (f.widthA - 1) ≤ 0 by omega]
  have zb : signedDecode f.widthB 0 = 0 := by
    have hp := Nat.two_pow_pos (f.widthB - 1)
    simp [signedDecode, show ¬ 2 ^ (f.widthB - 1) ≤ 0 by omega]
  have da : decodeFixed f.signedA f.widthA 0 = 0 := by
    cases f.signedA <;> simp [decodeFixed, za]
  have db : decodeFixed f.signedB f.widthB 0 = 0 := by
    cases f.signedB <;> simp [decodeFixed, zb]
  simpa [arithmeticImpl, productStage, sumStage, convertStage, mode, da, db]
    using convertScalar_zero f.signedOut f.quantization f.overflow f.widthOut hw
      (f.pointA + f.pointB) f.pointOut

/-- Exact unsigned-to-signed widening used by `signed_components` in
`bus_mult_init.m`: reinterpreting/converting an unsigned `w`-bit word into a
signed `(w + 1)`-bit two's-complement word preserves its exact integer value. -/
theorem typed_complex_widening_exact (w raw : Nat) :
    signedDecode (w + 1) (raw % 2 ^ w) = decodeFixed false w raw := by
  have hlt : raw % 2 ^ w < 2 ^ w := Nat.mod_lt raw (Nat.two_pow_pos w)
  have hlt2 : raw % 2 ^ w < 2 ^ (w + 1) := by
    rw [Nat.pow_succ]
    omega
  simp only [signedDecode, decodeFixed, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt hlt2, Nat.add_sub_cancel]
  split
  · omega
  · rfl

/-- Full-precision headroom for `typed_complex_product` with arbitrary operand
signedness: widening unsigned operands by 1 bit (`wa'`, `wb'`) guarantees exact
non-overflowing products and add/sub results in `wa' + wb' + 1` signed bits. -/
theorem typed_complex_headroom (wa wb a b : Nat) (sa sb : Bool) (ha : 0 < wa) (hb : 0 < wb) :
    let wa' := if sa then wa else wa + 1
    let wb' := if sb then wb else wb + 1
    let ar := decodeFixed sa wa (unpackComplex wa a).1
    let ai := decodeFixed sa wa (unpackComplex wa a).2
    let br := decodeFixed sb wb (unpackComplex wb b).1
    let bi := decodeFixed sb wb (unpackComplex wb b).2
    (signedLower (wa' + wb' + 1) ≤ ar * br - ai * bi ∧
      ar * br - ai * bi ≤ signedUpper (wa' + wb' + 1)) ∧
    (signedLower (wa' + wb' + 1) ≤ ai * br + ar * bi ∧
      ai * br + ar * bi ≤ signedUpper (wa' + wb' + 1)) := by
  dsimp only
  have hrange : ∀ (s : Bool) (w x : Nat), 0 < w →
      signedLower (if s then w else w + 1) ≤ decodeFixed s w x ∧
      decodeFixed s w x ≤ signedUpper (if s then w else w + 1) := by
    intro s w x hw
    cases s with
    | true => simpa [decodeFixed] using signedDecode_range w x hw
    | false =>
      have h := signedDecode_range (w + 1) (x % 2 ^ w) (by omega)
      rwa [typed_complex_widening_exact] at h
  have hwa' : 0 < if sa then wa else wa + 1 := by cases sa <;> simp <;> omega
  have hwb' : 0 < if sb then wb else wb + 1 := by cases sb <;> simp <;> omega
  have har := hrange sa wa (unpackComplex wa a).1 ha
  have hai := hrange sa wa (unpackComplex wa a).2 ha
  have hbr := hrange sb wb (unpackComplex wb b).1 hb
  have hbi := hrange sb wb (unpackComplex wb b).2 hb
  constructor
  · exact signed_addsub_headroom ((if sa then wa else wa + 1) + (if sb then wb else wb + 1))
      (by omega) _ _
      (signed_mul_headroom _ _ hwa' hwb' _ _ har hbr)
      (signed_mul_headroom _ _ hwa' hwb' _ _ hai hbi) true
  · exact signed_addsub_headroom ((if sa then wa else wa + 1) + (if sb then wb else wb + 1))
      (by omega) _ _
      (signed_mul_headroom _ _ hwa' hwb' _ _ hai hbr)
      (signed_mul_headroom _ _ hwa' hwb' _ _ har hbi) false

/-- Floating Mult is full precision: fixed width, point and type output
settings do not change its numerical result or packed result width. -/
theorem floating_scalar_ignores_fixed_format (f : LaneFormat) (wa wb wo : Nat)
    (pa pb po : Int) (sa sb so : Bool) (q : Quant) (o : Overflow) (a b : Nat)
    (h : f.mode = .floatingScalar) :
    arithmeticSpec { f with
        widthA := wa, widthB := wb, widthOut := wo,
        pointA := pa, pointB := pb, pointOut := po,
        signedA := sa, signedB := sb, signedOut := so,
        quantization := q, overflow := o } a b = arithmeticSpec f a b := by
  simp [arithmeticSpec, h]

theorem fixed_scalar_output_bounded (f : LaneFormat) (a b bits : Nat)
    (mode : f.mode = .fixedScalar)
    (result : arithmeticImpl f a b = .ok bits) : bits < 2 ^ f.widthOut := by
  simp [arithmeticImpl, productStage, sumStage, convertStage, mode] at result
  exact convertScalar_output_bounded _ _ _ _ _ _ _ _ result

theorem fixed_complex_output_bounded (f : LaneFormat) (a b bits : Nat)
    (mode : f.mode = .fixedComplex)
    (result : arithmeticImpl f a b = .ok bits) :
    bits < 2 ^ (f.widthOut + f.widthOut) := by
  simp only [arithmeticImpl, productStage, mode, sumStage, convertStage,
    ite_true, fourProducts] at result
  exact packResults_bounded f.widthOut bits _ _ result

/-- The raw floating field concatenation fits its declared total width for
every exponent/fraction payload when the significand width is positive. -/
theorem floatFields_bounded (f : FloatFormat) (hs : 0 < f.significandWidth)
    (negative : Bool) (exponent fraction : Nat) :
    floatFields f negative exponent fraction < 2 ^ f.width := by
  have he := Nat.mod_lt exponent (Nat.two_pow_pos f.expWidth)
  have hf := Nat.mod_lt fraction (Nat.two_pow_pos f.fractionBits)
  have hm := Nat.mul_le_mul_right (2 ^ f.fractionBits)
    (show exponent % 2 ^ f.expWidth + 1 ≤ 2 ^ f.expWidth by omega)
  have hlo : (exponent % 2 ^ f.expWidth) * 2 ^ f.fractionBits +
      fraction % 2 ^ f.fractionBits <
      (exponent % 2 ^ f.expWidth + 1) * 2 ^ f.fractionBits := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hindex : f.width - 1 = f.expWidth + f.fractionBits := by
    simp only [FloatFormat.width, FloatFormat.fractionBits]
    omega
  have hwidth : f.width = (f.width - 1) + 1 := by
    simp only [FloatFormat.width]
    omega
  have low : (exponent % 2 ^ f.expWidth) * 2 ^ f.fractionBits +
      fraction % 2 ^ f.fractionBits < 2 ^ (f.width - 1) := by
    rw [hindex, Nat.pow_add]
    exact Nat.lt_of_lt_of_le hlo hm
  have hp : 2 ^ f.width = 2 ^ (f.width - 1) * 2 := by
    calc
      2 ^ f.width = 2 ^ ((f.width - 1) + 1) := congrArg (fun n => 2 ^ n) hwidth
      _ = 2 ^ (f.width - 1) * 2 := Nat.pow_succ _ _
  cases negative <;> simp only [floatFields, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add] <;> omega

theorem encodeFloat_bounded (f : FloatFormat) (hs : 0 < f.significandWidth)
    (value : FPValue) : encodeFloat f value < 2 ^ f.width := by
  cases value with
  | nan => exact floatFields_bounded f hs _ _ _
  | infinity negative => exact floatFields_bounded f hs _ _ _
  | finite negative magnitude exponent =>
      simp only [encodeFloat]
      split
      · exact floatFields_bounded f hs _ _ _
      · split <;>
          (split
           · exact floatFields_bounded f hs _ _ _
           · split <;> exact floatFields_bounded f hs _ _ _)

theorem flushSubnormal_bounded (f : FloatFormat) (hs : 0 < f.significandWidth)
    (raw : Nat) (hr : raw < 2 ^ f.width) :
    flushSubnormal f raw < 2 ^ f.width := by
  unfold flushSubnormal
  split
  · exact floatFields_bounded f hs _ _ _
  · exact hr

theorem encodePrimitiveFloat_bounded (f : FloatFormat)
    (hs : 0 < f.significandWidth) (value : FPValue) :
    encodePrimitiveFloat f value < 2 ^ f.width := by
  cases value with
  | nan => exact encodeFloat_bounded f hs .nan
  | infinity negative => exact encodeFloat_bounded f hs (.infinity negative)
  | finite negative magnitude exponent =>
      simp only [encodePrimitiveFloat]
      split
      · exact floatFields_bounded f hs _ _ _
      · split
        · exact floatFields_bounded f hs _ _ _
        · exact flushSubnormal_bounded f hs _
            (encodeFloat_bounded f hs (.finite negative magnitude exponent))

theorem mulFloat_bounded (f : FloatFormat) (hs : 0 < f.significandWidth)
    (a b : Nat) : mulFloat f a b < 2 ^ f.width :=
  encodePrimitiveFloat_bounded f hs _

theorem floating_scalar_output_bounded (f : LaneFormat) (a b bits : Nat)
    (mode : f.mode = .floatingScalar) (hs : 0 < f.floatFormat.significandWidth)
    (result : arithmeticImpl f a b = .ok bits) : bits < 2 ^ f.floatFormat.width := by
  simp [arithmeticImpl, productStage, sumStage, convertStage, mode] at result
  rw [← result]
  exact mulFloat_bounded f.floatFormat hs a b

theorem floating_complex_output_bounded (f : LaneFormat) (a b bits : Nat)
    (mode : f.mode = .floatingComplex)
    (result : arithmeticImpl f a b = .ok bits) :
    bits < 2 ^ (f.floatFormat.width + f.floatFormat.width) := by
  simp [arithmeticImpl, productStage, sumStage, convertStage, mode] at result
  rw [← result]
  exact packComplex_bounded _ _ _

theorem arithmetic_output_bounded (f : LaneFormat) (a b bits : Nat)
    (hformat : f.mode = .floatingScalar → 0 < f.floatFormat.significandWidth)
    (result : arithmeticImpl f a b = .ok bits) : bits < 2 ^ f.outputWidth := by
  cases mode : f.mode with
  | fixedScalar =>
      simpa [LaneFormat.outputWidth, mode] using
        fixed_scalar_output_bounded f a b bits mode result
  | fixedComplex =>
      simpa [LaneFormat.outputWidth, mode] using
        fixed_complex_output_bounded f a b bits mode result
  | floatingScalar =>
      simpa [LaneFormat.outputWidth, mode] using
        floating_scalar_output_bounded f a b bits mode (hformat mode) result
  | floatingComplex =>
      simpa [LaneFormat.outputWidth, mode] using
        floating_complex_output_bounded f a b bits mode result

/-- Repacking the two output components preserves both low words and their
real-high, imaginary-low order independently of payload equality. -/
theorem output_components (width re im : Nat) :
    unpackComplex width (packComplex width re im) =
      (re % 2 ^ width, im % 2 ^ width) :=
  unpack_pack_roundtrip width re im

/-- The full-precision complex products fit the sum of input widths, and
their add/sub results fit one further signed bit. -/
theorem complex_headroom (wa wb a b : Nat) (ha : 0 < wa) (hb : 0 < wb) :
    let ar := signedDecode wa (unpackComplex wa a).1
    let ai := signedDecode wa (unpackComplex wa a).2
    let br := signedDecode wb (unpackComplex wb b).1
    let bi := signedDecode wb (unpackComplex wb b).2
    (signedLower (wa + wb + 1) ≤ ar * br - ai * bi ∧
      ar * br - ai * bi ≤ signedUpper (wa + wb + 1)) ∧
    (signedLower (wa + wb + 1) ≤ ai * br + ar * bi ∧
      ai * br + ar * bi ≤ signedUpper (wa + wb + 1)) := by
  dsimp
  constructor
  · exact signed_addsub_headroom (wa + wb) (by omega) _ _
      (signed_mul_headroom wa wb ha hb _ _
        (signedDecode_range _ _ ha) (signedDecode_range _ _ hb))
      (signed_mul_headroom wa wb ha hb _ _
        (signedDecode_range _ _ ha) (signedDecode_range _ _ hb)) true
  · exact signed_addsub_headroom (wa + wb) (by omega) _ _
      (signed_mul_headroom wa wb ha hb _ _
        (signedDecode_range _ _ ha) (signedDecode_range _ _ hb))
      (signed_mul_headroom wa wb ha hb _ _
        (signedDecode_range _ _ ha) (signedDecode_range _ _ hb)) false

/-! Distinguishing arithmetic witnesses, all reduced by the Lean kernel. -/

def arithmeticWitness : LaneFormat :=
  { widthA := 8, widthB := 8, widthOut := 16,
    pointA := 0, pointB := 0, pointOut := 0,
    signedA := true, signedB := true, signedOut := true,
    quantization := .truncate, overflow := .wrap,
    floatFormat := singleFormat, mode := .fixedScalar }

theorem scalar_sign_witness :
    arithmeticImpl arithmeticWitness 255 2 = .ok 65534 ∧
    arithmeticImpl { arithmeticWitness with signedA := false } 255 2 = .ok 510 := by decide

theorem unsigned_saturation_witness :
    convertScalar false .truncate .saturate 4 0 0 10 = .ok 10 ∧
    convertScalar true .truncate .saturate 4 0 0 10 = .ok 7 ∧
    convertScalar false .truncate .saturate 4 0 0 (-1) = .ok 0 ∧
    convertScalar false .truncate .saturate 4 0 0 16 = .ok 15 := by decide

theorem unsigned_flag_and_wrap_witness :
    convertScalar false .truncate .flagError 4 0 0 (-1) = .error (.overflow (-1) 4) ∧
    convertScalar false .truncate .flagError 4 0 0 16 = .error (.overflow 16 4) ∧
    convertScalar false .truncate .wrap 4 0 0 (-1) = .ok 15 ∧
    convertScalar false .truncate .wrap 4 0 0 16 = .ok 0 := by decide

theorem all_quantizers_witness :
    convertScalar true .truncate .wrap 8 1 0 (-3) = .ok 254 ∧
    convertScalar true .roundAway .wrap 8 1 0 (-5) = .ok 253 ∧
    convertScalar true .roundEven .wrap 8 1 0 (-5) = .ok 254 ∧
    convertScalar false .roundAway .wrap 8 1 0 5 = .ok 3 ∧
    convertScalar false .roundEven .wrap 8 1 0 5 = .ok 2 := by decide

theorem negative_point_witness :
    convertScalar false .truncate .wrap 8 (-2) 1 3 = .ok 24 := by decide

theorem complex_order_and_sign_witness :
    arithmeticImpl { arithmeticWitness with mode := .fixedComplex, widthOut := 8 }
      (packComplex 8 2 3) (packComplex 8 5 7) = .ok (packComplex 8 245 29) ∧
    arithmeticImpl { arithmeticWitness with
      mode := .fixedComplex, widthOut := 16,
      signedA := true, signedB := true, signedOut := true }
      (packComplex 8 255 0) (packComplex 8 2 0) = .ok (packComplex 16 65534 0) ∧
    arithmeticImpl { arithmeticWitness with
      mode := .fixedComplex, widthOut := 16,
      signedA := false, signedB := false, signedOut := false }
      (packComplex 8 255 0) (packComplex 8 2 0) = .ok (packComplex 16 510 0) := by decide

/-- CASPER-087 positive contract: fixed complex multiplication respects all three
type flags (`signedA`, `signedB`, `signedOut`), distinguishing signed vs unsigned
inputs and signed vs unsigned output saturation. -/
theorem fixed_complex_respects_type_flags :
    let base := { arithmeticWitness with mode := .fixedComplex, widthOut := 16 }
    arithmeticSpec base (packComplex 8 255 0) (packComplex 8 2 0) = .ok (packComplex 16 65534 0) ∧
    arithmeticSpec { base with signedA := false }
      (packComplex 8 255 0) (packComplex 8 2 0) = .ok (packComplex 16 510 0) ∧
    arithmeticSpec { base with signedB := false }
      (packComplex 8 2 0) (packComplex 8 255 0) = .ok (packComplex 16 510 0) ∧
    arithmeticSpec { base with widthOut := 8, overflow := .saturate, signedOut := true }
      (packComplex 8 20 0) (packComplex 8 10 0) = .ok (packComplex 8 127 0) ∧
    arithmeticSpec { base with widthOut := 8, overflow := .saturate, signedOut := false }
      (packComplex 8 20 0) (packComplex 8 10 0) = .ok (packComplex 8 200 0) := by decide

theorem floating_scalar_witness :
    arithmeticImpl { arithmeticWitness with mode := .floatingScalar }
      0x3f800000 0x40000000 = .ok 0x40000000 ∧
    arithmeticImpl { arithmeticWitness with mode := .floatingScalar }
      0x80000000 0x3f800000 = .ok 0x80000000 := by decide

theorem floating_custom_witness :
    arithmeticImpl { arithmeticWitness with
      mode := .floatingScalar,
      floatFormat := ⟨3, 4⟩ } 24 32 = .ok 32 ∧
    arithmeticImpl { arithmeticWitness with
      mode := .floatingScalar,
      floatFormat := ⟨3, 4⟩ } 1 32 = .ok 0 := by decide

theorem floating_complex_witness :
    arithmeticImpl { arithmeticWitness with mode := .floatingComplex }
      (packComplex 32 0x3f800000 0x3f800000)
      (packComplex 32 0x3f800000 0xbf800000) =
      .ok (packComplex 32 0x40000000 0) := by decide

end Casper.BusMultFamily
