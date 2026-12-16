/-
Exact arithmetic for the resolved fir_tap family.  These results connect the
independent coefficient/product equations to explicit integer encoding,
rounding, overflow, and headroom; they make no vendor-template claim.
-/
import CasperLean.Blocks.FirTapModel
import CasperLean.Blocks.BusMultArithmetic
import CasperLean.Core.ArithmeticProofs

namespace Casper.FirTap
open Casper.HW Casper.Fixed

/-- Encoding then decoding an arbitrary integer is exactly declared-width wrap.
The positive-width premise is necessary for the signed decoder convention. -/
theorem decode_encoded_wrap (signed : Bool) (w : ℕ) (z : ℤ) (hw : 0 < w) :
    ofBits signed w (toBits w z) = fit .wrap signed w z := by
  have hn : 0 ≤ z % (2 : ℤ)^w := Int.emod_nonneg _ (by positivity)
  have hc : ((z % (2 : ℤ)^w).toNat : ℤ) = z % (2 : ℤ)^w :=
    Int.toNat_of_nonneg hn
  have hh : (2 : ℕ)^(w-1) ≤ (z % (2 : ℤ)^w).toNat ↔
      (2 : ℤ)^(w-1) ≤ z % (2 : ℤ)^w := by
    rw [← hc]
    norm_cast
  simp [ofBits,toBits,fit,hw,hh,hc]

theorem coefficient_metadata (c : Config) :
    (coefficient c).ty = coefficientType c := rfl

theorem coefficient_bits_bound (c : Config) :
    (coefficient c).bits < 2^c.width := toBits_lt _ _

/-- Includes every inherited signedness/Boolean combination.  The scalar code
has already been resolved at the declared binary point by the frontend. -/
theorem coefficient_decoded (c : Config) (hw : 0 < c.width) :
    (coefficient c).val =
      fit .saturate (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool)
        c.width c.code := by
  change ofBits (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool)
    c.width (toBits c.width (fit .saturate
      (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool) c.width c.code)) = _
  exact ofBits_toBits_fit .saturate _ _ _ hw

/-- The coefficient is the exact clamped resolved code, not an unexplained
ideal real-valued factor. -/
theorem coefficient_saturation (c : Config) (hw : 0 < c.width) :
    (coefficient c).val =
      max (lo (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool) c.width)
        (min (hi (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool) c.width)
          c.code) := by
  rw [coefficient_decoded c hw]
  rfl

theorem coefficient_exact_in_range (c : Config) (hw : 0 < c.width)
    (hlo : lo (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool)
      c.width ≤ c.code)
    (hhi : c.code ≤ hi (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool)
      c.width) :
    (coefficient c).val = c.code := by
  rw [coefficient_saturation c hw, min_eq_right hhi, max_eq_right hlo]

theorem product_full_metadata (k x : TV) :
    (product .full k x).ty.w = k.ty.w+x.ty.w ∧
    (product .full k x).ty.bp = k.ty.bp+x.ty.bp ∧
    (product .full k x).ty.arith =
      (if k.ty.arith = .signed ∨ x.ty.arith = .signed then .signed else .unsigned) ∧
    (product .full k x).ty.bool = false := ⟨rfl,rfl,rfl,rfl⟩

theorem product_full_bits (k x : TV) :
    (product .full k x).bits = toBits (k.ty.w+x.ty.w) (k.val*x.val) := rfl

theorem product_user_metadata (a : Arith) (q : Quant) (o : Ovf) (k x : TV) :
    (product (.user a q o) k x).ty = ⟨18,a,17,false⟩ := rfl

theorem product_bits_bound (mode : Precision) (k x : TV) :
    (product mode k x).bits < 2^(product mode k x).ty.w := by
  cases mode <;> exact toBits_lt _ _

/-- Unconditional exact decoded arithmetic for arbitrary represented raw words.
Overflow is explicit; stronger fitted-input results below discharge it. -/
theorem product_full_decoded (k x : TV) (hw : 0 < k.ty.w+x.ty.w) :
    (product .full k x).val =
      fit .wrap (k.ty.arith = .signed ∨ x.ty.arith = .signed)
        (k.ty.w+x.ty.w) (k.val*x.val) := by
  cases hk : k.ty.arith <;> cases hx : x.ty.arith <;>
    simpa [product,TV.val,hk,hx] using
      decode_encoded_wrap (k.ty.arith = .signed ∨ x.ty.arith = .signed)
        (k.ty.w+x.ty.w) (k.val*x.val) hw

/-- All seven represented quantizers, both overflow modes, and both arithmetic
types.  The source-written output format is 18 bits at binary point 17. -/
theorem product_user_decoded (a : Arith) (q : Quant) (o : Ovf) (k x : TV) :
    (product (.user a q o) k x).val =
      fit o (a = .signed) 18
        (requant q (k.val*x.val) (k.ty.bp+x.ty.bp) 17) := by
  change (multUserValue a 18 17 q o k x).val = _
  exact multUserValue_val a 18 17 q o k x (by omega)

/-- Fully expanded rounding rule: quotient/remainder, nearest comparison,
and the exact tie rule for every represented mode. -/
theorem product_user_rounding (a : Arith) (q : Quant) (o : Ovf) (k x : TV) :
    (product (.user a q o) k x).val = fit o (a = .signed) 18
      (let z := k.val*x.val
       let bp := k.ty.bp+x.ty.bp
       if 17 ≥ bp then z*2^(17-bp).toNat
       else
         let c := (bp-17).toNat
         let d := (2 : ℤ)^c
         let v := z/d
         let r := z%d
         if q = .truncate then v
         else if 2*r < d then v
         else if d < 2*r then v+1
         else match q with
           | .truncate | .roundDown => v
           | .roundUp => v+1
           | .roundEven => v+v%2
           | .roundOdd => v+1-v%2
           | .roundInf => if 0 ≤ z then v+1 else v
           | .roundZero => if z < 0 then v+1 else v) := by
  rw [product_user_decoded]
  rfl

theorem product_full_comm (k x : TV) : product .full k x = product .full x k := by
  simp [product,add_comm,mul_comm,or_comm]

theorem product_full_signed_exact (k x : TV) (hk : SignedFitted k) (hx : SignedFitted x) :
    (product .full k x).val = k.val*x.val := by
  obtain ⟨z,hz,_,_,_,hv⟩ := evalComb_mult_signed k x hk hx 0 true false
  change some (product .full k x) = some z at hz
  rw [Option.some.inj hz]
  exact hv

/-- Unsigned fitted words need no additional product/headroom hypothesis. -/
theorem product_full_unsigned_exact (k x : TV)
    (hk : k.ty.arith = .unsigned) (hx : x.ty.arith = .unsigned)
    (hkb : k.bits < 2^k.ty.w) (hxb : x.bits < 2^x.ty.w) :
    (product .full k x).val = k.val*x.val := by
  have kv : k.val = (k.bits : ℤ) := by simp [TV.val,ofBits,hk]
  have xv : x.val = (x.bits : ℤ) := by simp [TV.val,ofBits,hx]
  have kl : (k.bits : ℤ) < (2 : ℤ)^k.ty.w := by exact_mod_cast hkb
  have xl : (x.bits : ℤ) < (2 : ℤ)^x.ty.w := by exact_mod_cast hxb
  have hn : 0 ≤ k.val*x.val := by rw [kv,xv]; positivity
  have hl : k.val*x.val < (2 : ℤ)^(k.ty.w+x.ty.w) := by
    rw [kv,xv]
    calc
      (k.bits : ℤ)*(x.bits : ℤ) ≤ (2 : ℤ)^k.ty.w*(x.bits : ℤ) :=
        mul_le_mul_of_nonneg_right (le_of_lt kl) (by positivity)
      _ < (2 : ℤ)^k.ty.w*(2 : ℤ)^x.ty.w :=
        mul_lt_mul_of_pos_left xl (by positivity)
      _ = (2 : ℤ)^(k.ty.w+x.ty.w) := (pow_add _ _ _).symm
  simpa [product,TV.val,hk,hx] using
    ofBits_toBits_unsigned (k.ty.w+x.ty.w) (k.val*x.val) hn hl

/-- Mixed signed/unsigned multiplication also fits the summed-width signed
result.  Its headroom is proved from each operand's representation. -/
theorem product_full_signed_unsigned_exact (k x : TV) (hk : SignedFitted k)
    (hx : x.ty.arith = .unsigned) (hxb : x.bits < 2^x.ty.w) :
    (product .full k x).val = k.val*x.val := by
  have xv : x.val = (x.bits : ℤ) := by simp [TV.val,ofBits,hx]
  have xn : 0 ≤ x.val := by rw [xv]; positivity
  have xl : x.val < (2 : ℤ)^x.ty.w := by rw [xv]; exact_mod_cast hxb
  have ka : |k.val| ≤ (2 : ℤ)^(k.ty.w-1) :=
    abs_le.mpr ⟨hk.val_bounds.1,le_of_lt hk.val_bounds.2⟩
  have hp : (2 : ℤ)^(k.ty.w+x.ty.w-1) =
      (2 : ℤ)^(k.ty.w-1)*(2 : ℤ)^x.ty.w := by
    rw [show k.ty.w+x.ty.w-1 = (k.ty.w-1)+x.ty.w by have := hk.width_pos; omega,
      pow_add]
  have ha : |k.val*x.val| < (2 : ℤ)^(k.ty.w+x.ty.w-1) := by
    rw [hp,abs_mul,abs_of_nonneg xn]
    calc
      |k.val| * x.val ≤ (2 : ℤ)^(k.ty.w-1)*x.val := mul_le_mul_of_nonneg_right ka xn
      _ < (2 : ℤ)^(k.ty.w-1)*(2 : ℤ)^x.ty.w :=
        mul_lt_mul_of_pos_left xl (by positivity)
  have hr := abs_lt.mp ha
  have hw : 0 < k.ty.w+x.ty.w := by have := hk.width_pos; omega
  simpa [product,TV.val,hk.signed,hx] using
    ofBits_toBits_signed (k.ty.w+x.ty.w) (k.val*x.val) hw (le_of_lt hr.1) hr.2

theorem product_full_unsigned_signed_exact (k x : TV)
    (hk : k.ty.arith = .unsigned) (hkb : k.bits < 2^k.ty.w) (hx : SignedFitted x) :
    (product .full k x).val = k.val*x.val := by
  rw [product_full_comm]
  simpa [mul_comm] using product_full_signed_unsigned_exact x k hx hk hkb

/-- Positive-width ordinary numeric words.  This is an input encoding condition,
not a semantic hypothesis about a child or about the desired output. -/
structure Fitted (v : TV) : Prop where
  width_pos : 0 < v.ty.w
  notBool : v.ty.bool = false
  bits_lt : v.bits < 2^v.ty.w

theorem product_full_exact (k x : TV) (hk : Fitted k) (hx : Fitted x) :
    (product .full k x).val = k.val*x.val := by
  cases hka : k.ty.arith with
  | unsigned =>
    cases hxa : x.ty.arith with
    | unsigned => exact product_full_unsigned_exact k x hka hxa hk.bits_lt hx.bits_lt
    | signed =>
      exact product_full_unsigned_signed_exact k x hka hk.bits_lt
        ⟨hx.width_pos,hxa,hx.notBool,hx.bits_lt⟩
  | signed =>
    cases hxa : x.ty.arith with
    | unsigned =>
      exact product_full_signed_unsigned_exact k x
        ⟨hk.width_pos,hka,hk.notBool,hk.bits_lt⟩ hxa hx.bits_lt
    | signed =>
      exact product_full_signed_exact k x
        ⟨hk.width_pos,hka,hk.notBool,hk.bits_lt⟩
        ⟨hx.width_pos,hxa,hx.notBool,hx.bits_lt⟩

theorem coefficient_fitted (c : Config) (hw : 0 < c.width)
    (hb : c.inherited.coeffBool = false) : Fitted (coefficient c) :=
  ⟨hw,hb,coefficient_bits_bound c⟩

theorem coefficient_product_exact (c : Config) (x : TV)
    (hw : 0 < c.width) (hb : c.inherited.coeffBool = false) (hx : Fitted x) :
    (product .full (coefficient c) x).val =
      fit .saturate (c.inherited.coeffArith = .signed) c.width c.code*x.val := by
  rw [product_full_exact _ x (coefficient_fitted c hw hb) hx,coefficient_decoded c hw]
  simp [hb]

def arithmeticWitnessConfig (code : ℤ) : Config :=
  ⟨4,0,code,0,{}⟩

theorem coefficient_positive_saturates :
    (coefficient (arithmeticWitnessConfig 100)).val = 7 := by decide

theorem coefficient_negative_saturates :
    (coefficient (arithmeticWitnessConfig (-100))).val = -8 := by decide

theorem signed_coefficient_witness :
    (product .full (coefficient (arithmeticWitnessConfig (-3)))
      ⟨⟨4,.unsigned,0,false⟩,2⟩).val = -6 := by decide

def roundingModes : List Quant :=
  [.truncate,.roundInf,.roundEven,.roundZero,.roundOdd,.roundUp,.roundDown]

def halfWitness (negative : Bool) : TV :=
  ⟨⟨4,.signed,18,false⟩,if negative then 15 else 1⟩

def oneWitness : TV := ⟨⟨4,.signed,0,false⟩,1⟩

/-- Positive half-way case distinguishes every represented tie policy. -/
theorem positive_rounding_witness :
    roundingModes.map (fun q =>
      (product (.user .signed q .wrap) (halfWitness false) oneWitness).val) =
      [0,1,0,0,1,1,0] := by decide

/-- Negative half-way case distinguishes truncation, sign-away, and toward-zero. -/
theorem negative_rounding_witness :
    roundingModes.map (fun q =>
      (product (.user .signed q .wrap) (halfWitness true) oneWitness).val) =
      [-1,-1,0,0,-1,0,-1] := by decide

theorem signed_overflow_witness :
    (product (.user .signed .truncate .wrap)
      ⟨⟨18,.unsigned,17,false⟩,262143⟩ ⟨⟨2,.unsigned,0,false⟩,2⟩).val = -2 ∧
    (product (.user .signed .truncate .saturate)
      ⟨⟨18,.unsigned,17,false⟩,262143⟩ ⟨⟨2,.unsigned,0,false⟩,2⟩).val = 131071 := by decide

theorem unsigned_overflow_witness :
    (product (.user .unsigned .truncate .wrap)
      ⟨⟨18,.unsigned,17,false⟩,262143⟩ ⟨⟨2,.unsigned,0,false⟩,2⟩).val = 262142 ∧
    (product (.user .unsigned .truncate .saturate)
      ⟨⟨18,.unsigned,17,false⟩,262143⟩ ⟨⟨2,.unsigned,0,false⟩,2⟩).val = 262143 := by decide

/-- Preserved raw-model counterexample: Boolean decoding ignores signedness,
but full Mult output signedness does not.  Such an unconstrained TV is covered
by the wrap theorem, and is excluded from the ordinary numeric exactness lemma. -/
theorem boolean_signed_counterexample :
    let k : TV := ⟨⟨2,.signed,0,true⟩,3⟩
    let x : TV := ⟨⟨2,.unsigned,0,false⟩,3⟩
    (product .full k x).val = -7 ∧ k.val*x.val = 9 := by decide

end Casper.FirTap
