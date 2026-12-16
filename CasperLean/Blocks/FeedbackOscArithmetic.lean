import Std

/-!
Exact integer arithmetic for the resolved `feedback_osc` datapath.

The public mask offers precisely the three modes below.  The source's four
full-precision products and full-precision add/subtract are followed by two
signed saturating converters.  Input and output binary points are nBits-1;
the rotation binary point is rBits-1, so conversion discards rBits-1 bits.

The reference-ROM helper `doubles2unsigned` rounds magnitudes using the highest discarded bit (ties away),
then saturation, independently of the selected feedback rounding mode.
Trigonometric expression evaluation and vendor Constant conversion are
upstream resolved-coefficient boundaries, not correctness hypotheses.
-/

namespace Casper.FeedbackOsc

inductive Rounding where
  | truncate
  | nearestAway
  | nearestEven
  deriving DecidableEq, Repr, Inhabited

structure ComplexCode where
  re : Int
  im : Int
  deriving DecidableEq, Repr, Inhabited

def zeroCode : ComplexCode := ⟨0, 0⟩

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pow2]; omega

theorem pow2_ne_zero (n : Nat) : pow2 n ≠ 0 := by
  have := pow2_pos n
  omega

theorem pow2_add (n r : Nat) : pow2 (n + r) = pow2 n * pow2 r := by
  induction n with
  | zero => simp only [Nat.zero_add, pow2, Int.one_mul]
  | succ n ih => simp only [Nat.succ_add, pow2, ih, Int.mul_assoc]

def clamp (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- An independent order characterization, including both saturation tails. -/
def ClampSpec (lo hi x y : Int) : Prop :=
  (x < lo → y = lo) ∧ (hi < x → y = hi) ∧
  (lo ≤ x → x ≤ hi → y = x)

theorem clamp_contract (lo hi x : Int) (h : lo ≤ hi) :
    ClampSpec lo hi x (clamp lo hi x) := by
  unfold ClampSpec clamp
  split <;> (try split) <;> simp_all <;> omega

theorem clamp_unique (lo hi x y : Int) (_h : lo ≤ hi)
    (hy : ClampSpec lo hi x y) : y = clamp lo hi x := by
  rcases hy with ⟨hl, hu, hm⟩
  unfold clamp
  split
  · exact hl (by assumption)
  · split
    · exact hu (by assumption)
    · exact hm (by omega) (by omega)

theorem clamp_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi := by
  unfold clamp
  split <;> (try split) <;> omega

def saturate (nBits : Nat) (x : Int) : Int :=
  clamp (-pow2 (nBits - 1)) (pow2 (nBits - 1) - 1) x

def SignedFits (nBits : Nat) (x : Int) : Prop :=
  -pow2 (nBits - 1) ≤ x ∧ x < pow2 (nBits - 1)

def CodeFits (nBits : Nat) (z : ComplexCode) : Prop :=
  SignedFits nBits z.re ∧ SignedFits nBits z.im

/-- Symmetric input magnitudes give a product bound without a nonlinear oracle. -/
theorem symmetric_product_bound (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : -a ≤ x ∧ x ≤ a) (hy : -b ≤ y ∧ y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  have hab := Int.mul_nonneg ha hb
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · have hlo := Int.mul_nonneg hx0 hy0
      have hhi := Int.mul_le_mul hx.2 hy.2 hy0 ha
      omega
    · have hyn : 0 ≤ -y := by omega
      have hlo := Int.mul_nonneg hx0 hyn
      have hhi := Int.mul_le_mul hx.2 (show -y ≤ b by omega) hyn ha
      rw [Int.mul_neg] at hlo hhi
      omega
  · have hxn : 0 ≤ -x := by omega
    by_cases hy0 : 0 ≤ y
    · have hlo := Int.mul_nonneg hxn hy0
      have hhi := Int.mul_le_mul (show -x ≤ a by omega) hy.2 hy0 ha
      rw [Int.neg_mul] at hlo hhi
      omega
    · have hyn : 0 ≤ -y := by omega
      have hlo := Int.mul_nonneg hxn hyn
      have hhi := Int.mul_le_mul (show -x ≤ a by omega)
        (show -y ≤ b by omega) hyn ha
      rw [Int.neg_mul_neg] at hlo hhi
      omega

/-- The full signed product width is sufficient, including both minimum codes. -/
theorem signed_product_headroom (n r : Nat) (hn : 0 < n) (hr : 0 < r)
    (x y : Int) (hx : SignedFits n x) (hy : SignedFits r y) :
    SignedFits (n + r) (x * y) := by
  have ha := pow2_pos (n - 1)
  have hb := pow2_pos (r - 1)
  have hab := Int.mul_pos ha hb
  have hbound := symmetric_product_bound (pow2 (n - 1)) (pow2 (r - 1)) x y
    (by omega) (by omega) ⟨hx.1, by have := hx.2; omega⟩
    ⟨hy.1, by have := hy.2; omega⟩
  have hpower : pow2 (n + r - 1) = 2 * (pow2 (n - 1) * pow2 (r - 1)) := by
    have hexponent : n + r - 1 = (n - 1) + (r - 1) + 1 := by omega
    rw [hexponent, pow2, pow2_add]
  unfold SignedFits
  rw [hpower]
  omega

theorem signed_sum_headroom (width : Nat) (hw : 0 < width)
    (x y : Int) (hx : SignedFits width x) (hy : SignedFits width y) :
    SignedFits (width + 1) (x + y) := by
  have hpower : pow2 width = 2 * pow2 (width - 1) := by
    calc
      pow2 width = pow2 ((width - 1) + 1) := congrArg pow2 (by omega)
      _ = 2 * pow2 (width - 1) := rfl
  change -pow2 width ≤ x + y ∧ x + y < pow2 width
  rw [hpower]
  unfold SignedFits at hx hy
  omega

theorem signed_difference_headroom (width : Nat) (hw : 0 < width)
    (x y : Int) (hx : SignedFits width x) (hy : SignedFits width y) :
    SignedFits (width + 1) (x - y) := by
  have hpower : pow2 width = 2 * pow2 (width - 1) := by
    calc
      pow2 width = pow2 ((width - 1) + 1) := congrArg pow2 (by omega)
      _ = 2 * pow2 (width - 1) := rfl
  change -pow2 width ≤ x - y ∧ x - y < pow2 width
  rw [hpower]
  unfold SignedFits at hx hy
  omega

theorem saturate_fits (nBits : Nat) (x : Int) :
    SignedFits nBits (saturate nBits x) := by
  have hp := pow2_pos (nBits - 1)
  have hb := clamp_bounds (-pow2 (nBits - 1)) (pow2 (nBits - 1) - 1) x (by omega)
  unfold SignedFits saturate
  omega

theorem saturate_of_fits (nBits : Nat) (x : Int) (h : SignedFits nBits x) :
    saturate nBits x = x := by
  unfold SignedFits at h
  unfold saturate clamp
  split <;> (try split) <;> omega

@[simp] theorem saturate_zero (nBits : Nat) : saturate nBits 0 = 0 := by
  apply saturate_of_fits
  unfold SignedFits
  have := pow2_pos (nBits - 1)
  omega

theorem zeroCode_fits (nBits : Nat) : CodeFits nBits zeroCode := by
  have := pow2_pos (nBits - 1)
  simp only [CodeFits, SignedFits, zeroCode]
  omega

/-- Quotient/remainder implementation: nearest rounding with an explicit tie bit. -/
def nearest (tieUp : Bool) (x d : Int) : Int :=
  let q := x / d
  let r := x % d
  if 2 * r < d then q
  else if d < 2 * r then q + 1
  else if tieUp then q + 1 else q

/-- A three-region specification; it does not call the rounding implementation. -/
def NearestSpec (tieUp : Bool) (x d y : Int) : Prop :=
  (2 * (x % d) < d → y = x / d) ∧
  (d < 2 * (x % d) → y = x / d + 1) ∧
  (2 * (x % d) = d → y = if tieUp then x / d + 1 else x / d)

theorem nearest_contract (tieUp : Bool) (x d : Int) :
    NearestSpec tieUp x d (nearest tieUp x d) := by
  unfold nearest NearestSpec
  split <;> (try split) <;> simp_all <;> omega

theorem nearest_unique (tieUp : Bool) (x d y : Int)
    (h : NearestSpec tieUp x d y) : y = nearest tieUp x d := by
  rcases h with ⟨hl, hu, he⟩
  dsimp only [nearest]
  split
  · exact hl (by assumption)
  · split
    · exact hu (by assumption)
    · exact he (by omega)

/-- Twice the rounding error is bounded by one divisor, including ties. -/
theorem nearest_error (tieUp : Bool) (x d : Int) (hd : 0 < d) :
    -d ≤ 2 * (x - d * nearest tieUp x d) ∧
    2 * (x - d * nearest tieUp x d) ≤ d := by
  have hr0 := Int.emod_nonneg x (by omega : d ≠ 0)
  have hrd := Int.emod_lt_of_pos x hd
  have hqr := Int.mul_ediv_add_emod x d
  dsimp only [nearest]
  split <;> (try split) <;> (try split)
  all_goals try simp only [Int.mul_add, Int.mul_one]
  all_goals omega

def roundScale (mode : Rounding) (chop : Nat) (x : Int) : Int :=
  let d := pow2 chop
  match mode with
  | .truncate => x / d
  | .nearestAway => nearest (decide (0 ≤ x)) x d
  | .nearestEven => nearest (decide (x / d % 2 ≠ 0)) x d

def RoundingSpec (mode : Rounding) (chop : Nat) (x y : Int) : Prop :=
  let d := pow2 chop
  match mode with
  | .truncate => y = x / d
  | .nearestAway => NearestSpec (decide (0 ≤ x)) x d y
  | .nearestEven => NearestSpec (decide (x / d % 2 ≠ 0)) x d y

theorem roundScale_contract (mode : Rounding) (chop : Nat) (x : Int) :
    RoundingSpec mode chop x (roundScale mode chop x) := by
  cases mode with
  | truncate => rfl
  | nearestAway => exact nearest_contract _ _ _
  | nearestEven => exact nearest_contract _ _ _

theorem roundScale_unique (mode : Rounding) (chop : Nat) (x y : Int)
    (h : RoundingSpec mode chop x y) : y = roundScale mode chop x := by
  cases mode with
  | truncate => exact h
  | nearestAway => exact nearest_unique _ _ _ _ h
  | nearestEven => exact nearest_unique _ _ _ _ h

@[simp] theorem roundScale_zero (mode : Rounding) (chop : Nat) :
    roundScale mode chop 0 = 0 := by
  have hp := pow2_pos chop
  cases mode <;> simp [roundScale, nearest, hp]

@[simp] theorem roundScale_no_chop (mode : Rounding) (x : Int) :
    roundScale mode 0 x = x := by
  cases mode <;> simp [roundScale, nearest, pow2]

theorem truncate_error (chop : Nat) (x : Int) :
    0 ≤ x - pow2 chop * roundScale .truncate chop x ∧
    x - pow2 chop * roundScale .truncate chop x < pow2 chop := by
  have hr0 := Int.emod_nonneg x (pow2_ne_zero chop)
  have hrd := Int.emod_lt_of_pos x (pow2_pos chop)
  have hqr := Int.mul_ediv_add_emod x (pow2 chop)
  simp only [roundScale]
  omega

theorem roundScale_nearest_error (mode : Rounding) (hm : mode ≠ .truncate)
    (chop : Nat) (x : Int) :
    -pow2 chop ≤ 2 * (x - pow2 chop * roundScale mode chop x) ∧
    2 * (x - pow2 chop * roundScale mode chop x) ≤ pow2 chop := by
  cases mode with
  | truncate => contradiction
  | nearestAway => exact nearest_error _ _ _ (pow2_pos chop)
  | nearestEven => exact nearest_error _ _ _ (pow2_pos chop)

def quantize (nBits chop : Nat) (mode : Rounding) (x : Int) : Int :=
  saturate nBits (roundScale mode chop x)

/-- The public numeric contract relates rounding and clipping separately. -/
def Quantized (nBits chop : Nat) (mode : Rounding) (x y : Int) : Prop :=
  ∃ rounded : Int, RoundingSpec mode chop x rounded ∧
    ClampSpec (-pow2 (nBits - 1)) (pow2 (nBits - 1) - 1) rounded y

theorem quantize_contract (nBits chop : Nat) (mode : Rounding) (x : Int) :
    Quantized nBits chop mode x (quantize nBits chop mode x) := by
  refine ⟨roundScale mode chop x, roundScale_contract mode chop x, ?_⟩
  apply clamp_contract
  have := pow2_pos (nBits - 1)
  omega

theorem quantize_unique (nBits chop : Nat) (mode : Rounding) (x y : Int)
    (h : Quantized nBits chop mode x y) : y = quantize nBits chop mode x := by
  rcases h with ⟨rounded, hr, hs⟩
  have he := roundScale_unique mode chop x rounded hr
  subst rounded
  apply clamp_unique
  · have := pow2_pos (nBits - 1); omega
  · exact hs

theorem quantize_fits (nBits chop : Nat) (mode : Rounding) (x : Int) :
    SignedFits nBits (quantize nBits chop mode x) :=
  saturate_fits _ _

theorem quantize_unclipped (nBits chop : Nat) (mode : Rounding) (x : Int)
    (h : SignedFits nBits (roundScale mode chop x)) :
    quantize nBits chop mode x = roundScale mode chop x :=
  saturate_of_fits _ _ h

theorem quantize_unclipped_nearest_error (nBits chop : Nat) (mode : Rounding)
    (hm : mode ≠ .truncate) (x : Int)
    (h : SignedFits nBits (roundScale mode chop x)) :
    -pow2 chop ≤ 2 * (x - pow2 chop * quantize nBits chop mode x) ∧
    2 * (x - pow2 chop * quantize nBits chop mode x) ≤ pow2 chop := by
  rw [quantize_unclipped nBits chop mode x h]
  exact roundScale_nearest_error mode hm chop x

@[simp] theorem quantize_zero (nBits chop : Nat) (mode : Rounding) :
    quantize nBits chop mode 0 = 0 := by
  simp [quantize]

structure FourProducts where
  rere : Int
  imim : Int
  imre : Int
  reim : Int
  deriving DecidableEq, Repr

/-- Exact four full-precision multipliers, with the source bus-expansion ordering. -/
def products (a b : ComplexCode) : FourProducts :=
  ⟨a.re * b.re, a.im * b.im, a.im * b.re, a.re * b.im⟩

/-- Exact preconversion headroom for the four Full multipliers and two Full
add/subtract children. No intermediate wrap or saturation is needed. -/
theorem full_precision_headroom (n r : Nat) (hn : 0 < n) (hr : 0 < r)
    (a b : ComplexCode) (ha : CodeFits n a) (hb : CodeFits r b) :
    let p := products a b
    SignedFits (n + r) p.rere ∧ SignedFits (n + r) p.imim ∧
    SignedFits (n + r) p.imre ∧ SignedFits (n + r) p.reim ∧
    SignedFits (n + r + 1) (p.rere - p.imim) ∧
    SignedFits (n + r + 1) (p.imre + p.reim) := by
  have hrr := signed_product_headroom n r hn hr a.re b.re ha.1 hb.1
  have hii := signed_product_headroom n r hn hr a.im b.im ha.2 hb.2
  have hir := signed_product_headroom n r hn hr a.im b.re ha.2 hb.1
  have hri := signed_product_headroom n r hn hr a.re b.im ha.1 hb.2
  exact ⟨hrr, hii, hir, hri,
    signed_difference_headroom (n + r) (by omega) _ _ hrr hii,
    signed_sum_headroom (n + r) (by omega) _ _ hir hri⟩

/-- Two valid four-bit minimum components expose the adder's required guard bit.
These are resolved-word arithmetic witnesses, not a raw trigonometric table. -/
theorem full_precision_guard_bit_witness :
    CodeFits 4 ⟨-8, -8⟩ ∧
    (products ⟨-8, -8⟩ ⟨-8, -8⟩).imre +
      (products ⟨-8, -8⟩ ⟨-8, -8⟩).reim = 128 ∧
    SignedFits 9 128 ∧ ¬SignedFits 8 128 := by
  simp [CodeFits, SignedFits, products, pow2]

def complexMultiply (nBits rBits : Nat) (mode : Rounding)
    (a b : ComplexCode) : ComplexCode :=
  let p := products a b
  ⟨quantize nBits (rBits - 1) mode (p.rere - p.imim),
   quantize nBits (rBits - 1) mode (p.imre + p.reim)⟩

def ComplexMultiplySpec (nBits rBits : Nat) (mode : Rounding)
    (a b out : ComplexCode) : Prop :=
  Quantized nBits (rBits - 1) mode (a.re * b.re - a.im * b.im) out.re ∧
  Quantized nBits (rBits - 1) mode (a.im * b.re + a.re * b.im) out.im

theorem complexMultiply_contract (nBits rBits : Nat) (mode : Rounding)
    (a b : ComplexCode) :
    ComplexMultiplySpec nBits rBits mode a b (complexMultiply nBits rBits mode a b) :=
  ⟨quantize_contract _ _ _ _, quantize_contract _ _ _ _⟩

theorem complexMultiply_spec_unique (nBits rBits : Nat) (mode : Rounding)
    (a b out : ComplexCode) (h : ComplexMultiplySpec nBits rBits mode a b out) :
    out = complexMultiply nBits rBits mode a b := by
  have hre := quantize_unique _ _ _ _ _ h.1
  have him := quantize_unique _ _ _ _ _ h.2
  cases out
  simp only [complexMultiply, products] at *
  simp_all

theorem complexMultiply_fits (nBits rBits : Nat) (mode : Rounding)
    (a b : ComplexCode) : CodeFits nBits (complexMultiply nBits rBits mode a b) :=
  ⟨quantize_fits _ _ _ _, quantize_fits _ _ _ _⟩

@[simp] theorem complexMultiply_zero_left (nBits rBits : Nat) (mode : Rounding)
    (b : ComplexCode) : complexMultiply nBits rBits mode zeroCode b = zeroCode := by
  simp [complexMultiply, products, zeroCode]

@[simp] theorem complexMultiply_zero_right (nBits rBits : Nat) (mode : Rounding)
    (a : ComplexCode) : complexMultiply nBits rBits mode a zeroCode = zeroCode := by
  simp [complexMultiply, products, zeroCode]

/-- ROM conversion of resolved dyadic values; each numerator has denominator 2^chop
after scaling to the output binary point.  It does not use the feedback mode. -/
def referenceCode (nBits chop : Nat) (scaledNumerator : ComplexCode) : ComplexCode :=
  ⟨quantize nBits chop .nearestAway scaledNumerator.re,
   quantize nBits chop .nearestAway scaledNumerator.im⟩

def unsigned (nBits : Nat) (x : Int) : Int := x % pow2 nBits

/-- ri_to_c, ROM initialization, and c_to_ri agree on real-high, imaginary-low. -/
def pack (nBits : Nat) (z : ComplexCode) : Int :=
  unsigned nBits z.re * pow2 nBits + unsigned nBits z.im

theorem unsigned_range (nBits : Nat) (x : Int) :
    0 ≤ unsigned nBits x ∧ unsigned nBits x < pow2 nBits :=
  ⟨Int.emod_nonneg x (pow2_ne_zero nBits), Int.emod_lt_of_pos x (pow2_pos nBits)⟩

theorem pack_low (nBits : Nat) (z : ComplexCode) :
    pack nBits z % pow2 nBits = unsigned nBits z.im := by
  simp [pack, unsigned, Int.add_emod]

theorem pack_high (nBits : Nat) (z : ComplexCode) :
    pack nBits z / pow2 nBits = unsigned nBits z.re := by
  rw [pack, Int.mul_add_ediv_right _ _ (pow2_ne_zero nBits)]
  have hb := unsigned_range nBits z.im
  have hz : unsigned nBits z.im / pow2 nBits = 0 := Int.ediv_eq_zero_of_lt hb.1 hb.2
  omega

/-- Signed two's-complement decoding after restricting to the selected field. -/
def signedCode (nBits : Nat) (word : Int) : Int :=
  let u := word % pow2 nBits
  if u < pow2 (nBits - 1) then u else u - pow2 nBits

def unpack (nBits : Nat) (word : Int) : ComplexCode :=
  ⟨signedCode nBits (word / pow2 nBits), signedCode nBits (word % pow2 nBits)⟩

theorem signedCode_unsigned (nBits : Nat) (hn : 0 < nBits) (x : Int)
    (hx : SignedFits nBits x) : signedCode nBits (unsigned nBits x) = x := by
  cases nBits with
  | zero => omega
  | succ k =>
    have hp := pow2_pos k
    have hp2 := pow2_pos (k + 1)
    simp only [SignedFits, Nat.succ_sub_one] at hx
    have hmod : (x % pow2 (k + 1)) % pow2 (k + 1) = x % pow2 (k + 1) := by simp
    simp only [signedCode, unsigned, hmod, Nat.succ_sub_one]
    by_cases hx0 : 0 ≤ x
    · have hm : x % pow2 (k + 1) = x := Int.emod_eq_of_lt hx0 (by simp only [pow2]; omega)
      rw [hm]
      simp [hx.2]
    · have hm : x % pow2 (k + 1) = x + pow2 (k + 1) := by
        exact ((Int.ediv_emod_unique (a := x) (b := pow2 (k + 1))
          (r := x + pow2 (k + 1)) (q := -1) hp2).mpr
          ⟨by omega, by simp only [pow2]; omega, by omega⟩).2
      rw [hm]
      have hb : ¬x + pow2 (k + 1) < pow2 k := by simp only [pow2]; omega
      simp [hb]

theorem unpack_pack (nBits : Nat) (hn : 0 < nBits) (z : ComplexCode)
    (hz : CodeFits nBits z) : unpack nBits (pack nBits z) = z := by
  unfold unpack
  rw [pack_high, pack_low, signedCode_unsigned nBits hn z.re hz.1,
    signedCode_unsigned nBits hn z.im hz.2]

theorem complexMultiply_pack_decode (nBits rBits : Nat) (hn : 0 < nBits)
    (mode : Rounding) (a b : ComplexCode) :
    unpack nBits (pack nBits (complexMultiply nBits rBits mode a b)) =
      complexMultiply nBits rBits mode a b :=
  unpack_pack nBits hn _ (complexMultiply_fits _ _ _ _ _)

theorem negative_sine_rotation_witness :
    complexMultiply 4 4 .nearestEven ⟨4, 0⟩ ⟨0, -4⟩ = ⟨0, -2⟩ := by decide

theorem rounding_modes_distinguished :
    complexMultiply 4 2 .truncate ⟨1, -1⟩ ⟨1, 0⟩ = ⟨0, -1⟩ ∧
    complexMultiply 4 2 .nearestAway ⟨1, -1⟩ ⟨1, 0⟩ = ⟨1, -1⟩ ∧
    complexMultiply 4 2 .nearestEven ⟨1, -1⟩ ⟨1, 0⟩ = ⟨0, 0⟩ := by decide

theorem saturation_witness :
    complexMultiply 4 4 .nearestEven ⟨-8, -8⟩ ⟨-8, -8⟩ = ⟨0, 7⟩ := by decide

theorem reference_rounding_distinguished :
    referenceCode 4 1 ⟨1, -1⟩ = ⟨1, -1⟩ ∧
    quantize 4 1 .nearestEven 1 = 0 := by decide

theorem packing_order_witness : pack 4 ⟨3, -2⟩ = 62 := by decide

end Casper.FeedbackOsc
