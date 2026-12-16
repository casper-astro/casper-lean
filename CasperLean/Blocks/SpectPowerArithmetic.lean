import Std

/-!
# Arithmetic of `casper_library_misc/spect_power`

The represented profile uses full-precision signed multipliers, wrapping
conversions, and the fixed DSP48E opcodes in `power_dsp48e.m`.  DSP output arithmetic
interpretation is explicit because the generator omits that vendor default.
These executable primitives are a Lean model; identifying installed Xilinx
defaults with this profile is an external correspondence obligation.

All words are integer bit patterns modulo a power of two.  A word's decoded
fixed-point number is `decodedInteger * 2 ^ (-binPt)`.  Thus no real-number or
floating-point approximation enters the contract.
-/

namespace Casper.SpectPower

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

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => simp [pow2]
  | succ a ih =>
    rw [Nat.succ_add, pow2, ih, pow2, Int.mul_assoc]

theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a; omega
    · have hl : a ≤ b := by omega
      have hm := ih hl
      have hp := pow2_pos b
      simp only [pow2]
      omega

theorem pow2_twice (w : Nat) : pow2 (2 * w) = pow2 w * pow2 w := by
  rw [show 2 * w = w + w by omega, pow2_add]

theorem pow2_double_succ (k : Nat) :
    pow2 (2 * (k + 1)) = 4 * (pow2 k * pow2 k) := by
  rw [pow2_twice, pow2]
  calc
    (2 * pow2 k) * (2 * pow2 k) = 2 * (pow2 k * (2 * pow2 k)) := Int.mul_assoc ..
    _ = 2 * (2 * (pow2 k * pow2 k)) := by rw [Int.mul_left_comm (pow2 k) 2 (pow2 k)]
    _ = 4 * (pow2 k * pow2 k) := by rw [← Int.mul_assoc]; rfl

theorem pow2_dvd {a b : Nat} (h : a ≤ b) : pow2 a ∣ pow2 b := by
  refine ⟨pow2 (b - a), ?_⟩
  rw [← pow2_add, show a + (b - a) = b by omega]

def wrap (w : Nat) (x : Int) : Int := x % pow2 w

theorem wrap_nonneg (w : Nat) (x : Int) : 0 ≤ wrap w x :=
  Int.emod_nonneg x (pow2_ne_zero w)

theorem wrap_lt (w : Nat) (x : Int) : wrap w x < pow2 w :=
  Int.emod_lt_of_pos x (pow2_pos w)

theorem wrap_eq (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < pow2 w) :
    wrap w x = x := Int.emod_eq_of_lt h0 h1

@[simp] theorem wrap_zero (w : Nat) : wrap w 0 = 0 := by simp [wrap]

@[simp] theorem wrap_idem (w : Nat) (x : Int) : wrap w (wrap w x) = wrap w x :=
  Int.emod_emod x (pow2 w)

theorem wrap_nested {a b : Nat} (h : a ≤ b) (x : Int) :
    wrap a (wrap b x) = wrap a x :=
  Int.emod_emod_of_dvd x (pow2_dvd h)

theorem wrap_add_right (w : Nat) (x y : Int) :
    wrap w (x + wrap w y) = wrap w (x + y) :=
  Int.add_emod_emod x y (pow2 w)

def signed (w : Nat) (x : Int) : Int :=
  if 2 * wrap w x < pow2 w then wrap w x else wrap w x - pow2 w

@[simp] theorem signed_zero (w : Nat) : signed w 0 = 0 := by
  simp [signed, pow2_pos]

@[simp] theorem signed_width_zero (x : Int) : signed 0 x = 0 := by
  simp [signed, wrap, pow2]

@[simp] theorem signed_wrap (w : Nat) (x : Int) : signed w (wrap w x) = signed w x := by
  simp only [signed, wrap_idem]

theorem signed_bounds (w : Nat) (x : Int) :
    -pow2 w ≤ 2 * signed w x ∧ 2 * signed w x < pow2 w := by
  have h0 := wrap_nonneg w x
  have h1 := wrap_lt w x
  have hp := pow2_pos w
  unfold signed
  split <;> omega

theorem signed_succ_bounds (w : Nat) (x : Int) :
    -pow2 w ≤ signed (w + 1) x ∧ signed (w + 1) x < pow2 w := by
  have h := signed_bounds (w + 1) x
  simp only [pow2] at h
  omega

theorem signed_succ_eq (w : Nat) (x : Int)
    (hlo : -pow2 w ≤ x) (hhi : x < pow2 w) : signed (w + 1) x = x := by
  have hp := pow2_pos w
  by_cases hn : 0 ≤ x
  · have hx : wrap (w + 1) x = x := by
      apply wrap_eq _ _ hn
      simp only [pow2]
      omega
    simp only [signed, hx, pow2]
    split <;> omega
  · have hx : wrap (w + 1) x = x + pow2 (w + 1) := by
      unfold wrap
      rw [Int.emod_eq_add_self_emod]
      apply Int.emod_eq_of_lt <;> simp only [pow2] <;> omega
    simp only [signed, hx, pow2]
    split <;> omega

theorem signed_widen {w n : Nat} (h : w ≤ n) (x : Int) :
    signed n (signed w x) = signed w x := by
  cases n with
  | zero =>
    have hw : w = 0 := by omega
    subst w
    simp
  | succ n =>
    cases w with
    | zero => simp
    | succ w =>
      have hb := signed_succ_bounds w x
      have hm := pow2_mono (show w ≤ n by omega)
      exact signed_succ_eq n _ (by omega) (by omega)

theorem signed_minus_one {w : Nat} (hw : 0 < w) : signed w (-1) = -1 := by
  cases w with
  | zero => omega
  | succ k =>
    have hp := pow2_pos k
    exact signed_succ_eq k (-1) (by omega) (by omega)

theorem wrap_signed {a b : Nat} (h : a ≤ b) (x : Int) :
    wrap a (signed b x) = wrap a x := by
  unfold signed
  split
  · exact wrap_nested h x
  · unfold wrap
    rw [Int.sub_emod, Int.emod_emod_of_dvd x (pow2_dvd h),
      Int.emod_eq_zero_of_dvd (pow2_dvd h)]
    simp

theorem signed_nested {a b : Nat} (h : a ≤ b) (x : Int) :
    signed a (signed b x) = signed a x := by
  change (if 2 * wrap a (signed b x) < pow2 a then wrap a (signed b x)
    else wrap a (signed b x) - pow2 a) = _
  rw [wrap_signed h x]
  rfl

structure ComponentPair where
  real : Int
  imag : Int
  deriving DecidableEq, Repr

def sliceLower (w : Nat) (packed : Int) : Int := wrap w packed
def sliceUpper (w : Nat) (packed : Int) : Int := wrap w (packed / pow2 w)

def unpack (w : Nat) (packed : Int) : ComponentPair :=
  ⟨signed w (sliceUpper w packed), signed w (sliceLower w packed)⟩

def pack (w : Nat) (real imag : Int) : Int :=
  wrap w real * pow2 w + wrap w imag

theorem pack_lower (w : Nat) (real imag : Int) :
    sliceLower w (pack w real imag) = wrap w imag := by
  simp [sliceLower, pack, wrap]

theorem pack_upper (w : Nat) (real imag : Int) :
    sliceUpper w (pack w real imag) = wrap w real := by
  unfold sliceUpper pack
  rw [Int.mul_add_ediv_right _ _ (pow2_ne_zero w),
    Int.ediv_eq_zero_of_lt (wrap_nonneg w imag) (wrap_lt w imag)]
  simp

theorem unpack_pack (w : Nat) (real imag : Int) :
    unpack w (pack w real imag) = ⟨signed w real, signed w imag⟩ := by
  simp [unpack, pack_lower, pack_upper]

theorem pack_range (w : Nat) (real imag : Int) :
    0 ≤ pack w real imag ∧ pack w real imag < pow2 (2 * w) := by
  have hr0 := wrap_nonneg w real
  have hi0 := wrap_nonneg w imag
  have hr1 := wrap_lt w real
  have hi1 := wrap_lt w imag
  have hp := pow2_pos w
  have hm0 := Int.mul_nonneg hr0 (Int.le_of_lt hp)
  have hm1 := Int.mul_le_mul_of_nonneg_right
    (show wrap w real ≤ pow2 w - 1 by omega) (Int.le_of_lt hp)
  rw [Int.sub_mul, Int.one_mul] at hm1
  simp only [pack, pow2_twice]
  omega

theorem pack_unpack_canonical (w : Nat) (packed : Int)
    (h0 : 0 ≤ packed) (h1 : packed < pow2 (2 * w)) :
    pack w (unpack w packed).real (unpack w packed).imag = packed := by
  have hq0 := Int.ediv_nonneg h0 (Int.le_of_lt (pow2_pos w))
  have hq1 : packed / pow2 w < pow2 w := by
    apply Int.ediv_lt_of_lt_mul (pow2_pos w)
    rwa [← pow2_twice]
  have hq := wrap_eq w (packed / pow2 w) hq0 hq1
  simp only [pack, unpack, sliceUpper, sliceLower,
    wrap_signed (Nat.le_refl w), wrap_idem, hq]
  exact Int.ediv_mul_add_emod packed (pow2 w)

structure OutputWord where
  width : Nat
  binPt : Int
  isSigned : Bool
  bits : Int
  deriving DecidableEq, Repr

def OutputWord.decodedInteger (word : OutputWord) : Int :=
  if word.isSigned then signed word.width word.bits else wrap word.width word.bits

def makeWord (width : Nat) (binPt : Int) (isSigned : Bool) (integer : Int) : OutputWord :=
  ⟨width, binPt, isSigned, wrap width integer⟩

def zeroWord (width : Nat) (binPt : Int) (isSigned : Bool) : OutputWord :=
  ⟨width, binPt, isSigned, 0⟩

theorem makeWord_range (w : Nat) (bp : Int) (s : Bool) (x : Int) :
    0 ≤ (makeWord w bp s x).bits ∧ (makeWord w bp s x).bits < pow2 w :=
  ⟨wrap_nonneg w x, wrap_lt w x⟩

theorem makeWord_unsigned (w : Nat) (bp x : Int) :
    (makeWord w bp false x).decodedInteger = wrap w x := by
  simp [OutputWord.decodedInteger, makeWord]

theorem makeWord_signed (w : Nat) (bp x : Int) :
    (makeWord w bp true x).decodedInteger = signed w x := by
  simp [OutputWord.decodedInteger, makeWord]

theorem makeWord_unsigned_exact (w : Nat) (bp x : Int)
    (h0 : 0 ≤ x) (h1 : x < pow2 w) :
    (makeWord w bp false x).decodedInteger = x := by
  rw [makeWord_unsigned, wrap_eq w x h0 h1]

theorem makeWord_signed_exact (w : Nat) (bp x : Int)
    (h0 : -pow2 w ≤ x) (h1 : x < pow2 w) :
    (makeWord (w + 1) bp true x).decodedInteger = x := by
  rw [makeWord_signed, signed_succ_eq w x h0 h1]

def behavioralProducts (w : Nat) (packed : Int) : Int × Int :=
  let v := unpack w packed
  (v.real * v.real, v.imag * v.imag)

def behavioralAdder (w : Nat) (realSquare imagSquare : Int) : OutputWord :=
  makeWord (2 * w) (2 * ((w : Int) - 1)) false
    (realSquare + imagSquare)

def behavioralPrimitive (w : Nat) (packed : Int) : OutputWord :=
  let products := behavioralProducts w packed
  behavioralAdder w products.1 products.2

def dspProducts (w : Nat) (packed : Int) : Int × Int :=
  let v := unpack w packed
  let realA := signed 30 v.real
  let imagA := signed 30 v.imag
  (signed 25 realA * signed 18 v.real, signed 25 imagA * signed 18 v.imag)

def dspAdder (w : Nat) (outSigned : Bool) (realProduct imagProduct : Int) : OutputWord :=
  -- DSP0 PCOUT is 48 bits; opcode 21 adds it to DSP1's product in its 48-bit P register.
  makeWord (2 * w) (2 * ((w : Int) - 1)) outSigned
    (wrap 48 (realProduct + wrap 48 imagProduct))

def dspPrimitive (w : Nat) (outSigned : Bool) (packed : Int) : OutputWord :=
  let products := dspProducts w packed
  dspAdder w outSigned products.1 products.2

/- The independent arithmetic specifications do not call the graph's unpacker,
   multiplier pair, adder, or combinational entry points.  Low-level integer
   two's-complement decoding and wrapping have their usual mathematical meanings. -/
def behavioralSpec (w : Nat) (packed : Int) : OutputWord :=
  let real := signed w (packed / pow2 w)
  let imag := signed w packed
  ⟨2 * w, 2 * ((w : Int) - 1), false,
    wrap (2 * w) (real * real + imag * imag)⟩

def dspSpec (w : Nat) (outSigned : Bool) (packed : Int) : OutputWord :=
  let real := signed w (packed / pow2 w)
  let imag := signed w packed
  ⟨2 * w, 2 * ((w : Int) - 1), outSigned,
    wrap (2 * w) (wrap 48
      (signed 25 real * signed 18 real + signed 25 imag * signed 18 imag))⟩

inductive ArithmeticMode where
  | behavioral
  | dsp48e
  deriving DecidableEq, Repr

def arithmeticSpec (mode : ArithmeticMode) (w : Nat) (isSigned : Bool)
    (packed : Int) : OutputWord :=
  match mode with
  | .behavioral => behavioralSpec w packed
  | .dsp48e => dspSpec w isSigned packed


theorem behavioralPrimitive_contract (w : Nat) (packed : Int) :
    behavioralPrimitive w packed = behavioralSpec w packed := by
  simp [behavioralPrimitive, behavioralProducts, behavioralAdder, behavioralSpec,
    makeWord, unpack, sliceUpper, sliceLower]

theorem dspPrimitive_contract (w : Nat) (outSigned : Bool) (packed : Int) :
    dspPrimitive w outSigned packed = dspSpec w outSigned packed := by
  simp [dspPrimitive, dspProducts, dspAdder, dspSpec, makeWord, unpack,
    sliceUpper, sliceLower, signed_nested (show 25 ≤ 30 by decide), wrap_add_right]

theorem behavioralPrimitive_metadata (w : Nat) (packed : Int) :
    (behavioralPrimitive w packed).width = 2 * w ∧
    (behavioralPrimitive w packed).binPt = 2 * ((w : Int) - 1) ∧
    (behavioralPrimitive w packed).isSigned = false ∧
    0 ≤ (behavioralPrimitive w packed).bits ∧
    (behavioralPrimitive w packed).bits < pow2 (2 * w) := by
  unfold behavioralPrimitive behavioralAdder
  exact ⟨rfl, rfl, rfl, makeWord_range ..⟩

theorem dspPrimitive_metadata (w : Nat) (s : Bool) (packed : Int) :
    (dspPrimitive w s packed).width = 2 * w ∧
    (dspPrimitive w s packed).binPt = 2 * ((w : Int) - 1) ∧
    (dspPrimitive w s packed).isSigned = s ∧
    0 ≤ (dspPrimitive w s packed).bits ∧
    (dspPrimitive w s packed).bits < pow2 (2 * w) := by
  unfold dspPrimitive dspAdder
  exact ⟨rfl, rfl, rfl, makeWord_range ..⟩

@[simp] theorem behavioralAdder_zero (w : Nat) :
    behavioralAdder w 0 0 = zeroWord (2 * w) (2 * ((w : Int) - 1)) false := by
  simp [behavioralAdder, makeWord, zeroWord]

@[simp] theorem dspAdder_zero (w : Nat) (s : Bool) :
    dspAdder w s 0 0 = zeroWord (2 * w) (2 * ((w : Int) - 1)) s := by
  simp [dspAdder, makeWord, zeroWord]

@[simp] theorem unpack_zero (w : Nat) : unpack w 0 = ⟨0, 0⟩ := by
  simp [unpack, sliceUpper, sliceLower]

@[simp] theorem behavioralProducts_zero (w : Nat) : behavioralProducts w 0 = (0, 0) := by
  simp [behavioralProducts]

@[simp] theorem dspProducts_zero (w : Nat) : dspProducts w 0 = (0, 0) := by
  simp [dspProducts]

theorem dspProducts_exact {w : Nat} (hw : w ≤ 18) (packed : Int) :
    dspProducts w packed = behavioralProducts w packed := by
  have h30 : w ≤ 30 := by omega
  have h25 : w ≤ 25 := by omega
  simp [dspProducts, behavioralProducts, unpack, sliceUpper, sliceLower,
    signed_widen h30, signed_widen h25, signed_widen hw]

theorem dspAdder_valid_bits {w : Nat} (hw : w ≤ 24) (s : Bool) (r i : Int) :
    (dspAdder w s r i).bits = wrap (2 * w) (r + i) := by
  simp only [dspAdder, makeWord, wrap_add_right]
  exact wrap_nested (by omega) _

theorem dsp_valid_formula {w : Nat} (hw : w ≤ 24) (s : Bool) (packed : Int) :
    (dspPrimitive w s packed).bits = wrap (2 * w)
      (signed w (packed / pow2 w) * signed 18 (signed w (packed / pow2 w)) +
       signed w packed * signed 18 (signed w packed)) := by
  have h30 : w ≤ 30 := by omega
  have h25 : w ≤ 25 := by omega
  unfold dspPrimitive
  rw [dspAdder_valid_bits hw]
  simp [dspProducts, unpack, sliceUpper, sliceLower, signed_widen h30, signed_widen h25]

def magnitudeNumerator (w : Nat) (packed : Int) : Int :=
  let real := signed w (packed / pow2 w)
  let imag := signed w packed
  real * real + imag * imag

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem square_le_of_bounds (x bound : Int) (_hb : 0 ≤ bound)
    (hlo : -bound ≤ x) (hhi : x ≤ bound) : x * x ≤ bound * bound := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_self_le_mul_self hx hhi
  · have hneg := Int.mul_self_le_mul_self (show 0 ≤ -x by omega)
      (show -x ≤ bound by omega)
    simpa only [Int.neg_mul_neg] using hneg

theorem magnitude_nonneg (w : Nat) (packed : Int) : 0 ≤ magnitudeNumerator w packed := by
  dsimp only [magnitudeNumerator]
  have h1 := square_nonneg (signed w (packed / pow2 w))
  have h2 := square_nonneg (signed w packed)
  omega

theorem magnitude_headroom {w : Nat} (hw : 0 < w) (packed : Int) :
    magnitudeNumerator w packed < pow2 (2 * w) := by
  cases w with
  | zero => omega
  | succ k =>
    have hr := signed_succ_bounds k (packed / pow2 (k + 1))
    have hi := signed_succ_bounds k packed
    have hp := pow2_pos k
    have hp2 := Int.mul_pos hp hp
    have hr2 := square_le_of_bounds _ (pow2 k) (by omega) hr.1 (by omega)
    have hi2 := square_le_of_bounds _ (pow2 k) (by omega) hi.1 (by omega)
    dsimp only [magnitudeNumerator]
    rw [pow2_double_succ]
    omega

theorem magnitude_half_headroom {w : Nat} (hw : 0 < w) (packed : Int) :
    2 * magnitudeNumerator w packed ≤ pow2 (2 * w) := by
  cases w with
  | zero => omega
  | succ k =>
    have hr := signed_succ_bounds k (packed / pow2 (k + 1))
    have hi := signed_succ_bounds k packed
    have hp := pow2_pos k
    have hr2 := square_le_of_bounds _ (pow2 k) (by omega) hr.1 (by omega)
    have hi2 := square_le_of_bounds _ (pow2 k) (by omega) hi.1 (by omega)
    dsimp only [magnitudeNumerator]
    rw [pow2_double_succ]
    omega

theorem dsp_exact_magnitude {w : Nat} (hw0 : 0 < w) (hw : w ≤ 18)
    (s : Bool) (packed : Int) :
    (dspPrimitive w s packed).bits = magnitudeNumerator w packed := by
  unfold dspPrimitive
  rw [dspProducts_exact hw]
  rw [dspAdder_valid_bits (by omega)]
  change wrap (2 * w) ((unpack w packed).real * (unpack w packed).real +
    (unpack w packed).imag * (unpack w packed).imag) = _
  simp only [unpack, sliceUpper, sliceLower, signed_wrap]
  exact wrap_eq _ _ (magnitude_nonneg w packed) (magnitude_headroom hw0 packed)

theorem behavioral_exact_bits (w : Nat) (packed : Int) :
    (behavioralPrimitive w packed).bits = wrap (2 * w) (magnitudeNumerator w packed) := by
  rw [behavioralPrimitive_contract]
  rfl

theorem behavioral_no_wrap {w : Nat} (hw : 0 < w) (packed : Int) :
    (behavioralPrimitive w packed).bits = magnitudeNumerator w packed := by
  rw [behavioral_exact_bits]
  exact wrap_eq _ _ (magnitude_nonneg w packed) (magnitude_headroom hw packed)

/-- The unsigned result needs no exceptional overflow case, even at full scale. -/
theorem behavioral_exact_magnitude {w : Nat} (hw : 0 < w) (packed : Int) :
    behavioralPrimitive w packed =
      ⟨2 * w, 2 * ((w : Int) - 1), false, magnitudeNumerator w packed⟩ ∧
    (behavioralPrimitive w packed).decodedInteger = magnitudeNumerator w packed := by
  have h := behavioral_no_wrap hw packed
  exact ⟨congrArg (OutputWord.mk (2 * w) (2 * ((w : Int) - 1)) false) h,
    (makeWord_unsigned ..).trans h⟩

theorem behavioral_productive_word {w : Nat} (hw : 0 < w) :
    (behavioralPrimitive w (pack w (-1) 0)).bits = 1 := by
  have h := pow2_mono (show 1 ≤ 2 * w by omega)
  have hm : (2 : Int) ≤ pow2 (2 * w) := h
  have he : wrap (2 * w) 1 = 1 := wrap_eq _ _ (by decide) (by omega)
  simp [behavioralPrimitive, behavioralProducts, unpack_pack, signed_minus_one hw,
    behavioralAdder, makeWord, he]

theorem dsp_productive_word {w : Nat} (hw : 0 < w) (s : Bool) :
    (dspPrimitive w s (pack w (-1) 0)).bits = 1 := by
  have hm := pow2_mono (show 1 ≤ 2 * w by omega)
  have hm' : (2 : Int) ≤ pow2 (2 * w) := hm
  have he : wrap (2 * w) 1 = 1 := wrap_eq _ _ (by decide) (by omega)
  have h48 : wrap 48 1 = 1 := by decide
  simp [dspPrimitive, dspProducts, unpack_pack, signed_minus_one hw,
    signed_minus_one (show 0 < 30 by decide), signed_minus_one (show 0 < 25 by decide),
    signed_minus_one (show 0 < 18 by decide), dspAdder, makeWord, h48, he]

theorem behavioral_minimum_pair_exact (k : Nat) :
    (behavioralPrimitive (k + 1) (pack (k + 1) (-pow2 k) (-pow2 k))).decodedInteger =
      2 * pow2 (2 * k) := by
  have hp := pow2_pos k
  have hs : signed (k + 1) (-pow2 k) = -pow2 k :=
    signed_succ_eq k _ (by omega) (by omega)
  simp only [behavioralPrimitive, behavioralProducts, unpack_pack, hs, behavioralAdder,
    makeWord_unsigned, Int.neg_mul_neg, pow2_twice k]
  rw [wrap_eq]
  · omega
  · have := square_nonneg (pow2 k)
    omega
  · rw [pow2_double_succ]
    have := Int.mul_pos hp hp
    omega

theorem modes_agree_unsigned {w : Nat} (hw : 0 < w) (hu : w ≤ 18) (packed : Int) :
    behavioralPrimitive w packed = dspPrimitive w false packed := by
  rw [(behavioral_exact_magnitude hw packed).1]
  exact congrArg (OutputWord.mk (2 * w) (2 * ((w : Int) - 1)) false)
    (dsp_exact_magnitude hw hu false packed).symm

end Casper.SpectPower
