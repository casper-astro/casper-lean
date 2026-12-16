import CasperLean.Blocks.TapAsyncConfig
import CasperLean.Blocks.LastTapRealArithmetic

/-!
# Bit-exact arithmetic of the pinned asynchronous PFB tap

The source's two equal MSB slices are modeled at the actual physical input
width. Surplus low bits of a wider input are not multiplied; RAM preserves the
whole input word. Full-precision signed/unsigned products have no rounding or
overflow loss. Packing places real above imaginary, and prior taps below both.
-/

namespace CasperLean.TapAsync.Arithmetic

def decode (debug : Bool) (x : BitVec w) : Int :=
  if debug then (x.toNat : Int) else x.toInt

def unsignedProduct (x : BitVec a) (y : BitVec b) : BitVec (a + b) :=
  BitVec.ofNat (a + b) (x.toNat * y.toNat)

theorem unsigned_product_bound (x : BitVec a) (y : BitVec b) :
    x.toNat * y.toNat < 2 ^ (a + b) := by
  have h₁ := Nat.mul_le_mul_left x.toNat (Nat.le_of_lt y.isLt)
  have h₂ := Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos b)
  rw [Nat.pow_add]
  omega

theorem unsignedProduct_exact (x : BitVec a) (y : BitVec b) :
    (unsignedProduct x y).toNat = x.toNat * y.toNat := by
  simp [unsignedProduct, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (unsigned_product_bound x y)]

def multiply (debug : Bool) (x : BitVec a) (y : BitVec b) : BitVec (a + b) :=
  if debug then unsignedProduct x y else LastTapReal.fullProduct x y

theorem multiply_exact (debug : Bool) (x : BitVec a) (y : BitVec b) :
    decode debug (multiply debug x y) = decode debug x * decode debug y := by
  cases debug <;>
    simp [decode, multiply, unsignedProduct_exact, LastTapReal.fullProduct_toInt,
      Int.natCast_mul]

theorem signed_product_bound (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (x : BitVec a) (y : BitVec b) :
    -(2 : Int) ^ (a + b - 1) ≤ x.toInt * y.toInt ∧
      x.toInt * y.toInt < (2 : Int) ^ (a + b - 1) :=
  LastTapReal.signed_product_bounds ha hb x y

def realPart (c : Config) (din : BitVec c.dinWidth) : BitVec c.dataWidth :=
  din.extractLsb' (c.dinWidth - c.dataWidth) c.dataWidth

def imagPart (c : Config) (din : BitVec c.dinWidth) : BitVec c.dataWidth :=
  din.extractLsb' (c.dinWidth - 2 * c.dataWidth) c.dataWidth

def coeffHead (c : Config) (coeffs : BitVec c.coeffBusWidth) : BitVec c.coeffWidth :=
  coeffs.extractLsb' 0 c.coeffWidth

def coeffTail (c : Config) (coeffs : BitVec c.coeffBusWidth) : BitVec c.coeffOutWidth :=
  coeffs.extractLsb' c.coeffWidth c.coeffOutWidth

abbrev PairWord (c : Config) := BitVec (c.productWidth + c.productWidth)

def products (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) : BitVec c.productWidth × BitVec c.productWidth :=
  (multiply c.raw.debugMode (realPart c din) (coeffHead c coeffs),
   multiply c.raw.debugMode (imagPart c din) (coeffHead c coeffs))

def packPair (re im : BitVec w) : BitVec (w + w) := re ++ im

def splitPair (x : BitVec (w + w)) : BitVec w × BitVec w :=
  (x.extractLsb' w w, x.extractLsb' 0 w)

def productPair (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) : PairWord c :=
  packPair (products c din coeffs).1 (products c din coeffs).2

def decodePair (debug : Bool) (x : BitVec (w + w)) : Int × Int :=
  (decode debug (splitPair x).1, decode debug (splitPair x).2)

/-- Independent public arithmetic, using physical source bit offsets directly. -/
def numericalSpec (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) : Int × Int :=
  (decode c.raw.debugMode (din.extractLsb' (c.dinWidth - c.dataWidth) c.dataWidth) *
      decode c.raw.debugMode (coeffs.extractLsb' 0 c.coeffWidth),
   decode c.raw.debugMode (din.extractLsb' (c.dinWidth - 2 * c.dataWidth) c.dataWidth) *
      decode c.raw.debugMode (coeffs.extractLsb' 0 c.coeffWidth))

theorem split_pack (re im : BitVec w) : splitPair (packPair re im) = (re, im) := by
  simp [splitPair, packPair, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]

theorem pack_split (x : BitVec (w + w)) :
    packPair (splitPair x).1 (splitPair x).2 = x :=
  BitVec.extractLsb'_append_extractLsb'

theorem product_contract (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) :
    decodePair c.raw.debugMode (productPair c din coeffs) = numericalSpec c din coeffs := by
  unfold decodePair productPair
  rw [split_pack]
  simp only [products, Config.productWidth]
  rw [multiply_exact, multiply_exact]
  rfl

theorem zero_pair (debug : Bool) (w : Nat) :
    decodePair debug (0 : BitVec (w + w)) = (0, 0) := by
  cases debug <;> simp [decodePair, splitPair, decode]

theorem real_offset (c : Config) :
    c.dinWidth - c.dataWidth + c.dataWidth = c.dinWidth := by
  have := c.dimensions
  omega

theorem imag_offset (c : Config) :
    c.dinWidth - 2 * c.dataWidth + c.dataWidth = c.dinWidth - c.dataWidth := by
  have := c.dimensions
  omega

theorem coeff_head_value (c : Config) (x : BitVec c.coeffBusWidth) :
    (coeffHead c x).toNat = x.toNat % 2 ^ c.coeffWidth := by
  simp [coeffHead]

theorem coeff_tail_value (c : Config) (x : BitVec c.coeffBusWidth) :
    (coeffTail c x).toNat = (x.toNat >>> c.coeffWidth) % 2 ^ c.coeffOutWidth := rfl

def appendPrior {c : Config} (pair : PairWord c) (prior : BitVec c.tapsWidth) :
    BitVec ((c.productWidth + c.productWidth) + c.tapsWidth) := pair ++ prior

def localField {c : Config} (x : BitVec ((c.productWidth + c.productWidth) + c.tapsWidth)) :
    PairWord c := x.extractLsb' c.tapsWidth (c.productWidth + c.productWidth)

def priorField {c : Config} (x : BitVec ((c.productWidth + c.productWidth) + c.tapsWidth)) :
    BitVec c.tapsWidth := x.extractLsb' 0 c.tapsWidth

theorem local_append (pair : PairWord c) (prior : BitVec c.tapsWidth) :
    localField (appendPrior pair prior) = pair := BitVec.extractLsb'_append_eq_left

theorem prior_append (pair : PairWord c) (prior : BitVec c.tapsWidth) :
    priorField (appendPrior pair prior) = prior := BitVec.extractLsb'_append_eq_right

theorem packing_injective (x y : PairWord c) (p q : BitVec c.tapsWidth)
    (h : appendPrior x p = appendPrior y q) : x = y ∧ p = q := by
  exact ⟨by simpa only [local_append] using congrArg localField h,
    by simpa only [prior_append] using congrArg priorField h⟩

theorem packed_width (c : Config) :
    (c.productWidth + c.productWidth) + c.tapsWidth = c.tapsOutWidth := by
  unfold Config.tapsOutWidth
  omega

def taggedProduct (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) :
    LastTapReal.TaggedWord c.productWidth × LastTapReal.TaggedWord c.productWidth :=
  (⟨(products c din coeffs).1, !c.raw.debugMode, c.productBinPt⟩,
   ⟨(products c din coeffs).2, !c.raw.debugMode, c.productBinPt⟩)

theorem product_metadata (c : Config) (din : BitVec c.dinWidth)
    (coeffs : BitVec c.coeffBusWidth) :
    (taggedProduct c din coeffs).1.signed = !c.raw.debugMode ∧
    (taggedProduct c din coeffs).2.signed = !c.raw.debugMode ∧
    (taggedProduct c din coeffs).1.binaryPoint = c.productBinPt ∧
    (taggedProduct c din coeffs).2.binaryPoint = c.productBinPt :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact scaled-integer multiplication; neither rounding nor saturation is applied. -/
theorem dyadic_product (debug : Bool) (a b : Nat) (x : BitVec a) (y : BitVec b) :
    LastTapReal.Dyadic.mk (decode debug (multiply debug x y))
        ((if debug then 0 else a - 1) + (if debug then 0 else b - 1)) =
      (LastTapReal.Dyadic.mk (decode debug x) (if debug then 0 else a - 1)).mul
        (LastTapReal.Dyadic.mk (decode debug y) (if debug then 0 else b - 1)) := by
  rw [multiply_exact]
  rfl

theorem signed_unsigned_distinction :
    decode false (multiply false (BitVec.ofNat 4 15) (BitVec.ofNat 4 3)) = -3 ∧
    decode true (multiply true (BitVec.ofNat 4 15) (BitVec.ofNat 4 3)) = 45 := by decide

theorem signed_one_bit_boundary :
    decode false (multiply false (BitVec.ofNat 1 1) (BitVec.ofNat 1 1)) = 1 := by decide

end CasperLean.TapAsync.Arithmetic
