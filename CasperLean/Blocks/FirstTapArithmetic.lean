import CasperLean.Blocks.FirstTapConfig
import CasperLean.Blocks.LastTapRealArithmetic

/-!
The two full-precision multiplier paths in the pinned complex first_tap.
The public arithmetic specification uses raw bit fields and signed integers;
it does not invoke the executable multiplier or the circuit interpreter.
-/
namespace Casper.FirstTap

abbrev Word := CasperLean.LastTapReal.TaggedWord

structure Input (c : Config) where
  din : Word c.N
  sync : Bool
  coeffs : Word c.K
  deriving DecidableEq, Repr

def realSlice (c : Config) (d : BitVec c.N) : BitVec c.B :=
  d.extractLsb' (c.N - c.B) c.B

def imagSlice (c : Config) (d : BitVec c.N) : BitVec c.B :=
  d.extractLsb' 0 c.B

def coefficient (c : Config) (q : BitVec c.K) : BitVec c.C :=
  q.extractLsb' 0 c.C

def coefficientTail (c : Config) (q : BitVec c.K) : BitVec (c.K - c.C) :=
  q.extractLsb' c.C (c.K - c.C)

def realProduct (c : Config) (i : Input c) : BitVec (c.B + c.C) :=
  CasperLean.LastTapReal.fullProduct (realSlice c i.din.bits)
    (coefficient c i.coeffs.bits)

def imagProduct (c : Config) (i : Input c) : BitVec (c.B + c.C) :=
  CasperLean.LastTapReal.fullProduct (imagSlice c i.din.bits)
    (coefficient c i.coeffs.bits)

def pack (r i : BitVec w) : BitVec (w + w) := r ++ i

def datapath (c : Config) (i : Input c) : BitVec ((c.B + c.C) + (c.B + c.C)) :=
  pack (realProduct c i) (imagProduct c i)

/-- A direct signed integer field specification, independent of the slices above. -/
def signedField (width offset : Nat) (bits : BitVec n) : Int :=
  ((bits.toNat >>> offset : Nat) : Int).bmod (2 ^ width)

def realInteger (c : Config) (i : Input c) : Int :=
  signedField c.B (c.N - c.B) i.din.bits * signedField c.C 0 i.coeffs.bits

def imagInteger (c : Config) (i : Input c) : Int :=
  signedField c.B 0 i.din.bits * signedField c.C 0 i.coeffs.bits

def arithmeticSpec (c : Config) (i : Input c) :
    BitVec ((c.B + c.C) + (c.B + c.C)) :=
  (BitVec.ofInt (c.B + c.C) (realInteger c i)) ++
    (BitVec.ofInt (c.B + c.C) (imagInteger c i))

theorem realSlice_integer (c : Config) (d : BitVec c.N) :
    (realSlice c d).toInt = signedField c.B (c.N - c.B) d := by
  simp [realSlice, signedField, BitVec.toInt_extractLsb']

theorem imagSlice_integer (c : Config) (d : BitVec c.N) :
    (imagSlice c d).toInt = signedField c.B 0 d := by
  simp [imagSlice, signedField, BitVec.toInt_extractLsb']

theorem coefficient_integer (c : Config) (q : BitVec c.K) :
    (coefficient c q).toInt = signedField c.C 0 q := by
  simp [coefficient, signedField, BitVec.toInt_extractLsb']

theorem product_exact (c : Config) (i : Input c) :
    (realProduct c i).toInt = realInteger c i ∧
    (imagProduct c i).toInt = imagInteger c i := by
  constructor
  · simp only [realProduct, CasperLean.LastTapReal.fullProduct_toInt,
      realInteger, realSlice_integer, coefficient_integer]
  · simp only [imagProduct, CasperLean.LastTapReal.fullProduct_toInt,
      imagInteger, imagSlice_integer, coefficient_integer]

/-- Both mathematical products fit their complete signed output words. -/
theorem no_arithmetic_overflow (c : Config) (i : Input c) :
    (-(2 : Int) ^ (c.B + c.C - 1) ≤ realInteger c i ∧
      realInteger c i < (2 : Int) ^ (c.B + c.C - 1)) ∧
    (-(2 : Int) ^ (c.B + c.C - 1) ≤ imagInteger c i ∧
      imagInteger c i < (2 : Int) ^ (c.B + c.C - 1)) := by
  have hr := CasperLean.LastTapReal.signed_product_bounds c.B_pos c.C_pos
    (realSlice c i.din.bits) (coefficient c i.coeffs.bits)
  have hi := CasperLean.LastTapReal.signed_product_bounds c.B_pos c.C_pos
    (imagSlice c i.din.bits) (coefficient c i.coeffs.bits)
  simpa only [realSlice_integer, imagSlice_integer, coefficient_integer,
    realInteger, imagInteger] using And.intro hr hi

theorem pack_real (r i : BitVec w) : (pack r i).extractLsb' w w = r :=
  BitVec.extractLsb'_append_eq_left

theorem pack_imag (r i : BitVec w) : (pack r i).extractLsb' 0 w = i :=
  BitVec.extractLsb'_append_eq_right

/-- Executable slicing, reinterpretation, full multiplication and packing refine
the independently defined bit-field arithmetic specification. -/
theorem datapath_contract (c : Config) (i : Input c) :
    datapath c i = arithmeticSpec c i := by
  simp only [datapath, pack, realProduct, imagProduct,
    CasperLean.LastTapReal.fullProduct, arithmeticSpec, realInteger,
    imagInteger, realSlice_integer, imagSlice_integer, coefficient_integer]

theorem packed_numerical_contract (c : Config) (i : Input c) :
    ((datapath c i).extractLsb' (c.B + c.C) (c.B + c.C)).toInt =
      realInteger c i ∧
    ((datapath c i).extractLsb' 0 (c.B + c.C)).toInt = imagInteger c i := by
  simpa only [datapath, pack_real, pack_imag] using product_exact c i

/-- Exact dyadic values; each component's denominator is positive. -/
theorem product_binary_points (c : Config) :
    (c.B - 1) + (c.C - 1) = c.B + c.C - 2 ∧
    2 ^ (c.B + c.C - 2) = 2 ^ (c.B - 1) * 2 ^ (c.C - 1) ∧
    0 < 2 ^ (c.B + c.C - 2) := by
  have hb := c.B_pos
  have hc := c.C_pos
  have h : (c.B - 1) + (c.C - 1) = c.B + c.C - 2 := by omega
  exact ⟨h, by rw [← h, Nat.pow_add], Nat.two_pow_pos _⟩

theorem coefficient_tail_bits (c : Config) (q : BitVec c.K) :
    (coefficientTail c q).toNat = (q.toNat >>> c.C) % 2 ^ (c.K - c.C) := rfl

theorem datapath_metadata_independent (c : Config) (d : BitVec c.N) (q : BitVec c.K)
    (sd sq sd' sq' : Bool) (bd bq bd' bq' : Int) (sync sync' : Bool) :
    datapath c ⟨⟨d, sd, bd⟩, sync, ⟨q, sq, bq⟩⟩ =
      datapath c ⟨⟨d, sd', bd'⟩, sync', ⟨q, sq', bq'⟩⟩ := rfl

theorem datapath_no_sync_gate (c : Config) (i : Input c) (s : Bool) :
    datapath c { i with sync := s } = datapath c i := rfl

/-- Tags here describe the post-reinterpretation types, not upstream tags. -/
def componentMetadata (c : Config) : Nat × Bool × Int :=
  (c.B + c.C, true, (c.B + c.C - 2 : Nat))

def tapMetadata (c : Config) : Nat × Bool × Int :=
  ((c.B + c.C) + (c.B + c.C), false, 0)

def tailMetadata (c : Config) : Nat × Bool × Int := (c.K - c.C, false, 0)

theorem public_widths (c : Config) :
    (tapMetadata c).1 = 2 * (c.B + c.C) ∧
    0 < (tailMetadata c).1 := by
  have h := c.C_lt_K
  simp only [tapMetadata, tailMetadata]
  constructor <;> omega

end Casper.FirstTap
