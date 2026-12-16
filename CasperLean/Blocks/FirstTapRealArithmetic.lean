import CasperLean.Blocks.FirstTapRealConfig
import CasperLean.Blocks.LastTapRealArithmetic

/-!
# Real first-tap primitive arithmetic

The pinned real subsystem reinterprets the whole actual N-bit data word.
BitWidthIn changes its binary point, not its width. Only the lowest C bits
of the coefficient bus are multiplied; the upper K-C bits pass immediately.
The public specification below reads integer bit fields independently of the
represented Slice, Reinterpret and full-precision Mult composition.
-/
namespace Casper.FirstTapReal

abbrev Word := CasperLean.LastTapReal.TaggedWord

structure Input (c : Config) where
  din : Word c.N
  sync : Bool
  coeffs : Word c.K
  deriving DecidableEq, Repr

def reinterpret (bp : Int) (w : Word width) : Word width :=
  ⟨w.bits, true, bp⟩

def coefficient (c : Config) (q : BitVec c.K) : BitVec c.C :=
  q.extractLsb' 0 c.C

def coefficientTail (c : Config) (q : BitVec c.K) : BitVec (c.K - c.C) :=
  q.extractLsb' c.C (c.K - c.C)

def dataOperand (c : Config) (i : Input c) : Word c.N :=
  reinterpret c.inputBP i.din

def coefficientOperand (c : Config) (i : Input c) : Word c.C :=
  reinterpret c.coeffBP ⟨coefficient c i.coeffs.bits, false, 0⟩

def datapath (c : Config) (i : Input c) : BitVec (c.N + c.C) :=
  CasperLean.LastTapReal.fullProduct (dataOperand c i).bits
    (coefficientOperand c i).bits

/-- Direct two's-complement coefficient field; no executable Slice is called. -/
def coefficientInteger (c : Config) (q : BitVec c.K) : Int :=
  (q.toNat : Int).bmod (2 ^ c.C)

def productInteger (c : Config) (i : Input c) : Int :=
  i.din.bits.toInt * coefficientInteger c i.coeffs.bits

def arithmeticSpec (c : Config) (i : Input c) : BitVec (c.N + c.C) :=
  BitVec.ofInt (c.N + c.C) (productInteger c i)

/-- Integer numerator with a signed binary exponent: value = numerator * 2^(-bp).
This representation permits all resolved integer binary points without clamping. -/
structure Dyadic where
  numerator : Int
  bp : Int
  deriving DecidableEq, Repr

def Dyadic.mul (a b : Dyadic) : Dyadic := ⟨a.numerator * b.numerator, a.bp + b.bp⟩

def decode (bp : Int) (bits : BitVec width) : Dyadic := ⟨bits.toInt, bp⟩

theorem reinterpret_exact (bp : Int) (w : Word width) :
    (reinterpret bp w).bits = w.bits ∧
    (reinterpret bp w).signed = true ∧
    (reinterpret bp w).binaryPoint = bp := ⟨rfl, rfl, rfl⟩

theorem coefficient_integer (c : Config) (q : BitVec c.K) :
    (coefficient c q).toInt = coefficientInteger c q := by
  simp [coefficient, coefficientInteger, BitVec.toInt_extractLsb']

theorem datapath_exact (c : Config) (i : Input c) :
    (datapath c i).toInt = productInteger c i := by
  simp only [datapath, CasperLean.LastTapReal.fullProduct_toInt,
    dataOperand, coefficientOperand, reinterpret, productInteger, coefficient_integer]

/-- Executable primitive composition agrees with the independent integer field spec. -/
theorem datapath_contract (c : Config) (i : Input c) :
    datapath c i = arithmeticSpec c i := by
  simp only [datapath, CasperLean.LastTapReal.fullProduct, dataOperand,
    coefficientOperand, reinterpret, arithmeticSpec, productInteger, coefficient_integer]

theorem no_arithmetic_overflow (c : Config) (i : Input c) :
    -(2 : Int) ^ (c.N + c.C - 1) ≤ productInteger c i ∧
    productInteger c i < (2 : Int) ^ (c.N + c.C - 1) := by
  simpa only [coefficient_integer, productInteger] using
    CasperLean.LastTapReal.signed_product_bounds c.N_pos c.C_pos
      i.din.bits (coefficient c i.coeffs.bits)

theorem exact_dyadic_product (c : Config) (i : Input c) :
    decode c.productBP (datapath c i) =
      (decode c.inputBP i.din.bits).mul
        ⟨coefficientInteger c i.coeffs.bits, c.coeffBP⟩ := by
  simp only [decode, Dyadic.mul, datapath_exact, productInteger, Config.productBP]

theorem product_binary_point (c : Config) :
    c.productBP = c.raw.bitWidthIn + c.raw.coeffBitWidth - 2 := by
  simp only [Config.productBP, Config.inputBP, Config.coeffBP]
  omega

theorem coefficient_tail_bits (c : Config) (q : BitVec c.K) :
    (coefficientTail c q).toNat = (q.toNat >>> c.C) % 2 ^ (c.K - c.C) := rfl

theorem operand_widths (c : Config) :
    0 < c.N + c.C ∧ 0 < c.K - c.C := by
  have hn := c.N_pos
  have hc := c.C_lt_K
  omega

theorem arbitrary_input_metadata (c : Config) (d : BitVec c.N) (q : BitVec c.K)
    (sd sq sd' sq' : Bool) (bd bq bd' bq' : Int) (s s' : Bool) :
    datapath c ⟨⟨d, sd, bd⟩, s, ⟨q, sq, bq⟩⟩ =
      datapath c ⟨⟨d, sd', bd'⟩, s', ⟨q, sq', bq'⟩⟩ := rfl

theorem no_sync_gate (c : Config) (i : Input c) (s : Bool) :
    datapath c { i with sync := s } = datapath c i := rfl

/-- Distinguishes signed multiplication from unsigned and truncated alternatives. -/
theorem signed_product_witness :
    (CasperLean.LastTapReal.fullProduct (BitVec.ofNat 4 15) (BitVec.ofNat 3 2)).toInt = -2 ∧
    (CasperLean.LastTapReal.fullProduct (BitVec.ofNat 4 8) (BitVec.ofNat 3 4)).toInt = 32 ∧
    (CasperLean.LastTapReal.fullProduct (BitVec.ofNat 1 1) (BitVec.ofNat 1 1)).toInt = 1 := by
  decide

end Casper.FirstTapReal
