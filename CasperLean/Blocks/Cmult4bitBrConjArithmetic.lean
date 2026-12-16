import Std

/-!
Integer-numerator arithmetic for the pinned `cmult_4bit_br*` subsystem.

The literal ROM image is the 256 coefficients obtained from the source outer
product of `[0:7 -8:-1]` with itself. The image stores signed 8-bit numerators
with binary point 6. The independent specification decodes the two address
nibbles mathematically. Reinterpret preserves bits, and therefore arbitrary
compatible positive input-width splits use the LUT contract; the usual signed
4.3 complex product is a separate specialization.
-/

namespace CasperLean.Cmult4bitBrConj

abbrev Nibble := Fin 16
abbrev Address := Fin 256

/-- Signed four-bit two's-complement numerator, independent of the ROM image. -/
def signedNibble (x : Nibble) : Int :=
  if x.val < 8 then (x.val : Int) else (x.val : Int) - 16

/-- Source ROM coefficients; each entry denotes its integer value divided by 64. -/
def romImage : Array (Array Int) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, -8, -7, -6, -5, -4, -3, -2, -1],
  #[0, 2, 4, 6, 8, 10, 12, 14, -16, -14, -12, -10, -8, -6, -4, -2],
  #[0, 3, 6, 9, 12, 15, 18, 21, -24, -21, -18, -15, -12, -9, -6, -3],
  #[0, 4, 8, 12, 16, 20, 24, 28, -32, -28, -24, -20, -16, -12, -8, -4],
  #[0, 5, 10, 15, 20, 25, 30, 35, -40, -35, -30, -25, -20, -15, -10, -5],
  #[0, 6, 12, 18, 24, 30, 36, 42, -48, -42, -36, -30, -24, -18, -12, -6],
  #[0, 7, 14, 21, 28, 35, 42, 49, -56, -49, -42, -35, -28, -21, -14, -7],
  #[0, -8, -16, -24, -32, -40, -48, -56, 64, 56, 48, 40, 32, 24, 16, 8],
  #[0, -7, -14, -21, -28, -35, -42, -49, 56, 49, 42, 35, 28, 21, 14, 7],
  #[0, -6, -12, -18, -24, -30, -36, -42, 48, 42, 36, 30, 24, 18, 12, 6],
  #[0, -5, -10, -15, -20, -25, -30, -35, 40, 35, 30, 25, 20, 15, 10, 5],
  #[0, -4, -8, -12, -16, -20, -24, -28, 32, 28, 24, 20, 16, 12, 8, 4],
  #[0, -3, -6, -9, -12, -15, -18, -21, 24, 21, 18, 15, 12, 9, 6, 3],
  #[0, -2, -4, -6, -8, -10, -12, -14, 16, 14, 12, 10, 8, 6, 4, 2],
  #[0, -1, -2, -3, -4, -5, -6, -7, 8, 7, 6, 5, 4, 3, 2, 1]
]

/-- Executable ROM lookup, with all public addresses in its declared depth. -/
def romRead (address : Address) : Int :=
  (romImage[address.val / 16]!)[address.val % 16]!

def highNibble (address : Address) : Nibble :=
  ⟨address.val / 16, by omega⟩

def lowNibble (address : Address) : Nibble :=
  ⟨address.val % 16, by omega⟩

/-- Independent mathematical interpretation of an eight-bit ROM address. -/
def addressProduct (address : Address) : Int :=
  signedNibble (highNibble address) * signedNibble (lowNibble address)

/-- Concat input one occupies the high nibble; input two occupies the low nibble. -/
def packNibbles (high low : Nibble) : Address :=
  ⟨high.val * 16 + low.val, by omega⟩

theorem romImage_size : romImage.size * 16 = 256 := by decide

theorem romImage_row_size (row : Nibble) : (romImage[row.val]!).size = 16 := by
  exact (by decide : ∀ i : Nibble, (romImage[i.val]!).size = 16) row

theorem romImage_entry_correct (high low : Nibble) :
    (romImage[high.val]!)[low.val]! = signedNibble high * signedNibble low := by
  exact (by decide : ∀ h l : Nibble,
    (romImage[h.val]!)[l.val]! = signedNibble h * signedNibble l) high low

theorem romRead_correct (address : Address) :
    romRead address = addressProduct address := by
  exact romImage_entry_correct (highNibble address) (lowNibble address)

theorem highNibble_pack (high low : Nibble) :
    highNibble (packNibbles high low) = high := by
  apply Fin.ext
  simp only [highNibble, packNibbles]
  omega

theorem lowNibble_pack (high low : Nibble) :
    lowNibble (packNibbles high low) = low := by
  apply Fin.ext
  simp only [lowNibble, packNibbles]
  omega

theorem romRead_packNibbles (high low : Nibble) :
    romRead (packNibbles high low) = signedNibble high * signedNibble low := by
  rw [romRead_correct]
  simp only [addressProduct, highNibble_pack, lowNibble_pack]

theorem signedNibble_bounds (x : Nibble) :
    -8 ≤ signedNibble x ∧ signedNibble x ≤ 7 := by
  unfold signedNibble
  split <;> omega

theorem product_bounds (high low : Nibble) :
    -56 ≤ signedNibble high * signedNibble low ∧
      signedNibble high * signedNibble low ≤ 64 := by
  exact (by decide : ∀ h l : Nibble,
    -56 ≤ signedNibble h * signedNibble l ∧
      signedNibble h * signedNibble l ≤ 64) high low

theorem romRead_bounds (address : Address) :
    -56 ≤ romRead address ∧ romRead address ≤ 64 := by
  rw [romRead_correct]
  exact product_bounds (highNibble address) (lowNibble address)

/-- Every positive pair of input widths adding to eight is represented. -/
abbrev SplitWidth := Fin 7

def leftWidth (w : SplitWidth) : Nat := w.val + 1

def rightWidth (w : SplitWidth) : Nat := 7 - w.val

theorem splitWidths_valid (w : SplitWidth) :
    0 < leftWidth w ∧ 0 < rightWidth w ∧ leftWidth w + rightWidth w = 8 := by
  simp only [leftWidth, rightWidth]
  omega

theorem splitWidths_complete (left right : Nat)
    (hleft : 0 < left) (hright : 0 < right) (hsum : left + right = 8) :
    ∃ w : SplitWidth, leftWidth w = left ∧ rightWidth w = right := by
  refine ⟨⟨left - 1, by omega⟩, ?_, ?_⟩ <;>
    simp only [leftWidth, rightWidth] <;> omega

theorem splitCapacity (w : SplitWidth) :
    2 ^ leftWidth w * 2 ^ rightWidth w = 256 := by
  exact (by decide : ∀ i : SplitWidth,
    2 ^ leftWidth i * 2 ^ rightWidth i = 256) w

theorem concatAddress_bound (w : SplitWidth)
    (high : Fin (2 ^ leftWidth w)) (low : Fin (2 ^ rightWidth w)) :
    high.val * 2 ^ rightWidth w + low.val < 256 := by
  have hmul := Nat.mul_le_mul_right (2 ^ rightWidth w)
    (Nat.succ_le_of_lt high.isLt)
  rw [splitCapacity] at hmul
  simp only [Nat.succ_mul] at hmul
  have hlo := low.isLt
  omega

/-- Bit concatenation for all seven compatible positive width splits. -/
def concatAddress (w : SplitWidth)
    (high : Fin (2 ^ leftWidth w)) (low : Fin (2 ^ rightWidth w)) : Address :=
  ⟨high.val * 2 ^ rightWidth w + low.val, concatAddress_bound w high low⟩

structure RawInputs (w : SplitWidth) where
  a : Fin (2 ^ leftWidth w)
  b : Fin (2 ^ leftWidth w)
  c : Fin (2 ^ rightWidth w)
  d : Fin (2 ^ rightWidth w)

structure NibbleInputs where
  a : Nibble
  b : Nibble
  c : Nibble
  d : Nibble
  deriving DecidableEq

structure Components where
  real : Int
  imag : Int
  deriving DecidableEq

structure Products where
  ac : Int
  bd : Int
  bc : Int
  ad : Int
  deriving DecidableEq

def romProducts (w : SplitWidth) (x : RawInputs w) : Products :=
  { ac := romRead (concatAddress w x.a x.c)
    bd := romRead (concatAddress w x.b x.d)
    bc := romRead (concatAddress w x.b x.c)
    ad := romRead (concatAddress w x.a x.d) }

def addProducts (p : Products) : Components :=
  ⟨p.ac + p.bd, p.bc - p.ad⟩

/-- Executable four-ROM network followed by the two full-precision AddSub nodes. -/
def rawDatapath (w : SplitWidth) (x : RawInputs w) : Components :=
  addProducts (romProducts w x)

/-- Independent address-decoding contract; does not read the ROM or run the network. -/
def rawSpec (w : SplitWidth) (x : RawInputs w) : Components :=
  { real := addressProduct (concatAddress w x.a x.c) +
      addressProduct (concatAddress w x.b x.d)
    imag := addressProduct (concatAddress w x.b x.c) -
      addressProduct (concatAddress w x.a x.d) }

theorem rawDatapath_contract (w : SplitWidth) (x : RawInputs w) :
    rawDatapath w x = rawSpec w x := by
  simp only [rawDatapath, romProducts, addProducts, rawSpec, romRead_correct]

/-- Executable specialization to four nibble inputs. -/
def nibbleDatapath (x : NibbleInputs) : Components :=
  { real := romRead (packNibbles x.a x.c) + romRead (packNibbles x.b x.d)
    imag := romRead (packNibbles x.b x.c) - romRead (packNibbles x.a x.d) }

/-- Numerators of `(a + b i) * (c - d i)` for signed 4.3 inputs.
Both components have the fixed denominator 64. -/
def complexSpec (x : NibbleInputs) : Components :=
  { real := signedNibble x.a * signedNibble x.c + signedNibble x.b * signedNibble x.d
    imag := signedNibble x.b * signedNibble x.c - signedNibble x.a * signedNibble x.d }

theorem nibbleDatapath_contract (x : NibbleInputs) :
    nibbleDatapath x = complexSpec x := by
  simp only [nibbleDatapath, complexSpec, romRead_packNibbles]

def asRawNibbles (x : NibbleInputs) : RawInputs ⟨3, by decide⟩ :=
  { a := x.a, b := x.b, c := x.c, d := x.d }

theorem raw_nibble_agreement (x : NibbleInputs) :
    rawDatapath ⟨3, by decide⟩ (asRawNibbles x) = nibbleDatapath x := by
  rfl

theorem rawDatapath_bounds (w : SplitWidth) (x : RawInputs w) :
    -112 ≤ (rawDatapath w x).real ∧ (rawDatapath w x).real ≤ 128 ∧
      -120 ≤ (rawDatapath w x).imag ∧ (rawDatapath w x).imag ≤ 120 := by
  have hac := romRead_bounds (concatAddress w x.a x.c)
  have hbd := romRead_bounds (concatAddress w x.b x.d)
  have hbc := romRead_bounds (concatAddress w x.b x.c)
  have had := romRead_bounds (concatAddress w x.a x.d)
  simp only [rawDatapath, romProducts, addProducts]
  omega

theorem nibbleDatapath_bounds (x : NibbleInputs) :
    -112 ≤ (nibbleDatapath x).real ∧ (nibbleDatapath x).real ≤ 128 ∧
      -120 ≤ (nibbleDatapath x).imag ∧ (nibbleDatapath x).imag ≤ 120 := by
  simpa only [raw_nibble_agreement] using
    rawDatapath_bounds ⟨3, by decide⟩ (asRawNibbles x)

theorem complexSpec_bounds (x : NibbleInputs) :
    -112 ≤ (complexSpec x).real ∧ (complexSpec x).real ≤ 128 ∧
      -120 ≤ (complexSpec x).imag ∧ (complexSpec x).imag ≤ 120 := by
  simpa only [nibbleDatapath_contract] using nibbleDatapath_bounds x

structure FixedFormat where
  signed : Bool
  width : Nat
  binaryPoint : Nat
  deriving DecidableEq

def romFormat : FixedFormat := ⟨true, 8, 6⟩

def outputFormat : FixedFormat := ⟨true, 9, 6⟩

theorem formats_exact :
    romFormat.signed = true ∧ romFormat.width = 8 ∧ romFormat.binaryPoint = 6 ∧
    outputFormat.signed = true ∧ outputFormat.width = 9 ∧ outputFormat.binaryPoint = 6 := by
  decide

def encodeSigned8 (x : Int) : Fin 256 := ⟨(x % 256).toNat, by omega⟩

def decodeSigned8 (bits : Fin 256) : Int :=
  if bits.val < 128 then (bits.val : Int) else (bits.val : Int) - 256

def encodeSigned9 (x : Int) : Fin 512 := ⟨(x % 512).toNat, by omega⟩

def decodeSigned9 (bits : Fin 512) : Int :=
  if bits.val < 256 then (bits.val : Int) else (bits.val : Int) - 512

theorem signed8_roundtrip (x : Int) (hlo : -128 ≤ x) (hhi : x < 128) :
    decodeSigned8 (encodeSigned8 x) = x := by
  by_cases h : (x % 256).toNat < 128
  · simp only [decodeSigned8, encodeSigned8]
    omega
  · simp only [decodeSigned8, encodeSigned8]
    omega

theorem signed9_roundtrip (x : Int) (hlo : -256 ≤ x) (hhi : x < 256) :
    decodeSigned9 (encodeSigned9 x) = x := by
  by_cases h : (x % 512).toNat < 256
  · simp only [decodeSigned9, encodeSigned9]
    omega
  · simp only [decodeSigned9, encodeSigned9]
    omega

theorem rom_storage_exact (address : Address) :
    decodeSigned8 (encodeSigned8 (romRead address)) = romRead address := by
  have hb := romRead_bounds address
  apply signed8_roundtrip <;> omega

theorem output_storage_exact (w : SplitWidth) (x : RawInputs w) :
    decodeSigned9 (encodeSigned9 (rawDatapath w x).real) = (rawDatapath w x).real ∧
    decodeSigned9 (encodeSigned9 (rawDatapath w x).imag) = (rawDatapath w x).imag := by
  have hb := rawDatapath_bounds w x
  constructor <;> apply signed9_roundtrip <;> omega

theorem zero_input_witness :
    nibbleDatapath ⟨0, 0, 0, 0⟩ = ⟨0, 0⟩ := by decide

theorem conjugation_witness :
    nibbleDatapath ⟨1, 2, 3, 4⟩ = ⟨11, 2⟩ := by decide

theorem conjugation_differs_from_unconjugated :
    nibbleDatapath ⟨1, 2, 3, 4⟩ ≠ ⟨-5, 10⟩ := by decide

theorem headroom_witness :
    nibbleDatapath ⟨8, 8, 8, 8⟩ = ⟨128, 0⟩ := by decide

theorem eight_bit_wrap_counterexample :
    decodeSigned8 (encodeSigned8 (nibbleDatapath ⟨8, 8, 8, 8⟩).real) = -128 ∧
      decodeSigned8 (encodeSigned8 (nibbleDatapath ⟨8, 8, 8, 8⟩).real) ≠
        (nibbleDatapath ⟨8, 8, 8, 8⟩).real := by decide

/-- A 3/5 split obeys LUT addressing but is not ordinary signed 3-bit times
signed 5-bit multiplication: concatenating the two encoded ones gives 0x21. -/
theorem mixed_width_lut_witness :
    rawDatapath ⟨2, by decide⟩ ⟨1, 0, 1, 0⟩ = ⟨2, 0⟩ := by decide

end CasperLean.Cmult4bitBrConj
