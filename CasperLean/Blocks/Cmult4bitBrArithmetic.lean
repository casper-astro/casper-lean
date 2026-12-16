import Std

/-!
Exact arithmetic for the source-pinned, non-conjugating `cmult_4bit_br`.
The ROM is a literal address-ordered snapshot of the 256 entries in the
pinned SLX outer-product table, represented by integer numerators at binary
point six.  The independent specification uses signed input decoding and
integer complex arithmetic; it does not read the ROM or call the circuit.
-/
namespace Casper.Cmult4bitBr

abbrev Nibble := Fin 16

/-- Two's-complement interpretation of a four-bit word. -/
def decode4 (word : Nibble) : Int :=
  if word.val < 8 then (word.val : Int) else (word.val : Int) - 16

/-- The Concat input-one word supplies the high four address bits. -/
def packedAddress (hi lo : Nibble) : Fin 256 :=
  ⟨16 * hi.val + lo.val, by
    have hhi := hi.isLt
    have hlo := lo.isLt
    omega⟩

/-- Literal ROM contents, with values scaled by 64 to exact integer numerators. -/
def romTable : Array (Array Int) := #[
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

/-- Read the represented single-port ROM by its unsigned eight-bit address. -/
def romRead (address : Fin 256) : Int := romTable[address.val / 16]![address.val % 16]!

/-- Reinterpret, concatenate, then read one of the four identically initialized ROMs. -/
def romProduct (hi lo : Nibble) : Int := romRead (packedAddress hi lo)

theorem romTable_size : romTable.size = 16 := by decide

theorem romTable_row_size : ∀ row : Fin 16, (romTable[row.val]!).size = 16 := by decide

theorem packedAddress_bounds (hi lo : Nibble) :
    16 * hi.val + lo.val < 256 := (packedAddress hi lo).isLt

theorem decode4_bounds (word : Nibble) :
    -8 ≤ decode4 word ∧ decode4 word ≤ 7 := by
  have h := word.isLt
  unfold decode4
  split <;> omega

/-- Exhaustive kernel computation over the complete 16 by 16 address domain. -/
theorem romProduct_correct : ∀ hi lo : Nibble,
    romProduct hi lo = decode4 hi * decode4 lo := by decide

/-- The first ROM's additional transpose preserves every stored value. -/
theorem romProduct_transpose (hi lo : Nibble) :
    romProduct hi lo = romProduct lo hi := by
  rw [romProduct_correct, romProduct_correct, Int.mul_comm]

/-- Tight bounds for all table words, used without enumerating input quadruples. -/
theorem romProduct_bounds : ∀ hi lo : Nibble,
    -56 ≤ romProduct hi lo ∧ romProduct hi lo ≤ 64 := by decide

structure Sample where
  a : Nibble
  b : Nibble
  c : Nibble
  d : Nibble
  deriving DecidableEq

/-- Exact output numerators with the common binary point six. -/
structure ComplexWord where
  real : Int
  imag : Int
  deriving DecidableEq

/-- Public arithmetic specification: ordinary complex multiplication on signed words. -/
def specValue (x : Sample) : ComplexWord :=
  { real := decode4 x.a * decode4 x.c - decode4 x.b * decode4 x.d
    imag := decode4 x.b * decode4 x.c + decode4 x.a * decode4 x.d }

/-- Executable source datapath: four table reads and the two full-precision AddSubs. -/
def circuitValue (x : Sample) : ComplexWord :=
  { real := romProduct x.a x.c - romProduct x.b x.d
    imag := romProduct x.b x.c + romProduct x.a x.d }

theorem circuitValue_eq_spec (x : Sample) : circuitValue x = specValue x := by
  simp only [circuitValue, specValue, romProduct_correct]

theorem circuitValue_bounds (x : Sample) :
    (-120 ≤ (circuitValue x).real ∧ (circuitValue x).real ≤ 120) ∧
    (-112 ≤ (circuitValue x).imag ∧ (circuitValue x).imag ≤ 128) := by
  obtain ⟨hacLower, hacUpper⟩ := romProduct_bounds x.a x.c
  obtain ⟨hbdLower, hbdUpper⟩ := romProduct_bounds x.b x.d
  obtain ⟨hbcLower, hbcUpper⟩ := romProduct_bounds x.b x.c
  obtain ⟨hadLower, hadUpper⟩ := romProduct_bounds x.a x.d
  simp only [circuitValue]
  omega

theorem specValue_bounds (x : Sample) :
    (-120 ≤ (specValue x).real ∧ (specValue x).real ≤ 120) ∧
    (-112 ≤ (specValue x).imag ∧ (specValue x).imag ≤ 128) := by
  rw [← circuitValue_eq_spec]
  exact circuitValue_bounds x

/-- The nine-bit output representation, including modular packing for arbitrary integers. -/
def encode9 (value : Int) : Fin 512 :=
  ⟨(value % 512).toNat, by omega⟩

def decode9 (word : Fin 512) : Int :=
  if word.val < 256 then (word.val : Int) else (word.val : Int) - 512

/-- Every representable signed nine-bit numerator round-trips exactly. -/
theorem decode9_encode9 (value : Int) (lower : -256 ≤ value) (upper : value < 256) :
    decode9 (encode9 value) = value := by
  unfold decode9 encode9
  simp only
  split <;> omega

def encodedOutput (x : Sample) : Fin 512 × Fin 512 :=
  (encode9 (circuitValue x).real, encode9 (circuitValue x).imag)

def decodeOutput (words : Fin 512 × Fin 512) : ComplexWord :=
  ⟨decode9 words.1, decode9 words.2⟩

/-- Packing cannot round, truncate, wrap, or saturate any supported output value. -/
theorem encodedOutput_exact (x : Sample) : decodeOutput (encodedOutput x) = specValue x := by
  obtain ⟨⟨hrLower, hrUpper⟩, ⟨hiLower, hiUpper⟩⟩ := circuitValue_bounds x
  have hr : decode9 (encode9 (circuitValue x).real) = (circuitValue x).real :=
    decode9_encode9 _ (by omega) (by omega)
  have hi : decode9 (encode9 (circuitValue x).imag) = (circuitValue x).imag :=
    decode9_encode9 _ (by omega) (by omega)
  change (ComplexWord.mk (decode9 (encode9 (circuitValue x).real))
    (decode9 (encode9 (circuitValue x).imag))) = specValue x
  rw [hr, hi]
  exact circuitValue_eq_spec x

/-- All four physical words are 1000, the signed numerator -8. -/
def headroomSample : Sample := ⟨8, 8, 8, 8⟩

theorem headroom_witness :
    circuitValue headroomSample = ⟨0, 128⟩ ∧
    (encodedOutput headroomSample).2.val = 128 := by decide

/-- Zero real components distinguish ordinary multiplication from conjugation. -/
def signSample : Sample := ⟨0, 1, 0, 1⟩

theorem nonconjugating_sign_witness : circuitValue signSample = ⟨-1, 0⟩ := by decide

/-- Exact excerpts of the upstream block guide, separate from the SLX mask. -/
def guideSummary : String := include_str "../../certificates/sources/cmult_4bit_br/summary.rst"

def guideOutputs : String := include_str "../../certificates/sources/cmult_4bit_br/outputs.rst"

theorem guide_text :
    guideSummary =
      "Perform a complex multiplication (*a* + *bi*)(\\ *c* + *di*) = (*ac* −\n*bd*) + (*ad* + *bc*)\\ *i*. Implements the logic in Block RAM.\n" ∧
    guideOutputs =
      "| real   | out   | Inherited   | ac-bd                                 |\n+--------+-------+-------------+---------------------------------------+\n| imag   | out   | Inherited   | ad+bc                                 |\n" :=
  ⟨rfl, rfl⟩

/-- Ordinary complex multiplication, with the cross terms in guide order. -/
def multiplyComplex (z w : ComplexWord) : ComplexWord :=
  ⟨z.real * w.real - z.imag * w.imag, z.real * w.imag + z.imag * w.real⟩

def documentedProduct (x : Sample) : ComplexWord :=
  multiplyComplex ⟨decode4 x.a, decode4 x.b⟩ ⟨decode4 x.c, decode4 x.d⟩

/-- The circuit sums bc before ad. The guide orders the summands as ad + bc. -/
theorem documented_product (x : Sample) :
    specValue x = documentedProduct x ∧
    documentedProduct x = ⟨decode4 x.a * decode4 x.c - decode4 x.b * decode4 x.d,
      decode4 x.a * decode4 x.d + decode4 x.b * decode4 x.c⟩ := by
  refine ⟨?_, rfl⟩
  simp only [specValue, documentedProduct, multiplyComplex, Int.add_comm]

/-- A nonzero productive sample is available independently of latency parameters. -/
def unitSample : Sample := ⟨1, 0, 1, 0⟩

theorem unitSample_value : circuitValue unitSample = ⟨1, 0⟩ := by decide

/-- Resolved fixed-point metadata; `signed = true` denotes two's complement. -/
structure FixedFormat where
  signed : Bool
  width : Nat
  binaryPoint : Nat
  deriving DecidableEq

def productFormat : FixedFormat := ⟨true, 8, 6⟩
def outputFormat : FixedFormat := ⟨true, 9, 6⟩

/-- Width, signedness, and scale of both represented arithmetic stages. -/
theorem fixed_formats :
    productFormat = ⟨true, 8, 6⟩ ∧ outputFormat = ⟨true, 9, 6⟩ ∧
    (2 : Nat) ^ productFormat.width = 256 ∧
    (2 : Nat) ^ outputFormat.width = 512 ∧
    (2 : Nat) ^ productFormat.binaryPoint = 64 ∧
    (2 : Nat) ^ outputFormat.binaryPoint = 64 := by decide

/-- Every unsigned eight-bit address is reached by a pair of input nibbles. -/
theorem packedAddress_surjective (address : Fin 256) :
    ∃ hi lo : Nibble, packedAddress hi lo = address := by
  have ha := address.isLt
  refine ⟨⟨address.val / 16, by omega⟩, ⟨address.val % 16, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [packedAddress]
  omega

theorem romRead_bounds (address : Fin 256) :
    -56 ≤ romRead address ∧ romRead address ≤ 64 := by
  obtain ⟨hi, lo, h⟩ := packedAddress_surjective address
  rw [← h]
  exact romProduct_bounds hi lo

def encode8 (value : Int) : Fin 256 :=
  ⟨(value % 256).toNat, by omega⟩

def decode8 (word : Fin 256) : Int :=
  if word.val < 128 then (word.val : Int) else (word.val : Int) - 256

theorem decode8_encode8 (value : Int) (lower : -128 ≤ value) (upper : value < 128) :
    decode8 (encode8 value) = value := by
  unfold decode8 encode8
  simp only
  split <;> omega

/-- Exact eight-bit storage corresponding to each literal ROM entry. -/
def romStored (address : Fin 256) : Fin 256 := encode8 (romRead address)

/-- No ROM table entry is rounded, truncated, or wrapped by its S8.6 storage. -/
theorem romStored_exact (address : Fin 256) :
    decode8 (romStored address) = romRead address := by
  have hb := romRead_bounds address
  exact decode8_encode8 _ (by omega) (by omega)

/-- The represented public words include explicit fixed metadata. -/
structure PackedComplex where
  realBits : Fin 512
  imagBits : Fin 512
  format : FixedFormat
  deriving DecidableEq

def packComplex (value : ComplexWord) : PackedComplex :=
  ⟨encode9 value.real, encode9 value.imag, outputFormat⟩

def decodePacked (value : PackedComplex) : ComplexWord :=
  ⟨decode9 value.realBits, decode9 value.imagBits⟩

theorem packComplex_metadata (value : ComplexWord) :
    (packComplex value).format = outputFormat := rfl

theorem packComplex_spec_exact (input : Sample) :
    decodePacked (packComplex (specValue input)) = specValue input := by
  change decodeOutput (encode9 (specValue input).real, encode9 (specValue input).imag) =
    specValue input
  simpa only [encodedOutput, circuitValue_eq_spec] using encodedOutput_exact input

end Casper.Cmult4bitBr
