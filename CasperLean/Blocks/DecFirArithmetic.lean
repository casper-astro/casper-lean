import CasperLean.Blocks.DecFirConfiguration
import CasperLean.Blocks.FirDblTapArithmeticBounds

/-!
Exact resolved arithmetic. The accepted integer primitives are reused with
their proved direct specifications and headroom bounds. Unset vendor choices
are explicit data, never assumptions that a child returns the desired result.
-/
namespace Casper.DecFir

abbrev Word := Casper.FirDblTap.Word
abbrev Format := Casper.FirDblTap.Format
abbrev Precision := Casper.FirDblTap.Precision
abbrev Quant := Casper.FirDblTap.Quant
abbrev Overflow := Casper.FirDblTap.Overflow

inductive Side | real | imag
  deriving DecidableEq, Repr

def Quantization.toQuant : Quantization → Quant
  | .truncate => .truncate
  | .tiesAway => .roundInf
  | .tiesEven => .roundEven

/-- Fields omitted by the CASPER initializer are resolved explicitly. The
source-written user formats of tap adders and multipliers are retained. -/
inductive ArithmeticMode
  | full | user (quant : Quant) (overflow : Overflow)
  deriving DecidableEq, Repr

structure ArithmeticResolution where
  coefficientQuant : Quant := .truncate
  preSubtract : Nat → Nat → Side → Bool := fun _ _ _ => false
  preMode : Nat → Nat → Side → ArithmeticMode := fun _ _ _ => .full
  productMode : Nat → Nat → Side → ArithmeticMode := fun _ _ _ => .full
  productSigned : Nat → Nat → Side → Bool := fun _ _ _ => true
  treeSubtract : Bool := false
  treePrecision : Precision := .full
  shiftPrecision : Precision := .full
  outputOverflow : Overflow := .wrap

/-- Admissibility of resolved decimal literals on the source-used coefficient
prefix. Folded construction does not serialize or use the discarded half. -/
def ArithmeticResolution.WellFormed (_r : ArithmeticResolution) (c : Config) : Prop :=
  c.columns * c.lanes ≤ c.coeffs.length ∧
    ∀ factor ∈ c.coeffs, 0 < factor.den

/-- The stored stock adder has Addition/Full. Other arithmetic choices are
explicit model parameters, not assertions about the stock saved settings. -/
def ArithmeticResolution.StockTree (r : ArithmeticResolution) : Prop :=
  r.treeSubtract = false ∧ r.treePrecision = .full

theorem default_arithmetic_wellformed (c : Config) (h : c.Valid) :
    ({} : ArithmeticResolution).WellFormed c ∧ ({} : ArithmeticResolution).StockTree := by
  have hcols : c.columns ≤ c.originalColumns := by
    cases hf : c.folded <;> simp [Config.originalColumns, hf] <;> omega
  have htotal := Nat.mul_le_mul_left c.lanes hcols
  rw [← h.2.2.2.2.1] at htotal
  refine ⟨⟨?_, h.2.2.2.2.2.1⟩, ⟨rfl, rfl⟩⟩
  simpa [Nat.mul_comm] using htotal

def prePrecision (r : ArithmeticResolution) (col lane : Nat) (side : Side) : Precision :=
  match r.preMode col lane side with
  | .full => .full
  | .user q o => .user ⟨18, true, 16⟩ q o

def productPrecision (r : ArithmeticResolution) (col lane : Nat) (side : Side) : Precision :=
  match r.productMode col lane side with
  | .full => .full
  | .user q o => .user ⟨18, r.productSigned col lane side, 17⟩ q o

/-- Zero-based lane order is reversed within each coefficient column. -/
def coefficientIndex (c : Config) (col lane : Nat) : Nat :=
  col * c.lanes + (c.lanes - 1 - lane)

def coefficientFactor (c : Config) (col lane : Nat) : Casper.FirDblTap.Factor :=
  let value := (c.coeffs[coefficientIndex c col lane]?).getD ⟨0, 1⟩
  ⟨value.num, value.den⟩

def selectedCoefficient (c : Config) (col lane : Nat) : DecimalCoeff :=
  (c.coeffs[coefficientIndex c col lane]?).getD ⟨0, 1⟩

/-- A second serialization happens at the column-to-tap boundary. -/
def tapLiteral (c : Config) (col lane : Nat) : Literal :=
  serialize c.coeffKind (readLiteral (serialize c.coeffKind (selectedCoefficient c col lane)))

def resolvedFactor (c : Config) (col lane : Nat) : Casper.FirDblTap.Factor :=
  let value := readLiteral (tapLiteral c col lane)
  ⟨value.num, value.den⟩

def coefficientWord (c : Config) (r : ArithmeticResolution) (col lane : Nat) : Word :=
  let q := if wideFactor c.coeffKind (selectedCoefficient c col lane) then
    Casper.FirDblTap.Quant.roundInf else r.coefficientQuant
  Casper.FirDblTap.coefficient ⟨c.coeffWidth, true, c.coeffBP⟩
    q .saturate (resolvedFactor c col lane)

theorem raw_factor_transport (c : Config) (col lane : Nat)
    (h : c.coeffKind = "int64" ∨ c.coeffKind = "uint64" →
      (selectedCoefficient c col lane).den = 1) :
    resolvedFactor c col lane = coefficientFactor c col lane ∧
      tapLiteral c col lane = serialize c.coeffKind (selectedCoefficient c col lane) := by
  simp only [resolvedFactor, tapLiteral, literal_roundtrip _ _ h]
  exact ⟨rfl,trivial⟩

theorem signed_words_reconstruct (n : Int) (lo : -2^63 ≤ n) (hi : n < 2^64) :
    Casper.FirDblTap.joinSigned ((n / 2^32) % 2^33) (n % 2^32) = n :=
  Casper.FirDblTap.split_exact n lo hi

def outputFormat (c : Config) : Format := ⟨c.outWidth, true, c.outBP⟩

/-- Full precision is the vendor Shift of the accepted `Netlist.shift`
primitive: the bits move `lshift` places within the input format, and bits
shifted out of the top are lost. A resolved user format instead converts the
exactly scaled code with its selected quantization and overflow. -/
def shiftValue (c : Config) (r : ArithmeticResolution) (x : Word) : Word :=
  match r.shiftPrecision with
  | .full => ⟨x.format, x.bits * 2 ^ c.lshift % 2 ^ x.format.width⟩
  | .user f q o => Casper.FirDblTap.emitArithmetic
      ⟨x.format.width + c.lshift + 1, x.format.signed, x.format.bp⟩
      (.user f q o) (Casper.FirDblTap.decode x * Casper.FirDblTap.pow2 c.lshift)

/-- Independent statement: full precision is a bitwise left shift truncated
to the input width; user precision requantizes the scaled decoded value. -/
def shiftSpec (c : Config) (r : ArithmeticResolution) (x : Word) : Word :=
  match r.shiftPrecision with
  | .full => ⟨x.format, (x.bits <<< c.lshift) % 2 ^ x.format.width⟩
  | .user f q o => Casper.FirDblTap.encode f o
      (Casper.FirDblTap.requant q x.format.bp f.bp
        (Casper.FirDblTap.decode x * Casper.FirDblTap.pow2 c.lshift))

def convertValue (c : Config) (r : ArithmeticResolution) (x : Word) : Word :=
  Casper.FirDblTap.encode (outputFormat c) r.outputOverflow
    (Casper.FirDblTap.requant c.quantization.toQuant x.format.bp c.outBP
      (Casper.FirDblTap.decode x))

def finalValue (c : Config) (r : ArithmeticResolution) (x : Word) : Word :=
  convertValue c r (shiftValue c r x)

/-- ri_to_c reinterprets the components as unsigned and concatenates real high. -/
def packValue (c : Config) (real imag : Word) : Word :=
  ⟨⟨2 * c.outWidth, false, 0⟩,
    (real.bits % 2 ^ c.outWidth) * 2 ^ c.outWidth + imag.bits % 2 ^ c.outWidth⟩

theorem shift_arithmetic_contract (c : Config) (r : ArithmeticResolution) (x : Word) :
    shiftValue c r x = shiftSpec c r x := by
  cases h : r.shiftPrecision <;> simp [shiftValue, shiftSpec, h,
    Casper.FirDblTap.emitArithmetic, Nat.shiftLeft_eq]

theorem coefficient_transport_contract (c : Config) (r : ArithmeticResolution) (col lane : Nat)
    (h : c.coeffKind = "int64" ∨ c.coeffKind = "uint64" →
      (selectedCoefficient c col lane).den = 1) :
    let x := (c.coeffs[col * c.lanes + (c.lanes - 1 - lane)]?).getD ⟨0, 1⟩
    let f : Format := ⟨c.coeffWidth, true, c.coeffBP⟩
    let q := if wideFactor c.coeffKind x then Casper.FirDblTap.Quant.roundInf else r.coefficientQuant
    coefficientWord c r col lane = Casper.FirDblTap.coefficient f q .saturate ⟨x.num, x.den⟩ ∧
    Casper.FirDblTap.decode (coefficientWord c r col lane) =
      Casper.FirDblTap.wrap f (Casper.FirDblTap.fit f .saturate
        (Casper.FirDblTap.factorCode f q ⟨x.num, x.den⟩)) := by
  unfold coefficientWord
  rw [(raw_factor_transport c col lane h).1]
  exact ⟨rfl, Casper.FirDblTap.coefficient_decode _ _ _ _⟩

theorem arithmetic_controls (r : ArithmeticResolution) (i j : Nat) (s : Side) :
    prePrecision r i j s = (match r.preMode i j s with
      | .full => .full | .user q o => .user ⟨18, true, 16⟩ q o) ∧
    productPrecision r i j s = (match r.productMode i j s with
      | .full => .full | .user q o => .user ⟨18, r.productSigned i j s, 17⟩ q o) ∧
    Quantization.truncate.toQuant = .truncate ∧ Quantization.tiesAway.toQuant = .roundInf ∧
    Quantization.tiesEven.toQuant = .roundEven := by
  cases h : r.preMode i j s <;> cases g : r.productMode i j s <;>
    simp [prePrecision, productPrecision, h, g, Quantization.toQuant]

theorem conversion_numerical_contract (c : Config) (r : ArithmeticResolution) (x : Word) :
    (convertValue c r x).format = outputFormat c ∧
    (convertValue c r x).bits < 2 ^ c.outWidth ∧
    Casper.FirDblTap.decode (convertValue c r x) =
      Casper.FirDblTap.wrap (outputFormat c)
        (Casper.FirDblTap.fit (outputFormat c) r.outputOverflow
          (Casper.FirDblTap.requant c.quantization.toQuant x.format.bp c.outBP
            (Casper.FirDblTap.decode x))) := by
  exact ⟨rfl, Casper.FirDblTap.encode_canonical _ _ _,
    Casper.FirDblTap.decode_encode _ _ _⟩

theorem pack_format (c : Config) (real imag : Word) :
    (packValue c real imag).format = ⟨2 * c.outWidth, false, 0⟩ := rfl

theorem pack_components (c : Config) (real imag : Word) :
    (packValue c real imag).bits / 2 ^ c.outWidth = real.bits % 2 ^ c.outWidth ∧
    (packValue c real imag).bits % 2 ^ c.outWidth = imag.bits % 2 ^ c.outWidth := by
  have hp : 0 < 2 ^ c.outWidth := Nat.two_pow_pos c.outWidth
  have hi := Nat.mod_lt imag.bits hp
  constructor
  · change (real.bits % 2 ^ c.outWidth * 2 ^ c.outWidth +
      imag.bits % 2 ^ c.outWidth) / 2 ^ c.outWidth = real.bits % 2 ^ c.outWidth
    rw [Nat.add_comm, Nat.mul_comm (real.bits % 2 ^ c.outWidth) (2 ^ c.outWidth),
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]
  · simp [packValue, Nat.add_mod]

theorem pack_canonical (c : Config) (real imag : Word) :
    (packValue c real imag).bits < 2 ^ (2 * c.outWidth) := by
  have hp : 0 < 2 ^ c.outWidth := Nat.two_pow_pos c.outWidth
  have hr := Nat.mod_lt real.bits hp
  have hi := Nat.mod_lt imag.bits hp
  have bound := Nat.mul_le_mul_right (2 ^ c.outWidth) (Nat.succ_le_of_lt hr)
  calc
    (packValue c real imag).bits <
        real.bits % 2 ^ c.outWidth * 2 ^ c.outWidth + 2 ^ c.outWidth :=
      Nat.add_lt_add_left hi _
    _ = (real.bits % 2 ^ c.outWidth + 1) * 2 ^ c.outWidth := by
      simp [Nat.add_mul]
    _ ≤ 2 ^ c.outWidth * 2 ^ c.outWidth := bound
    _ = 2 ^ (2 * c.outWidth) := by
      rw [show 2 * c.outWidth = c.outWidth + c.outWidth by omega, Nat.pow_add]

/-- The conservative represented full multiplier has proved headroom for
every signed or unsigned input, including zero-width words. -/
theorem full_multiplication_exact (x y : Word) :
    Casper.FirDblTap.decode (Casper.FirDblTap.mulValue .full x y) =
      Casper.FirDblTap.decode x * Casper.FirDblTap.decode y :=
  Casper.FirDblTap.mulValue_full_exact x y

theorem full_addition_exact (sub : Bool) (x y : Word) :
    Casper.FirDblTap.decode (Casper.FirDblTap.addValue sub .full x y) =
      (if sub then
        Casper.FirDblTap.alignedCode x (max x.format.bp y.format.bp) -
        Casper.FirDblTap.alignedCode y (max x.format.bp y.format.bp)
      else
        Casper.FirDblTap.alignedCode x (max x.format.bp y.format.bp) +
        Casper.FirDblTap.alignedCode y (max x.format.bp y.format.bp)) :=
  Casper.FirDblTap.addValue_full_exact sub x y

end Casper.DecFir
