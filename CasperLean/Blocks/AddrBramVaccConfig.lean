import Std

/-!
Resolved configuration and fixed-point conversion for the exact catalog entry
`casper_library_accumulators/addr_bram_vacc`.  This is an integer elaboration
model. The parent validates before checking its cache.
-/

namespace Casper.AddrBramVacc

inductive Arithmetic where
  | signed
  | unsigned
  deriving DecidableEq, Repr

structure Parameters where
  vectorLength : Int
  bitWidth : Int
  binaryPoint : Int
  arithmetic : Arithmetic
  deriving DecidableEq, Repr

def libraryDefaults : Parameters := ⟨16, 32, 0, .signed⟩

/-- The initializer contains `defaults = {}`; numeric values come from the mask. -/
def initializerFallbacks : List (String × Int) := []

/-- The serialized child guard is weaker than the fixed parent guard. -/
def childRejects (p : Parameters) : Prop := p.vectorLength - 4 ≤ 2

instance (p : Parameters) : Decidable (childRejects p) :=
  inferInstanceAs (Decidable (p.vectorLength - 4 ≤ 2))

def Supported (p : Parameters) : Prop :=
  8 ≤ p.vectorLength ∧ 1 ≤ p.bitWidth ∧ p.bitWidth ≤ 4096 ∧
  0 ≤ p.binaryPoint ∧ p.binaryPoint ≤ p.bitWidth

instance (p : Parameters) : Decidable (Supported p) := by unfold Supported; infer_instance

structure Configuration where
  span : Nat
  width : Nat
  binaryPoint : Int
  arithmetic : Arithmetic
  deriving DecidableEq, Repr

def resolve (p : Parameters) : Option Configuration :=
  if Supported p then some ⟨p.vectorLength.toNat, p.bitWidth.toNat,
    p.binaryPoint, p.arithmetic⟩ else none

def Legal (c : Configuration) : Prop :=
  8 ≤ c.span ∧ 1 ≤ c.width ∧ c.width ≤ 4096 ∧
  0 ≤ c.binaryPoint ∧ c.binaryPoint ≤ c.width

theorem Legal.ring (h : Legal c) : 7 ≤ c.span := by have := h.1; omega

theorem supported_partition (p : Parameters) :
    Supported p ↔ ¬childRejects p ∧ 2 ≤ p.vectorLength - 6 ∧
      1 ≤ p.bitWidth ∧ p.bitWidth ≤ 4096 ∧ 0 ≤ p.binaryPoint ∧ p.binaryPoint ≤ p.bitWidth := by
  unfold Supported childRejects
  omega

theorem resolve_success_iff (p : Parameters) :
    (∃ c, resolve p = some c) ↔ Supported p := by
  by_cases h : Supported p <;> simp [resolve, h]

theorem resolve_legal (p : Parameters) (c : Configuration) (h : resolve p = some c) :
    Legal c := by
  unfold resolve at h
  split at h
  next hp =>
    cases h
    simp only [Legal]
    unfold Supported at hp
    omega
  next => simp at h

theorem every_legal_configuration (c : Configuration) (h : Legal c) :
    resolve ⟨(c.span : Int), (c.width : Int), c.binaryPoint, c.arithmetic⟩ = some c := by
  rcases c with ⟨n, w, b, a⟩
  simp only [Legal] at h
  have hs : Supported ⟨(n : Int), (w : Int), b, a⟩ := by
    simp only [Supported]
    omega
  simp [resolve, hs]

theorem resolve_bounds (p : Parameters) :
    resolve p = none ↔ p.vectorLength < 8 ∨ p.bitWidth < 1 ∨ 4096 < p.bitWidth ∨
      p.binaryPoint < 0 ∨ p.bitWidth < p.binaryPoint := by
  unfold resolve
  split <;> rename_i h <;> unfold Supported at h <;> simp <;> omega

theorem no_empty_singleton_or_negative_span (p : Parameters) (h : p.vectorLength ≤ 1) :
    resolve p = none := (resolve_bounds p).mpr (.inl (by omega))

theorem defaults_supported : Supported libraryDefaults := by decide

theorem exact_defaults :
    libraryDefaults = ⟨16, 32, 0, .signed⟩ ∧ initializerFallbacks = [] := by decide

theorem minimum_configuration (a : Arithmetic) :
    resolve ⟨8, 1, 0, a⟩ = some ⟨8, 1, 0, a⟩ ∧
    resolve ⟨8, 4096, 4096, a⟩ = some ⟨8, 4096, 4096, a⟩ := by
  simp [resolve, Supported]

/-- Exact conversion from an inherited input binary point into output integer units.
The integer input code has already been decoded according to its own signedness. -/
def quantize (inputPoint outputPoint value : Int) : Int :=
  if inputPoint > outputPoint then
    value / (2 ^ (inputPoint - outputPoint).toNat : Int)
  else value * (2 ^ (outputPoint - inputPoint).toNat : Int)

theorem quantize_same_point (b x : Int) : quantize b b x = x := by
  simp [quantize]

theorem quantize_finer (bi bo x : Int) (h : bo < bi) :
    quantize bi bo x = x / (2 ^ (bi - bo).toNat : Int) := by
  simp [quantize, h]

theorem quantize_coarser (bi bo x : Int) (h : bi ≤ bo) :
    quantize bi bo x = x * (2 ^ (bo - bi).toNat : Int) := by
  simp [quantize, show ¬bi > bo by omega]

/-- A precise integer-unit truncation error, including negative inputs. -/
theorem quantize_error (bi bo x : Int) (h : bo < bi) :
    let d : Int := 2 ^ (bi - bo).toNat
    x = quantize bi bo x * d + x % d ∧ 0 ≤ x % d ∧ x % d < d := by
  dsimp
  have hd : (0 : Int) < 2 ^ (bi - bo).toNat := Int.pow_pos (by decide)
  rw [quantize_finer bi bo x h]
  constructor
  · simpa [Int.mul_comm] using (Int.mul_ediv_add_emod x (2 ^ (bi - bo).toNat)).symm
  constructor
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hd

/-- Source-order adder conversion: feedback is already expressed at output binary point. -/
def adderUnits (inputPoint outputPoint value feedback : Int) : Int :=
  if inputPoint > outputPoint then
    (value + feedback * (2 ^ (inputPoint - outputPoint).toNat : Int)) /
      (2 ^ (inputPoint - outputPoint).toNat : Int)
  else value * (2 ^ (outputPoint - inputPoint).toNat : Int) + feedback

/-- Integer feedback commutes with truncation, including for negative input codes. -/
theorem adderUnits_eq_quantize_add (bi bo x feedback : Int) :
    adderUnits bi bo x feedback = quantize bi bo x + feedback := by
  by_cases h : bi > bo
  · have hd : (2 ^ (bi - bo).toNat : Int) ≠ 0 :=
      Int.ne_of_gt (Int.pow_pos (by decide))
    simp only [adderUnits, quantize, h, ↓reduceIte]
    exact Int.add_mul_ediv_right x feedback hd
  · simp [adderUnits, quantize, h]

/-- Signed/unsigned output decoding; the raw code is identical in both modes. -/
def decode (a : Arithmetic) (width : Nat) (code : Int) : Int :=
  match a with
  | .unsigned => code
  | .signed => if code < (2 ^ (width - 1) : Int) then code else code - 2 ^ width

theorem decode_unsigned (w : Nat) (v : Int) : decode .unsigned w v = v := rfl

theorem sign_boundary_witness :
    decode .signed 4 15 = -1 ∧ decode .unsigned 4 15 = 15 ∧
    quantize 1 0 (-1) = -1 := by decide

end Casper.AddrBramVacc
