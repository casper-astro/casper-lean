import CasperLean.Blocks.SoftwareRegisterConfig

/-!
# Software-register field bits, packing, decoding and exact numerics

Bits are stored least-significant first inside a field; the public field list
is the source mask's most-significant-field first order. `pack` recursively
concatenates fields. Its independent specification reverses and flattens the
field list. `unpack` consumes low chunks in reversed field order; its independent
specification uses each field's suffix-width offset in the original input.

All arithmetic here concerns exact stored field bits after type assertion or
resolved simulation conversion. The raw Simulink real-world converter's
rounding/saturation defaults are an external boundary; they are not invented.
-/

namespace Casper.SoftwareRegister

abbrev Bits := List Bool
abbrev Frame := List Bits

def zeroBits (n : Nat) : Bits := List.replicate n false

def zeroFrame (fs : List Field) : Frame := fs.map (fun f => zeroBits f.width)

/-- Exactly one correctly sized bit list for each public field. -/
def Shaped (fs : List Field) (frame : Frame) : Prop :=
  frame.map List.length = fs.map Field.width

@[simp] theorem shaped_nil : Shaped [] [] := rfl

@[simp] theorem shaped_cons (f : Field) (fs : List Field) (b : Bits) (bs : Frame) :
    Shaped (f :: fs) (b :: bs) ↔ b.length = f.width ∧ Shaped fs bs := by
  simp [Shaped]

@[simp] theorem zeroBits_length (n : Nat) : (zeroBits n).length = n := by
  simp [zeroBits]

theorem zeroFrame_shaped (fs : List Field) : Shaped fs (zeroFrame fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa [zeroFrame] using And.intro (zeroBits_length f.width) ih

theorem shaped_reverse (fs : List Field) (frame : Frame) (h : Shaped fs frame) :
    Shaped fs.reverse frame.reverse := by
  simpa [Shaped, List.map_reverse] using congrArg List.reverse h

theorem shaped_length (fs : List Field) (frame : Frame) (h : Shaped fs frame) :
    frame.length = fs.length := by
  have hh := congrArg List.length h
  simpa using hh

def pack : Frame → Bits
  | [] => []
  | b :: bs => pack bs ++ b

/-- Independent list-level packing: lowest field first, preserving each bit's order. -/
def packSpec (frame : Frame) : Bits := frame.reverse.flatten

theorem pack_spec (frame : Frame) : pack frame = packSpec frame := by
  induction frame with
  | nil => rfl
  | cons b bs ih =>
      simpa [pack, packSpec, List.reverse_cons, List.flatten_append] using
        congrArg (fun x => x ++ b) ih

theorem pack_append (a b : Frame) : pack (a ++ b) = pack b ++ pack a := by
  induction a with
  | nil => simp [pack]
  | cons x xs ih => simp [pack, ih, List.append_assoc]

theorem totalWidth_append (fs gs : List Field) :
    totalWidth (fs ++ gs) = totalWidth fs + totalWidth gs := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih, Nat.add_assoc]

theorem totalWidth_reverse (fs : List Field) : totalWidth fs.reverse = totalWidth fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp [List.reverse_cons, totalWidth_append, ih, Nat.add_comm]

theorem pack_length (fs : List Field) (frame : Frame) (h : Shaped fs frame) :
    (pack frame).length = totalWidth fs := by
  induction fs generalizing frame with
  | nil =>
      cases frame with
      | nil => rfl
      | cons b bs => simp [Shaped] at h
  | cons f fs ih =>
      cases frame with
      | nil => simp [Shaped] at h
      | cons b bs =>
          rcases (shaped_cons f fs b bs).mp h with ⟨hb, hbs⟩
          simp [pack, List.length_append, hb, ih bs hbs, Nat.add_comm]

/-- Consume fields listed from the lowest to the highest significance. -/
def consume : List Field → Bits → Frame
  | [], _ => []
  | f :: fs, bits => bits.take f.width :: consume fs (bits.drop f.width)

def unpack (fs : List Field) (bits : Bits) : Frame :=
  (consume fs.reverse bits).reverse

/-- Positional decoder, independent of the chunk-consuming executable decoder. -/
def unpackSpec : List Field → Bits → Frame
  | [], _ => []
  | f :: fs, bits => (bits.drop (totalWidth fs)).take f.width :: unpackSpec fs bits

theorem consume_append (fs gs : List Field) (bits : Bits) :
    consume (fs ++ gs) bits =
      consume fs bits ++ consume gs (bits.drop (totalWidth fs)) := by
  induction fs generalizing bits with
  | nil => simp [consume]
  | cons f fs ih =>
      simp [consume, ih, List.drop_drop]

theorem unpack_spec (fs : List Field) (bits : Bits) : unpack fs bits = unpackSpec fs bits := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simpa [unpack, List.reverse_cons, consume_append, consume,
        totalWidth_reverse, unpackSpec] using
        congrArg (fun x => (bits.drop (totalWidth fs)).take f.width :: x) ih

theorem unpack_length (fs : List Field) (bits : Bits) :
    (unpack fs bits).length = fs.length := by
  rw [unpack_spec]
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [unpackSpec, ih]

theorem consume_shaped (fs : List Field) (bits : Bits)
    (h : totalWidth fs ≤ bits.length) : Shaped fs (consume fs bits) := by
  induction fs generalizing bits with
  | nil => rfl
  | cons f fs ih =>
      have hhead : f.width ≤ bits.length := by
        rw [totalWidth_cons] at h
        omega
      have htail : totalWidth fs ≤ (bits.drop f.width).length := by
        simp only [List.length_drop]
        rw [totalWidth_cons] at h
        omega
      apply (shaped_cons f fs _ _).mpr
      exact ⟨by simp [List.length_take, Nat.min_eq_left hhead], ih _ htail⟩

theorem unpack_shaped (fs : List Field) (bits : Bits)
    (h : totalWidth fs ≤ bits.length) : Shaped fs (unpack fs bits) := by
  have hr : totalWidth fs.reverse ≤ bits.length := by simpa [totalWidth_reverse] using h
  have hs := consume_shaped fs.reverse bits hr
  simpa [unpack] using shaped_reverse fs.reverse (consume fs.reverse bits) hs

theorem bits_take_left (a b : Bits) : (a ++ b).take a.length = a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem bits_drop_left (a b : Bits) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem consume_flatten_append (fs : List Field) (frame : Frame) (tail : Bits)
    (h : Shaped fs frame) : consume fs (frame.flatten ++ tail) = frame := by
  induction fs generalizing frame with
  | nil =>
      cases frame with
      | nil => rfl
      | cons b bs => simp [Shaped] at h
  | cons f fs ih =>
      cases frame with
      | nil => simp [Shaped] at h
      | cons b bs =>
          rcases (shaped_cons f fs b bs).mp h with ⟨hb, hbs⟩
          simp only [List.flatten_cons, List.append_assoc, consume]
          rw [← hb, bits_take_left, bits_drop_left]
          exact congrArg (List.cons b) (ih bs hbs)

/-- All allocated bits are recovered; arbitrary higher unused bits are ignored. -/
theorem unpack_pack_append (fs : List Field) (frame : Frame) (tail : Bits)
    (h : Shaped fs frame) : unpack fs (pack frame ++ tail) = frame := by
  rw [pack_spec]
  unfold packSpec unpack
  rw [consume_flatten_append fs.reverse frame.reverse tail (shaped_reverse fs frame h)]
  exact List.reverse_reverse frame

theorem unpack_pack (fs : List Field) (frame : Frame) (h : Shaped fs frame) :
    unpack fs (pack frame) = frame := by
  simpa using unpack_pack_append fs frame [] h

/-- Fixed-width gateway cast: retain low 32 bits and fill missing high bits with zero. -/
def pad32 (bits : Bits) : Bits := (bits ++ List.replicate 32 false).take 32

theorem pad32_length (bits : Bits) : (pad32 bits).length = 32 := by
  unfold pad32
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

theorem pad32_no_truncation (bits : Bits) (h : bits.length ≤ 32) :
    pad32 bits = bits ++ zeroBits (32 - bits.length) := by
  have hsub : 32 - bits.length ≤ 32 := by omega
  simp only [pad32, List.take_append, List.take_of_length_le h,
    List.take_replicate, Nat.min_eq_left hsub, zeroBits]

theorem unpack_pad32_pack (fs : List Field) (frame : Frame)
    (h : Shaped fs frame) (hw : totalWidth fs ≤ 32) :
    unpack fs (pad32 (pack frame)) = frame := by
  have hp : (pack frame).length ≤ 32 := by rw [pack_length fs frame h]; exact hw
  rw [pad32_no_truncation (pack frame) hp]
  exact unpack_pack_append fs frame _ h

theorem padded_pack_shape (fs : List Field) (frame : Frame)
    (h : Shaped fs frame) (hw : totalWidth fs ≤ 32) :
    Shaped fs (unpack fs (pad32 (pack frame))) := by
  rw [unpack_pad32_pack fs frame h hw]
  exact h

/-- Decode a single stored bit as a natural. -/
def bitValue (b : Bool) : Nat := if b then 1 else 0

/-- Executable low-bit Horner evaluation. -/
def unsigned : Bits → Nat
  | [] => 0
  | b :: bs => bitValue b + 2 * unsigned bs

/-- Independent positional sum: the weight doubles at every bit position. -/
def weighted : Nat → Bits → Nat
  | _, [] => 0
  | weight, b :: bs => weight * bitValue b + weighted (2 * weight) bs

def unsignedSpec (bits : Bits) : Nat := weighted 1 bits

theorem weighted_value (weight : Nat) (bits : Bits) :
    weighted weight bits = weight * unsigned bits := by
  induction bits generalizing weight with
  | nil => simp [weighted, unsigned]
  | cons b bs ih =>
      simp [weighted, unsigned, ih, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]

theorem unsigned_spec (bits : Bits) : unsigned bits = unsignedSpec bits := by
  simp [unsignedSpec, weighted_value]

theorem unsigned_bound (bits : Bits) : unsigned bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [unsigned]
  | cons b bs ih =>
      cases b <;> simp [unsigned, bitValue, Nat.pow_succ] <;> omega

theorem unsigned_append (a b : Bits) :
    unsigned (a ++ b) = unsigned a + 2 ^ a.length * unsigned b := by
  induction a with
  | nil => simp [unsigned]
  | cons x xs ih =>
      simp [unsigned, ih, Nat.pow_succ, Nat.mul_add, Nat.add_assoc,
        Nat.mul_assoc, Nat.mul_comm]

theorem unsigned_zeroBits (n : Nat) : unsigned (zeroBits n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [zeroBits] at ih
      simp [zeroBits, List.replicate_succ, unsigned, bitValue, ih]

theorem pad32_exact_unsigned (bits : Bits) (h : bits.length ≤ 32) :
    unsigned (pad32 bits) = unsigned bits := by
  rw [pad32_no_truncation bits h, unsigned_append, unsigned_zeroBits]
  simp

theorem packed_numerical_correct (frame : Frame) :
    unsigned (pack frame) = unsignedSpec (packSpec frame) := by
  rw [pack_spec, unsigned_spec]

/-- Each high field is shifted above exactly all lower fields. -/
theorem packed_field_recurrence (b : Bits) (bs : Frame) :
    unsigned (pack (b :: bs)) =
      unsigned (pack bs) + 2 ^ (pack bs).length * unsigned b := by
  exact unsigned_append (pack bs) b

theorem gateway_word_bound (frame : Frame) : unsigned (pad32 (pack frame)) < 2 ^ 32 := by
  have h := unsigned_bound (pad32 (pack frame))
  simpa only [pad32_length] using h

/-- Signed interpretation subtracts the sign bit's full-width modulus. -/
def signed (bits : Bits) : Int :=
  (unsigned bits : Int) - if bits.reverse.headD false then (2 ^ bits.length : Nat) else 0

/-- A sign bit contributes minus its positional weight, with all lower bits positive. -/
theorem signed_msb (low : Bits) (sign : Bool) :
    signed (low ++ [sign]) =
      if sign then (unsigned low : Int) - (2 ^ low.length : Nat)
      else (unsigned low : Int) := by
  cases sign <;>
    simp [signed, unsigned_append, unsigned, bitValue, List.reverse_append,
      Nat.pow_succ, Int.natCast_add, Int.natCast_mul] <;> omega

/-- Exact dyadic value: coefficient times 2 raised to the (possibly negative) exponent. -/
structure Dyadic where
  coefficient : Int
  exponent : Int
  deriving DecidableEq

/-- Binary points are preserved as integer exponents; negative binary points are legal. -/
def decodeField (f : Field) (bits : Bits) : Dyadic :=
  ⟨if f.arith = .signed then signed bits else (unsigned bits : Int), -f.binPoint⟩

theorem unsigned_field_exact (f : Field) (bits : Bits) (h : f.arith ≠ .signed) :
    decodeField f bits = ⟨(unsignedSpec bits : Int), -f.binPoint⟩ := by
  simp [decodeField, h, ← unsigned_spec]

theorem signed_field_exact (f : Field) (low : Bits) (sign : Bool)
    (h : f.arith = .signed) :
    decodeField f (low ++ [sign]) =
      ⟨if sign then (unsigned low : Int) - (2 ^ low.length : Nat)
        else (unsigned low : Int), -f.binPoint⟩ := by
  simp [decodeField, h, signed_msb]

/-- An explicit exact fraction, including negative binary points. -/
def Dyadic.fraction (d : Dyadic) : Int × Nat :=
  if 0 ≤ d.exponent then
    (d.coefficient * (2 ^ d.exponent.toNat : Nat), 1)
  else (d.coefficient, 2 ^ (-d.exponent).toNat)

theorem dyadic_denominator_positive (d : Dyadic) : 0 < d.fraction.2 := by
  unfold Dyadic.fraction
  split
  · change 0 < (1 : Nat)
    decide
  · exact Nat.pow_pos (by decide)

theorem signed_negative_one_witness : signed (List.replicate 8 true) = -1 := by decide

theorem signed_unsigned_distinction :
    signed (List.replicate 7 false ++ [true]) = -128 ∧
    unsigned (List.replicate 7 false ++ [true]) = 128 := by decide

theorem boolean_values (name : String) :
    decodeField ⟨name, 1, 0, .boolean⟩ [false] = ⟨0, 0⟩ ∧
    decodeField ⟨name, 1, 0, .boolean⟩ [true] = ⟨1, 0⟩ := by
  simp [decodeField, unsigned, bitValue]

end Casper.SoftwareRegister
