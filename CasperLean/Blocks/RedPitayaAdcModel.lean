import Std

/-!
Resolved numerical interface of xps_library/ADCs/red_pitaya_adc.
The public popup contains exactly 10 and 14. The separate HDL 16-bit branch
is recorded as an extension boundary, not silently made a catalog option.
-/
namespace Casper.RedPitayaAdc

inductive Width where
  | bits10
  | bits14
  deriving DecidableEq

def width : Width → Nat
  | .bits10 => 10
  | .bits14 => 14

def half (w : Width) : Nat := 2 ^ (width w - 1)
def modulus (w : Width) : Nat := 2 ^ width w
abbrev Word (w : Width) := Fin (modulus w)

structure Channels (α : Type) where
  i : α
  q : α
  deriving DecidableEq

/-- This recognizes resolved popup choices; it is not a MATLAB validation rule. -/
def resolveWidth (n : Int) : Option Width :=
  if n = 10 then some .bits10 else if n = 14 then some .bits14 else none

theorem configuration_coverage (n : Int) :
    (resolveWidth n = some .bits10 ↔ n = 10) ∧
    (resolveWidth n = some .bits14 ↔ n = 14) ∧
    (resolveWidth n = none ↔ n ≠ 10 ∧ n ≠ 14) := by
  by_cases h10 : n = 10
  · subst n; decide
  · by_cases h14 : n = 14
    · subst n; decide
    · simp [resolveWidth, h10, h14]

theorem configuration_partition (w : Width) : width w = 10 ∨ width w = 14 := by
  cases w <;> simp [width]

theorem width_positive (w : Width) : 0 < width w := by cases w <;> decide
theorem half_positive (w : Width) : 0 < half w := by cases w <;> decide
theorem modulus_twice_half (w : Width) : modulus w = 2 * half w := by
  cases w <;> decide
theorem modulus_le_lane (w : Width) : modulus w ≤ 65536 := by cases w <;> decide
theorem mask_default : resolveWidth 14 = some .bits14 := by decide
theorem hdl_default_differs : resolveWidth 10 = some .bits10 ∧ width Width.bits14 ≠ 10 := by
  decide
theorem hdl_extension_not_popup : resolveWidth 16 = none := by decide
theorem negative_width_unresolved (n : Int) (h : n < 0) : resolveWidth n = none := by
  have hn10 : n ≠ 10 := by omega
  have hn14 : n ≠ 14 := by omega
  simp [resolveWidth, hn10, hn14]

/-- Arithmetic interpretation of the HDL sign-bit concatenation and lower-bit NOT. -/
def convertedBits (w : Width) (x : Word w) : Nat :=
  if x.val < half w then half w - 1 - x.val
  else half w + (half w - 1 - (x.val - half w))

theorem convertedBits_lt (w : Width) (x : Word w) : convertedBits w x < modulus w := by
  have hx := x.isLt
  have hp := half_positive w
  have hm := modulus_twice_half w
  unfold convertedBits
  split <;> omega

def convert (w : Width) (x : Word w) : Word w :=
  ⟨convertedBits w x, convertedBits_lt w x⟩

def signed (w : Width) (x : Word w) : Int :=
  if x.val < half w then (x.val : Int) else (x.val : Int) - (modulus w : Int)

/-- Independent mathematical contract. No reference to convert or convertedBits. -/
def numericalSpec (w : Width) (x : Word w) : Int := (half w : Int) - 1 - (x.val : Int)

theorem convertedBits_sign (w : Width) (x : Word w) :
    convertedBits w x < half w ↔ x.val < half w := by
  have hx := x.isLt
  have hp := half_positive w
  have hm := modulus_twice_half w
  unfold convertedBits
  split <;> omega

theorem conversion_exact (w : Width) (x : Word w) :
    signed w (convert w x) = numericalSpec w x := by
  have hx := x.isLt
  have hp := half_positive w
  have hm := modulus_twice_half w
  have hs := convertedBits_sign w x
  unfold signed convert numericalSpec
  simp only
  by_cases h : x.val < half w
  · have hc : convertedBits w x < half w := hs.mpr h
    simp only [hc, if_pos]
    unfold convertedBits
    rw [if_pos h]
    omega
  · have hc : ¬ convertedBits w x < half w := fun hc => h (hs.mp hc)
    simp only [hc, if_false]
    unfold convertedBits
    rw [if_neg h]
    omega

theorem conversion_range (w : Width) (x : Word w) :
    -(half w : Int) ≤ signed w (convert w x) ∧
    signed w (convert w x) < (half w : Int) := by
  rw [conversion_exact]
  have hx := x.isLt
  have hp := half_positive w
  have hm := modulus_twice_half w
  unfold numericalSpec
  omega

theorem conversion_injective (w : Width) (x y : Word w)
    (h : convert w x = convert w y) : x = y := by
  have hi := congrArg (signed w) h
  rw [conversion_exact, conversion_exact] at hi
  unfold numericalSpec at hi
  apply Fin.ext
  omega

theorem conversion_involutive (w : Width) (x : Word w) : convert w (convert w x) = x := by
  have hx := x.isLt
  have hp := half_positive w
  have hm := modulus_twice_half w
  have hs := convertedBits_sign w x
  apply Fin.ext
  change convertedBits w (convert w x) = x.val
  by_cases h : x.val < half w
  · have hc : half w - 1 - x.val < half w := by omega
    simp only [convertedBits, convert, h, hc, ↓reduceIte]
    omega
  · have hc : ¬ half w + (half w - 1 - (x.val - half w)) < half w := by omega
    simp only [convertedBits, convert, h, hc, ↓reduceIte]
    omega

def convertChannels (w : Width) (x : Channels (Word w)) : Channels (Word w) :=
  ⟨convert w x.i, convert w x.q⟩

theorem channels_numerical (w : Width) (x : Channels (Word w)) :
    signed w (convertChannels w x).i = (half w : Int) - 1 - (x.i.val : Int) ∧
    signed w (convertChannels w x).q = (half w : Int) - 1 - (x.q.val : Int) := by
  exact ⟨conversion_exact w x.i, conversion_exact w x.q⟩

/-- Both narrow words are zero-padded into 16-bit lanes; Q occupies the high lane. -/
def pack (w : Width) (x : Channels (Word w)) : Nat := x.q.val * 65536 + x.i.val

def unpackI (n : Nat) : Nat := n % 65536
def unpackQ (n : Nat) : Nat := n / 65536

theorem packing_exact (w : Width) (x : Channels (Word w)) :
    unpackI (pack w x) = x.i.val ∧ unpackQ (pack w x) = x.q.val := by
  have hi : x.i.val < 65536 := Nat.lt_of_lt_of_le x.i.isLt (modulus_le_lane w)
  simp [unpackI, unpackQ, pack, Nat.add_mod, Nat.mod_eq_of_lt hi,
    Nat.add_div, Nat.div_eq_of_lt hi, hi]

/-- The RTL selects exactly bits [b-1:0] and [b+15:16], not entire lanes. -/
theorem packing_rtl_slices (w : Width) (x : Channels (Word w)) :
    pack w x % modulus w = x.i.val ∧
    (pack w x / 65536) % modulus w = x.q.val := by
  have hm : 65536 % modulus w = 0 := by cases w <;> decide
  constructor
  · simp [pack, Nat.add_mod, Nat.mul_mod, hm, Nat.mod_eq_of_lt x.i.isLt]
  · change unpackQ (pack w x) % modulus w = x.q.val
    rw [(packing_exact w x).2]
    exact Nat.mod_eq_of_lt x.q.isLt

theorem packing_32bit (w : Width) (x : Channels (Word w)) : pack w x < 4294967296 := by
  have hi : x.i.val < 65536 := Nat.lt_of_lt_of_le x.i.isLt (modulus_le_lane w)
  have hq : x.q.val < 65536 := Nat.lt_of_lt_of_le x.q.isLt (modulus_le_lane w)
  unfold pack
  omega

theorem packing_injective (w : Width) (x y : Channels (Word w))
    (h : pack w x = pack w y) : x = y := by
  have hi := congrArg unpackI h
  have hq := congrArg unpackQ h
  rw [(packing_exact w x).1, (packing_exact w y).1] at hi
  rw [(packing_exact w x).2, (packing_exact w y).2] at hq
  cases x with
  | mk xi xq =>
    cases y with
    | mk yi yq =>
      have ei : xi = yi := Fin.ext hi
      have eq : xq = yq := Fin.ext hq
      cases ei; cases eq; rfl

def zeroWord (w : Width) : Word w := ⟨0, by
  have := half_positive w
  have := modulus_twice_half w
  omega⟩

def topWord (w : Width) : Word w := ⟨modulus w - 1, by
  have := half_positive w
  have := modulus_twice_half w
  omega⟩

theorem zero_input_is_positive_full_scale (w : Width) :
    signed w (convert w (zeroWord w)) = (half w : Int) - 1 := by
  rw [conversion_exact]
  simp [numericalSpec, zeroWord]

theorem top_input_is_negative_full_scale (w : Width) :
    signed w (convert w (topWord w)) = -(half w : Int) := by
  rw [conversion_exact]
  have := half_positive w
  have := modulus_twice_half w
  simp only [numericalSpec, topWord]
  omega

/-- The repaired comment describes the implemented inverted-polarity
offset-binary conversion, including both endpoints, at every public width. -/
theorem offset_binary_polarity_contract (w : Width) (x : Word w) :
    signed w (convert w x) = (half w : Int) - 1 - (x.val : Int) ∧
    signed w (convert w (zeroWord w)) = (half w : Int) - 1 ∧
    signed w (convert w (topWord w)) = -(half w : Int) :=
  ⟨conversion_exact w x, zero_input_is_positive_full_scale w,
    top_input_is_negative_full_scale w⟩

theorem documented_ten_bit_endpoints :
    signed .bits10 (convert .bits10 (zeroWord .bits10)) = 511 ∧
    signed .bits10 (convert .bits10 (topWord .bits10)) = -512 := by decide

theorem two_width_productive_numeric_witness (w : Width) :
    ∃ x : Channels (Word w),
      signed w (convertChannels w x).i = (half w : Int) - 1 ∧
      signed w (convertChannels w x).q = -(half w : Int) := by
  refine ⟨⟨zeroWord w, topWord w⟩, ?_, ?_⟩
  · exact zero_input_is_positive_full_scale w
  · exact top_input_is_negative_full_scale w

end Casper.RedPitayaAdc
