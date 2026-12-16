import Std
import CasperLean.Blocks.HilbertFamily

/-! Exact MSB-first public bus packing. The executable packer multiplies each
leading digit by the positional radix; the independent unpacker uses quotient
and remainder. Signed lane encoding and decoding use the accepted Hilbert
child's two's-complement conventions. -/
namespace Casper.BiRealUnscr2x

/-- MSB-first positional encoding, including the unique zero-length word. -/
def packDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: rest => digit * base ^ rest.length + packDigits base rest

/-- Independent MSB-first digit extraction by quotient and remainder. -/
def unpackDigits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, word => word / base ^ count :: unpackDigits base count (word % base ^ count)

theorem unpackDigits_length (base count word : Nat) :
    (unpackDigits base count word).length = count := by
  induction count generalizing word with
  | zero => rfl
  | succ count ih => simp [unpackDigits, ih]

theorem packDigits_bound (base : Nat) (digits : List Nat) (_hb : 0 < base)
    (hd : ∀ d ∈ digits, d < base) : packDigits base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [packDigits]
  | cons digit rest ih =>
    have hhead : digit < base := hd digit (by simp)
    have hrest : ∀ d ∈ rest, d < base := by
      intro d h
      exact hd d (List.mem_cons_of_mem digit h)
    have ht := ih hrest
    simp only [packDigits, List.length_cons]
    calc
      digit * base ^ rest.length + packDigits base rest <
          digit * base ^ rest.length + base ^ rest.length := Nat.add_lt_add_left ht _
      _ = (digit + 1) * base ^ rest.length := by simp [Nat.add_mul]
      _ ≤ base * base ^ rest.length := Nat.mul_le_mul_right _ (by omega)
      _ = base ^ (rest.length + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

theorem unpackDigits_packDigits (base : Nat) (digits : List Nat) (hb : 0 < base)
    (hd : ∀ d ∈ digits, d < base) :
    unpackDigits base digits.length (packDigits base digits) = digits := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    have hrest : ∀ d ∈ rest, d < base := by
      intro d h
      exact hd d (List.mem_cons_of_mem digit h)
    have ht := packDigits_bound base rest hb hrest
    have hp : 0 < base ^ rest.length := Nat.pow_pos hb
    have hquot : (digit * base ^ rest.length + packDigits base rest) / base ^ rest.length = digit := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht]
      simp
    have hrem : (digit * base ^ rest.length + packDigits base rest) % base ^ rest.length =
        packDigits base rest := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
    simp only [packDigits, List.length_cons, unpackDigits, hquot, hrem]
    rw [ih hrest]

theorem packDigits_injective (base : Nat) (left right : List Nat) (hb : 0 < base)
    (hl : ∀ d ∈ left, d < base) (hr : ∀ d ∈ right, d < base)
    (hn : left.length = right.length)
    (he : packDigits base left = packDigits base right) : left = right := by
  have h := congrArg (unpackDigits base left.length) he
  rw [unpackDigits_packDigits base left hb hl, hn,
      unpackDigits_packDigits base right hb hr] at h
  exact h

def signedDigit (half x : Int) : Nat := (Blocks.HilbertFamily.encodeSigned half x).toNat

def decodeDigit (half : Int) (digit : Nat) : Int :=
  Blocks.HilbertFamily.decodeSigned half (Int.ofNat digit)

theorem signedDigit_contract (half x : Int) (hh : 0 < half)
    (hx : Blocks.HilbertFamily.SignedRange half x) :
    signedDigit half x < (2*half).toNat ∧ decodeDigit half (signedDigit half x) = x := by
  have he := Blocks.HilbertFamily.signed_encoding half x hh hx
  have hlo := he.1.1
  have hhi := he.1.2
  constructor
  · unfold signedDigit
    omega
  · have hn : Int.ofNat (Blocks.HilbertFamily.encodeSigned half x).toNat =
        Blocks.HilbertFamily.encodeSigned half x := Int.toNat_of_nonneg hlo
    unfold decodeDigit signedDigit
    rw [hn]
    exact he.2

def ComplexRange (half : Int) (value : Blocks.HilbertFamily.Complex Int) : Prop :=
  Blocks.HilbertFamily.SignedRange half value.re ∧
  Blocks.HilbertFamily.SignedRange half value.im

def complexDigits (half : Int) : List (Blocks.HilbertFamily.Complex Int) → List Nat
  | [] => []
  | value :: rest => signedDigit half value.re :: signedDigit half value.im :: complexDigits half rest

def decodeComplexDigits (half : Int) : List Nat → List (Blocks.HilbertFamily.Complex Int)
  | real :: imag :: rest => ⟨decodeDigit half real, decodeDigit half imag⟩ :: decodeComplexDigits half rest
  | _ => []

theorem complexDigits_length (half : Int) (values : List (Blocks.HilbertFamily.Complex Int)) :
    (complexDigits half values).length = 2 * values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [complexDigits, ih]; omega

theorem complexDigits_bound (half : Int) (values : List (Blocks.HilbertFamily.Complex Int))
    (hh : 0 < half) (hv : ∀ value ∈ values, ComplexRange half value) :
    ∀ digit ∈ complexDigits half values, digit < (2*half).toNat := by
  induction values with
  | nil => simp [complexDigits]
  | cons value rest ih =>
    have hhvalue := hv value (by simp)
    have htail : ∀ v ∈ rest, ComplexRange half v := by
      intro v h
      exact hv v (List.mem_cons_of_mem value h)
    intro digit h
    simp only [complexDigits, List.mem_cons] at h
    rcases h with h | h | h
    · subst digit
      exact (signedDigit_contract half value.re hh hhvalue.1).1
    · subst digit
      exact (signedDigit_contract half value.im hh hhvalue.2).1
    · exact ih htail digit h

theorem decodeComplexDigits_complexDigits (half : Int)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hh : 0 < half)
    (hv : ∀ value ∈ values, ComplexRange half value) :
    decodeComplexDigits half (complexDigits half values) = values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    have hhvalue := hv value (by simp)
    have htail : ∀ v ∈ rest, ComplexRange half v := by
      intro v h
      exact hv v (List.mem_cons_of_mem value h)
    simp only [complexDigits, decodeComplexDigits,
      (signedDigit_contract half value.re hh hhvalue.1).2,
      (signedDigit_contract half value.im hh hhvalue.2).2, ih htail]

/-- The first list lane occupies the high bits; within each lane real precedes imaginary. -/
def packComplex (width : Nat) (values : List (Blocks.HilbertFamily.Complex Int)) : Nat :=
  packDigits (2 ^ width) (complexDigits (Blocks.HilbertFamily.halfRange (width-1)) values)

def unpackComplex (width laneCount word : Nat) : List (Blocks.HilbertFamily.Complex Int) :=
  decodeComplexDigits (Blocks.HilbertFamily.halfRange (width-1))
    (unpackDigits (2 ^ width) (2*laneCount) word)

theorem halfRange_radix (width : Nat) (hw : 0 < width) :
    (2 * Blocks.HilbertFamily.halfRange (width-1)).toNat = 2 ^ width := by
  cases width with
  | zero => omega
  | succ width =>
    change (2 * (2 : Int) ^ width).toNat = 2 ^ (width + 1)
    have hp : (2 : Int) ^ width = (2 ^ width : Nat) := by simp
    have hm : (2 : Int) * (2 ^ width : Nat) = (2 * 2 ^ width : Nat) := by simp
    calc
      (2 * (2 : Int) ^ width).toNat = ((2 * 2 ^ width : Nat) : Int).toNat := by rw [hp, hm]
      _ = 2 * 2 ^ width := Int.toNat_natCast _
      _ = 2 ^ (width + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

theorem unpackComplex_packComplex (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value) :
    unpackComplex width values.length (packComplex width values) = values := by
  have hh := Blocks.HilbertFamily.halfRange_positive (width-1)
  have hd := complexDigits_bound (Blocks.HilbertFamily.halfRange (width-1)) values hh hv
  rw [halfRange_radix width hw] at hd
  unfold unpackComplex packComplex
  rw [← complexDigits_length (Blocks.HilbertFamily.halfRange (width-1)) values,
    unpackDigits_packDigits _ _ (Nat.two_pow_pos width) hd]
  exact decodeComplexDigits_complexDigits _ values hh hv

theorem packComplex_bound (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value) :
    packComplex width values < 2 ^ (2 * values.length * width) := by
  have hh := Blocks.HilbertFamily.halfRange_positive (width-1)
  have hd := complexDigits_bound (Blocks.HilbertFamily.halfRange (width-1)) values hh hv
  rw [halfRange_radix width hw] at hd
  have bound := packDigits_bound (2 ^ width) _ (Nat.two_pow_pos width) hd
  simpa [packComplex, complexDigits_length, ← Nat.pow_mul, Nat.mul_comm] using bound

theorem packing_order_witness :
    packDigits 16 [1,2,3,4] = 4660 ∧
    unpackDigits 16 4 4660 = [1,2,3,4] := by decide

theorem signed_packing_witness :
    packComplex 4 [⟨-1,2⟩,⟨3,-4⟩] = 62012 ∧
    unpackComplex 4 2 62012 = [⟨-1,2⟩,⟨3,-4⟩] := by decide

/-- An earlier radix digit contributes a multiple of the extraction base and
therefore cannot change a later sliced digit. -/
theorem slice_prefix_disappears (base place leading tail : Nat) (hp : 0 < place) :
    ((leading * base * place + tail) / place) % base = (tail / place) % base := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp]
  exact Nat.add_mul_mod_self_right _ _ _

/-- The quotient/remainder slice used by the parent decoder equals the exact
source-position digit; this is not merely a second recursive decoder theorem. -/
theorem packDigits_slice (base : Nat) (digits : List Nat) (hb : 0 < base)
    (hd : ∀ d ∈ digits, d < base) (index : Nat) (hi : index < digits.length) :
    (packDigits base digits / base ^ (digits.length - 1 - index)) % base = digits[index] := by
  induction digits generalizing index with
  | nil => simp at hi
  | cons digit rest ih =>
    have hhead := hd digit (by simp)
    have hrest : ∀ d ∈ rest, d < base := by
      intro d h
      exact hd d (List.mem_cons_of_mem digit h)
    cases index with
    | zero =>
      have ht := packDigits_bound base rest hb hrest
      have hp : 0 < base ^ rest.length := Nat.pow_pos hb
      simp only [packDigits, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
        List.getElem_cons_zero]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht]
      simpa using Nat.mod_eq_of_lt hhead
    | succ index =>
      have hir : index < rest.length := by simpa using hi
      have hp : base ^ rest.length =
          base ^ index * base * base ^ (rest.length - 1 - index) := by
        calc
          _ = base ^ (index + 1 + (rest.length - 1 - index)) := by congr 1; omega
          _ = _ := by rw [Nat.pow_add, Nat.pow_succ]
      have he : (rest.length + 1 - 1 - (index + 1)) = rest.length - 1 - index := by omega
      simp only [packDigits, List.length_cons, List.getElem_cons_succ, he]
      rw [hp]
      have hm : digit * (base ^ index * base * base ^ (rest.length - 1 - index)) =
          (digit * base ^ index) * base * base ^ (rest.length - 1 - index) := by
        simp only [Nat.mul_assoc]
      rw [hm, slice_prefix_disappears _ _ _ _ (Nat.pow_pos hb)]
      exact ih hrest index hir

theorem complexDigits_real_at (half : Int)
    (values : List (Blocks.HilbertFamily.Complex Int))
    (index : Nat) (hi : index < values.length) :
    (complexDigits half values)[2*index]'(by rw [complexDigits_length]; omega) =
      signedDigit half values[index].re := by
  induction values generalizing index with
  | nil => simp at hi
  | cons value rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      have hir : index < rest.length := by simpa using hi
      simpa [complexDigits, Nat.mul_add, Nat.add_assoc] using ih index hir

theorem complexDigits_imag_at (half : Int)
    (values : List (Blocks.HilbertFamily.Complex Int))
    (index : Nat) (hi : index < values.length) :
    (complexDigits half values)[2*index+1]'(by rw [complexDigits_length]; omega) =
      signedDigit half values[index].im := by
  induction values generalizing index with
  | nil => simp at hi
  | cons value rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      have hir : index < rest.length := by simpa using hi
      simpa [complexDigits, Nat.mul_add, Nat.add_assoc] using ih index hir

theorem packComplex_real_slice (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value)
    (index : Nat) (hi : index < values.length) :
    decodeDigit (Blocks.HilbertFamily.halfRange (width-1))
      ((packComplex width values / 2 ^ (width * (2*values.length-1-2*index))) % 2^width) =
      values[index].re := by
  have hh := Blocks.HilbertFamily.halfRange_positive (width-1)
  have hd := complexDigits_bound (Blocks.HilbertFamily.halfRange (width-1)) values hh hv
  rw [halfRange_radix width hw] at hd
  have hs := packDigits_slice (2^width)
    (complexDigits (Blocks.HilbertFamily.halfRange (width-1)) values)
    (Nat.two_pow_pos width) hd (2*index) (by rw [complexDigits_length]; omega)
  rw [complexDigits_real_at _ values index hi] at hs
  have hx := hv values[index] (List.getElem_mem hi)
  have hc := congrArg (decodeDigit (Blocks.HilbertFamily.halfRange (width-1))) hs
  rw [(signedDigit_contract _ _ hh hx.1).2] at hc
  simpa [packComplex, complexDigits_length, Nat.pow_mul] using hc

theorem packComplex_imag_slice (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value)
    (index : Nat) (hi : index < values.length) :
    decodeDigit (Blocks.HilbertFamily.halfRange (width-1))
      ((packComplex width values / 2 ^ (width * (2*values.length-1-(2*index+1)))) % 2^width) =
      values[index].im := by
  have hh := Blocks.HilbertFamily.halfRange_positive (width-1)
  have hd := complexDigits_bound (Blocks.HilbertFamily.halfRange (width-1)) values hh hv
  rw [halfRange_radix width hw] at hd
  have hs := packDigits_slice (2^width)
    (complexDigits (Blocks.HilbertFamily.halfRange (width-1)) values)
    (Nat.two_pow_pos width) hd (2*index+1) (by rw [complexDigits_length]; omega)
  rw [complexDigits_imag_at _ values index hi] at hs
  have hx := hv values[index] (List.getElem_mem hi)
  have hc := congrArg (decodeDigit (Blocks.HilbertFamily.halfRange (width-1))) hs
  rw [(signedDigit_contract _ _ hh hx.2).2] at hc
  simpa [packComplex, complexDigits_length, Nat.pow_mul] using hc

/-- Natural bit slicing and the parent's integer modulo projection agree. -/
theorem decodeDigit_mod (half : Int) (word : Nat) (hh : 0 < half) :
    decodeDigit half (word % (2*half).toNat) =
      Blocks.HilbertFamily.decodeSigned half (Int.ofNat word % (2*half)) := by
  have hp : 0 ≤ 2*half := by omega
  simp only [decodeDigit, Int.ofNat_eq_natCast, Int.natCast_emod,
    Int.toNat_of_nonneg hp]

theorem packComplex_real_component (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value)
    (index : Nat) (hi : index < values.length) :
    Blocks.HilbertFamily.decodeSigned (Blocks.HilbertFamily.halfRange (width-1))
      (Int.ofNat (packComplex width values / 2 ^ (width * (2*values.length-1-2*index))) %
        (2 * Blocks.HilbertFamily.halfRange (width-1))) = values[index].re := by
  have hs := packComplex_real_slice width values hw hv index hi
  rw [← halfRange_radix width hw,
      decodeDigit_mod _ _ (Blocks.HilbertFamily.halfRange_positive (width-1))] at hs
  exact hs

theorem packComplex_imag_component (width : Nat)
    (values : List (Blocks.HilbertFamily.Complex Int)) (hw : 0 < width)
    (hv : ∀ value ∈ values,
      ComplexRange (Blocks.HilbertFamily.halfRange (width-1)) value)
    (index : Nat) (hi : index < values.length) :
    Blocks.HilbertFamily.decodeSigned (Blocks.HilbertFamily.halfRange (width-1))
      (Int.ofNat (packComplex width values / 2 ^ (width * (2*values.length-1-(2*index+1)))) %
        (2 * Blocks.HilbertFamily.halfRange (width-1))) = values[index].im := by
  have hs := packComplex_imag_slice width values hw hv index hi
  rw [← halfRange_radix width hw,
      decodeDigit_mod _ _ (Blocks.HilbertFamily.halfRange_positive (width-1))] at hs
  exact hs

end Casper.BiRealUnscr2x
