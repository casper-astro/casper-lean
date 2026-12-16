import CasperLean.Blocks.LastTapArithmetic

/-! Recursive tap-bus composition for the represented pfb_fir circuit.
Physical stages consume the low coefficient word and prepend their complex
product at the high end of the accumulated product bus. These are executable
list and bit-vector operations, not an assumed routing correspondence. -/
namespace Casper.PfbFir.Routing

/-- Stage zero creates one product; each successive physical stage prepends
its new product and preserves every earlier product. -/
def productBus (count : Nat) (physical : Nat → α) : List α :=
  match count with
  | 0 => []
  | n+1 => physical n :: productBus n physical

theorem productBus_length (count : Nat) (physical : Nat → α) :
    (productBus count physical).length = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [productBus, ih]

theorem productBus_prepend (count : Nat) (physical : Nat → α) :
    productBus (count+1) physical = physical count :: productBus count physical := rfl

theorem productBus_previous_preserved (count : Nat) (physical : Nat → α) :
    (productBus (count+1) physical).tail = productBus count physical := rfl

/-- The independently enumerated physical stages appear in reverse order. -/
theorem productBus_reverse_map (count : Nat) (physical : Nat → α) :
    productBus count physical = ((List.range count).map physical).reverse := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp [productBus, List.range_succ, List.map_append, List.reverse_append, ih]

theorem productBus_getElem? (count : Nat) (physical : Nat → α) (slot : Nat)
    (inside : slot < count) :
    (productBus count physical)[slot]? = some (physical (count-1-slot)) := by
  induction count generalizing slot with
  | zero => omega
  | succ count ih =>
    cases slot with
    | zero => simp [productBus]
    | succ slot =>
      have hs : slot < count := by omega
      have he : count+1-1-(slot+1) = count-1-slot := by omega
      simp only [productBus, List.getElem?_cons_succ]
      rw [he]
      exact ih slot hs

/-- A dependent indexed statement, independent of payload equality. -/
theorem productBus_getElem (count : Nat) (physical : Nat → α) (slot : Nat)
    (inside : slot < count) :
    (productBus count physical)[slot]'(by simpa [productBus_length] using inside) =
      physical (count-1-slot) := by
  apply (List.getElem_eq_iff _).2
  exact productBus_getElem? count physical slot inside

def productSlot (count : Nat) (physical : Nat → α) (zero : α) (slot : Nat) : α :=
  (productBus count physical)[slot]?.getD zero

theorem productSlot_in_range (count : Nat) (physical : Nat → α) (zero : α)
    (slot : Nat) (inside : slot < count) :
    productSlot count physical zero slot = physical (count-1-slot) := by
  simp only [productSlot, productBus_getElem? count physical slot inside, Option.getD_some]

theorem reversed_stage_in_range (count slot : Nat) (inside : slot < count) :
    count-1-slot < count := by omega

theorem reversed_stage_involution (count stage : Nat) (inside : stage < count) :
    count-1-(count-1-stage) = stage := by omega

/-- Every physical stage is present at one named output slot. -/
theorem product_delivered (count : Nat) (physical : Nat → α) (zero : α)
    (stage : Nat) (inside : stage < count) :
    productSlot count physical zero (count-1-stage) = physical stage := by
  rw [productSlot_in_range count physical zero _ (reversed_stage_in_range _ _ inside),
    reversed_stage_involution _ _ inside]

/-- Distinct stage identities cannot collide even when products are equal. -/
theorem no_stage_duplication (count first second : Nat)
    (hfirst : first < count) (hsecond : second < count) :
    count-1-first = count-1-second ↔ first = second := by omega

theorem stage_order_reversed (count first second : Nat)
    (hfirst : first < count) (hsecond : second < count) :
    count-1-first < count-1-second ↔ second < first := by omega

/-- Low-first list encoding: the head is the low word consumed by a tap. -/
def packLowWords {width : Nat} : (words : List (BitVec width)) →
    BitVec (words.length * width)
  | [] => 0
  | word :: words => (packLowWords words ++ word).cast (by simp [Nat.add_mul])

theorem packLowWords_head (word : BitVec width) (words : List (BitVec width)) :
    (packLowWords (word::words)).extractLsb' 0 width = word := by
  simp only [packLowWords, BitVec.extractLsb'_cast]
  exact BitVec.extractLsb'_append_eq_right

theorem packLowWords_tail (word : BitVec width) (words : List (BitVec width)) :
    (packLowWords (word::words)).extractLsb' width (words.length*width) =
      packLowWords words := by
  simp only [packLowWords, BitVec.extractLsb'_cast]
  exact BitVec.extractLsb'_append_eq_left

theorem packLowWords_low (words : List (BitVec width)) :
    (packLowWords words).extractLsb' 0 width = words.headD 0 := by
  cases words with
  | nil => simp [packLowWords]
  | cons word words => exact packLowWords_head word words

theorem drop_headD (words : List α) (slot : Nat) (zero : α) :
    (words.drop slot).headD zero = words[slot]?.getD zero := by
  induction words generalizing slot with
  | nil => simp
  | cons word words ih =>
    cases slot with
    | zero => rfl
    | succ slot => exact ih slot

/-- The coefficient bus is constructed with ROM1 highest and ROM(count)
lowest: extending the ROM sequence appends its new word at the low end. -/
def coefficientBus (count : Nat) (rom : Nat → BitVec width) :
    BitVec ((productBus count rom).length * width) :=
  packLowWords (productBus count rom)

theorem coefficient_new_low (count : Nat) (rom : Nat → BitVec width) :
    (coefficientBus (count+1) rom).extractLsb' 0 width = rom count := by
  exact packLowWords_head _ _

theorem coefficient_previous_high (count : Nat) (rom : Nat → BitVec width) :
    (coefficientBus (count+1) rom).extractLsb' width
      ((productBus count rom).length*width) = coefficientBus count rom := by
  exact packLowWords_tail _ _

/-- Repeated low slicing consumes ROMs in reverse index order. The remaining
list is encoded by exactly the high slice proved above at each transition. -/
theorem coefficient_consumption (count : Nat) (rom : Nat → BitVec width)
    (stage : Nat) (inside : stage < count) :
    (packLowWords ((productBus count rom).drop stage)).extractLsb' 0 width =
      rom (count-1-stage) := by
  rw [packLowWords_low, drop_headD, productBus_getElem? count rom stage inside]
  rfl

/-- High-first list encoding used for the accumulated product bus. -/
def packHighWords {width : Nat} : (words : List (BitVec width)) →
    BitVec (words.length * width)
  | [] => 0
  | word :: words => (word ++ packHighWords words).cast (by
      simp [Nat.add_mul, Nat.add_comm])

theorem packHighWords_head (word : BitVec width) (words : List (BitVec width)) :
    (packHighWords (word::words)).extractLsb' (words.length*width) width = word := by
  simp only [packHighWords, BitVec.extractLsb'_cast]
  exact BitVec.extractLsb'_append_eq_left

theorem packHighWords_tail (word : BitVec width) (words : List (BitVec width)) :
    (packHighWords (word::words)).extractLsb' 0 (words.length*width) =
      packHighWords words := by
  simp only [packHighWords, BitVec.extractLsb'_cast]
  exact BitVec.extractLsb'_append_eq_right

/-- Every list slot is its actual MSB-relative packed slice, not an abstract
list-only assumption about the tap concatenators. -/
theorem packHighWords_getElem? (words : List (BitVec width)) (slot : Nat)
    (inside : slot < words.length) :
    (packHighWords words).extractLsb' ((words.length-1-slot)*width) width =
      words[slot]?.getD 0 := by
  induction words generalizing slot with
  | nil => simp at inside
  | cons word words ih =>
    cases slot with
    | zero =>
      simpa only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
        List.getElem?_cons_zero, Option.getD_some] using packHighWords_head word words
    | succ slot =>
      have hs : slot < words.length := by simpa using inside
      have he : (word::words).length-1-(slot+1) = words.length-1-slot := by
        simp only [List.length_cons]
        omega
      rw [he]
      simp only [packHighWords, BitVec.extractLsb'_cast, List.getElem?_cons_succ]
      rw [BitVec.extractLsb'_append_of_lt (by omega : words.length-1-slot < words.length)]
      exact ih slot hs

theorem packed_product_slot (count : Nat) (physical : Nat → BitVec width)
    (slot : Nat) (inside : slot < count) :
    (packHighWords (productBus count physical)).extractLsb' ((count-1-slot)*width) width =
      physical (count-1-slot) := by
  have h := packHighWords_getElem? (productBus count physical) slot
    (by simpa [productBus_length] using inside)
  simpa only [productBus_length, productBus_getElem? count physical slot inside,
    Option.getD_some] using h

def complexProductBus (count : Nat) (physical : Nat → CasperLean.LastTap.ComplexWord width) :=
  packHighWords (productBus count (fun stage => CasperLean.LastTap.pack (physical stage)))

theorem complex_product_slot (count : Nat)
    (physical : Nat → CasperLean.LastTap.ComplexWord width) (slot : Nat)
    (inside : slot < count) :
    CasperLean.LastTap.unpack
      ((complexProductBus count physical).extractLsb'
        ((count-1-slot)*(width+width)) (width+width)) = physical (count-1-slot) := by
  rw [complexProductBus, packed_product_slot _ _ _ inside, CasperLean.LastTap.unpack_pack]

theorem two_tap_distinguishes_order : productBus 2 id = [1,0] := rfl
theorem three_tap_distinguishes_order : productBus 3 id = [2,1,0] := rfl
theorem one_tap_direct_order : productBus 1 id = [0] := rfl

theorem one_tap_coefficient_direct (rom : Nat → BitVec width) :
    (coefficientBus 1 rom).extractLsb' 0 width = rom 0 :=
  coefficient_new_low 0 rom

end Casper.PfbFir.Routing
