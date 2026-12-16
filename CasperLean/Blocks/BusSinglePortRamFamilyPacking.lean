import Std

/-!
Bit-exact packing for `casper_library_bus/bus_single_port_ram`.

The first logical field and first physical bank contain the most significant
bits. This is the order of `doubles2unsigned.m` (its backwards source-column
and destination-column loops), `debus_din`, and `din_bussify` at source pin
`xzackli/mlib_devel@399af2dbf3766648359443b6389f79f72bb1368b`.

These operations describe resolved bit vectors. They do not equate MATLAB
binary64/uint64 initialization arithmetic with exact arbitrary-width integer
arithmetic. Initial contents are supplied after that external resolution.
-/

namespace Casper.BusSinglePortRamFamily

/-- A packed word indexed from its most significant bit, index zero. -/
abbrev BitWord (width : Nat) := Fin width → Bool

/-- The all-zero power-up value of a pipeline register. -/
def wordZero (width : Nat) : BitWord width := fun _ => false

/-- Concatenation places every bit of the first argument before the second. -/
def appendWord {a b : Nat} (high : BitWord a) (low : BitWord b) : BitWord (a + b) :=
  fun i => if h : i.val < a then high ⟨i.val, h⟩
    else low ⟨i.val - a, by omega⟩

/-- The high, most significant field of a concatenated word. -/
def takeWord {a b : Nat} (word : BitWord (a + b)) : BitWord a :=
  fun i => word ⟨i.val, by omega⟩

/-- The low field starts immediately after the high field, with no reversal. -/
def dropWord {a b : Nat} (word : BitWord (a + b)) : BitWord b :=
  fun i => word ⟨a + i.val, by omega⟩

theorem take_appendWord {a b : Nat} (high : BitWord a) (low : BitWord b) :
    takeWord (appendWord high low) = high := by
  funext i
  simp [takeWord, appendWord, i.isLt]

theorem drop_appendWord {a b : Nat} (high : BitWord a) (low : BitWord b) :
    dropWord (appendWord high low) = low := by
  funext i
  simp [dropWord, appendWord, Nat.not_lt_of_ge (Nat.le_add_right a i.val)]

theorem append_take_dropWord {a b : Nat} (word : BitWord (a + b)) :
    appendWord (takeWord word) (dropWord word) = word := by
  funext i
  dsimp [appendWord]
  split
  · rfl
  · simp only [dropWord]
    congr 1
    apply Fin.ext
    change a + (i.val - a) = i.val
    omega

/-- One field of exactly the declared width for every bank, in source order. -/
def BankWords : List Nat → Type
  | [] => Unit
  | width :: widths => BitWord width × BankWords widths

/-- Executable `bus_create` composition of the physical RAM outputs. -/
def joinBanks : (widths : List Nat) → BankWords widths → BitWord widths.sum
  | [], _ => fun i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | _ :: widths, words => appendWord words.1 (joinBanks widths words.2)

/-- Executable MSB-first `bus_expand` composition for a declared partition. -/
def splitBanks : (widths : List Nat) → BitWord widths.sum → BankWords widths
  | [], _ => ()
  | _ :: widths, word =>
      (takeWord word, splitBanks widths (dropWord word))

/-- Every original bit is recovered, for arbitrary partitions and words. -/
theorem join_splitBanks (widths : List Nat) (word : BitWord widths.sum) :
    joinBanks widths (splitBanks widths word) = word := by
  induction widths with
  | nil =>
      funext i
      exact Fin.elim0 i
  | cons width widths ih =>
      change appendWord (takeWord word)
        (joinBanks widths (splitBanks widths (dropWord word))) = word
      rw [ih]
      exact append_take_dropWord (a := width) (b := widths.sum) word

/-- Every original bank and its bit order are recovered; banks cannot alias. -/
theorem split_joinBanks (widths : List Nat) (words : BankWords widths) :
    splitBanks widths (joinBanks widths words) = words := by
  induction widths with
  | nil => cases words; rfl
  | cons width widths ih =>
      rcases words with ⟨high, low⟩
      change (takeWord (appendWord high (joinBanks widths low)),
        splitBanks widths (dropWord (appendWord high (joinBanks widths low)))) =
        (high, low)
      rw [take_appendWord, drop_appendWord, ih]

/-- Bitwise equality of packed words follows from equality of all split banks. -/
theorem splitBanks_injective (widths : List Nat)
    (x y : BitWord widths.sum)
    (h : splitBanks widths x = splitBanks widths y) : x = y := by
  have same := congrArg (joinBanks widths) h
  simpa only [join_splitBanks] using same

/-- Joining is injective, including when adjacent banks have identical payloads. -/
theorem joinBanks_injective (widths : List Nat) (x y : BankWords widths)
    (h : joinBanks widths x = joinBanks widths y) : x = y := by
  have same := congrArg (splitBanks widths) h
  simpa only [split_joinBanks] using same

/-- The exact unsigned value of an MSB-indexed bit vector, without truncation. -/
def wordValue : (width : Nat) → BitWord width → Nat
  | 0, _ => 0
  | width + 1, word =>
      (if word ⟨0, by omega⟩ then 2 ^ width else 0) +
        wordValue width (fun i => word ⟨i.val + 1, by omega⟩)

/-- Packed runtime values have exactly the declared unsigned width. -/
theorem wordValue_bound (width : Nat) (word : BitWord width) :
    wordValue width word < 2 ^ width := by
  induction width with
  | zero => simp [wordValue]
  | succ width ih =>
      have low := ih (fun i => word ⟨i.val + 1, by omega⟩)
      simp only [wordValue, Nat.pow_succ]
      split <;> omega

theorem wordValue_zero (width : Nat) : wordValue width (wordZero width) = 0 := by
  induction width with
  | zero => rfl
  | succ width ih =>
      change 0 + wordValue width (wordZero width) = 0
      rw [Nat.zero_add, ih]

/-- The numeric value is preserved by the implemented split/recombine path. -/
theorem packing_value_exact (widths : List Nat) (word : BitWord widths.sum) :
    wordValue widths.sum (joinBanks widths (splitBanks widths word)) =
      wordValue widths.sum word := by
  rw [join_splitBanks]

/-- An independent address-indexed memory for every physical bank. -/
def BankMemory (Addr : Type) : List Nat → Type
  | [] => Unit
  | width :: widths => (Addr → BitWord width) × BankMemory Addr widths

/-- Read every physical bank at one common legal address. -/
def readBanks {Addr : Type} : (widths : List Nat) →
    BankMemory Addr widths → Addr → BankWords widths
  | [], _, _ => ()
  | _ :: widths, memory, address =>
      (memory.1 address, readBanks widths memory.2 address)

/-- Transpose an initialized packed memory into separately initialized banks. -/
def splitMemory {Addr : Type} : (widths : List Nat) →
    (Addr → BitWord widths.sum) → BankMemory Addr widths
  | [], _ => ()
  | _ :: widths, memory =>
      ((fun address => takeWord (memory address)),
        splitMemory widths (fun address => dropWord (memory address)))

/-- Each bank writes its own incoming slice at the common selected address. -/
def writeBankMemory {Addr : Type} [DecidableEq Addr] : (widths : List Nat) →
    BankMemory Addr widths → Addr → BankWords widths → BankMemory Addr widths
  | [], _, _, _ => ()
  | _ :: widths, memory, address, data =>
      ((fun query => if query = address then data.1 else memory.1 query),
        writeBankMemory widths memory.2 address data.2)

/-- Initialization assigns the same address to each corresponding split word. -/
theorem read_splitMemory {Addr : Type} (widths : List Nat)
    (memory : Addr → BitWord widths.sum) (address : Addr) :
    readBanks widths (splitMemory widths memory) address =
      splitBanks widths (memory address) := by
  induction widths with
  | nil => rfl
  | cons width widths ih =>
      simp only [readBanks, splitMemory, splitBanks]
      rw [ih]

/-- Arbitrary resolved initialization words are reconstructed exactly. -/
theorem bank_initialization_exact {Addr : Type} (widths : List Nat)
    (memory : Addr → BitWord widths.sum) (address : Addr) :
    joinBanks widths (readBanks widths (splitMemory widths memory) address) =
      memory address := by
  rw [read_splitMemory, join_splitBanks]

/-- A banked memory is determined by its observable contents at every address. -/
theorem bankMemory_ext {Addr : Type} (widths : List Nat)
    (left right : BankMemory Addr widths)
    (same : ∀ address, readBanks widths left address = readBanks widths right address) :
    left = right := by
  induction widths with
  | nil => cases left; cases right; rfl
  | cons width widths ih =>
      rcases left with ⟨leftHead, leftTail⟩
      rcases right with ⟨rightHead, rightTail⟩
      apply Prod.ext
      · funext address
        exact congrArg Prod.fst (same address)
      · apply ih
        intro address
        exact congrArg Prod.snd (same address)

/-- Splitting the reconstructed complete memory recovers every physical cell. -/
theorem splitMemory_join_read {Addr : Type} (widths : List Nat)
    (memory : BankMemory Addr widths) :
    splitMemory widths (fun address => joinBanks widths (readBanks widths memory address)) =
      memory := by
  apply bankMemory_ext
  intro address
  rw [read_splitMemory, split_joinBanks]

/-- Bank reads after a write select the new word exactly at the written address. -/
theorem read_writeBankMemory {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (memory : BankMemory Addr widths)
    (address : Addr) (data : BankWords widths) (query : Addr) :
    readBanks widths (writeBankMemory widths memory address data) query =
      if query = address then data else readBanks widths memory query := by
  induction widths with
  | nil =>
      change (() : Unit) = (if query = address then data else ())
      exact Subsingleton.elim _ _
  | cons width widths ih =>
      rcases memory with ⟨headMemory, tailMemory⟩
      rcases data with ⟨headData, tailData⟩
      change
        ((if query = address then headData else headMemory query),
          readBanks widths (writeBankMemory widths tailMemory address tailData) query) =
        if query = address then (headData, tailData)
          else (headMemory query, readBanks widths tailMemory query)
      rw [ih]
      by_cases h : query = address <;> simp [h]

/-- The banked write circuit refines a single packed-word memory update. -/
theorem write_memory_refinement {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (memory : BankMemory Addr widths)
    (address : Addr) (data : BitWord widths.sum) (query : Addr) :
    joinBanks widths
        (readBanks widths
          (writeBankMemory widths memory address (splitBanks widths data)) query) =
      if query = address then data
        else joinBanks widths (readBanks widths memory query) := by
  rw [read_writeBankMemory]
  by_cases h : query = address <;> simp [h, join_splitBanks]

theorem write_memory_address {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (memory : BankMemory Addr widths)
    (address : Addr) (data : BitWord widths.sum) :
    joinBanks widths
        (readBanks widths
          (writeBankMemory widths memory address (splitBanks widths data)) address) =
      data := by
  simp [write_memory_refinement]

theorem write_memory_other {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (memory : BankMemory Addr widths)
    (address : Addr) (data : BitWord widths.sum) (query : Addr)
    (different : query ≠ address) :
    joinBanks widths
        (readBanks widths
          (writeBankMemory widths memory address (splitBanks widths data)) query) =
      joinBanks widths (readBanks widths memory query) := by
  simp [write_memory_refinement, different]

/-- A leftmost one and rightmost zero distinguish MSB-first from reversed packing. -/
theorem msb_order_witness :
    wordValue 2 (appendWord (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) = 2 := by
  rfl

/-- A one-bit leading partial bank precedes the four-bit full bank. -/
theorem partial_bank_witness :
    wordValue 5
      (joinBanks [1, 4] ((fun _ : Fin 1 => true), (wordZero 4, ()))) = 16 := by
  rfl

/-- Empty logical fields do not create bits or disturb the remaining fields. -/
theorem zero_width_field_witness :
    wordValue 2
      (joinBanks [0, 1, 1]
        ((wordZero 0), ((fun _ : Fin 1 => true), ((fun _ : Fin 1 => false), ())))) = 2 := by
  rfl

end Casper.BusSinglePortRamFamily
