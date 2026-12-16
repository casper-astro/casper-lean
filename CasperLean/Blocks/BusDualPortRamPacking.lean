import Std

/-!
# Bit-exact packing for the bus dual-port RAM family

The pinned initializer splits both data inputs and concatenates each bank's
physical RAM outputs in MSB-first chunk order.  These generic functions retain
the whole cell, including provenance and unknown values, rather than comparing
payloads alone.  Initialization is supplied after the explicitly external
MATLAB binary64/uint64 conversion boundary.
-/

namespace Casper.BusDualPortRam

universe u

abbrev Bits (α : Type u) (width : Nat) := Fin width → α

def appendBits {α : Type u} {a b : Nat}
    (high : Bits α a) (low : Bits α b) : Bits α (a + b) :=
  fun i => if h : i.val < a then high ⟨i.val, h⟩
    else low ⟨i.val - a, by omega⟩

def highBits {α : Type u} {a b : Nat} (word : Bits α (a + b)) : Bits α a :=
  fun i => word ⟨i.val, by omega⟩

def lowBits {α : Type u} {a b : Nat} (word : Bits α (a + b)) : Bits α b :=
  fun i => word ⟨a + i.val, by omega⟩

theorem high_appendBits {α : Type u} {a b : Nat}
    (high : Bits α a) (low : Bits α b) :
    highBits (appendBits high low) = high := by
  funext i
  simp [highBits, appendBits, i.isLt]

theorem low_appendBits {α : Type u} {a b : Nat}
    (high : Bits α a) (low : Bits α b) :
    lowBits (appendBits high low) = low := by
  funext i
  simp [lowBits, appendBits, Nat.not_lt_of_ge (Nat.le_add_right a i.val)]

theorem append_high_lowBits {α : Type u} {a b : Nat}
    (word : Bits α (a + b)) : appendBits (highBits word) (lowBits word) = word := by
  funext i
  dsimp [appendBits]
  split
  · rfl
  · simp only [lowBits]
    congr 1
    apply Fin.ext
    change a + (i.val - a) = i.val
    omega

/-- Physical chunks remain in the source's left-to-right order. -/
def Fields (α : Type u) : List Nat → Type u
  | [] => PUnit
  | width :: widths => Bits α width × Fields α widths

/-- Executable composition of the source `bus_create` children. -/
def joinFields {α : Type u} : (widths : List Nat) → Fields α widths → Bits α widths.sum
  | [], _ => fun i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | _ :: widths, fields => appendBits fields.1 (joinFields widths fields.2)

/-- Executable composition of the source `bus_expand` children. -/
def splitFields {α : Type u} : (widths : List Nat) → Bits α widths.sum → Fields α widths
  | [], _ => PUnit.unit
  | _ :: widths, word => (highBits word, splitFields widths (lowBits word))

/-- All bits and their identities survive splitting and recombination. -/
theorem join_splitFields {α : Type u} (widths : List Nat) (word : Bits α widths.sum) :
    joinFields widths (splitFields widths word) = word := by
  induction widths with
  | nil =>
      funext i
      exact Fin.elim0 i
  | cons width widths ih =>
      change appendBits (highBits word)
        (joinFields widths (splitFields widths (lowBits word))) = word
      rw [ih]
      exact append_high_lowBits (a := width) (b := widths.sum) word

theorem split_joinFields {α : Type u} (widths : List Nat) (fields : Fields α widths) :
    splitFields widths (joinFields widths fields) = fields := by
  induction widths with
  | nil => cases fields; rfl
  | cons width widths ih =>
      rcases fields with ⟨high, low⟩
      change (highBits (appendBits high (joinFields widths low)),
        splitFields widths (lowBits (appendBits high (joinFields widths low)))) =
        (high, low)
      rw [high_appendBits, low_appendBits, ih]

theorem joinFields_injective {α : Type u} (widths : List Nat)
    (left right : Fields α widths)
    (h : joinFields widths left = joinFields widths right) : left = right := by
  have same := congrArg (splitFields widths) h
  simpa only [split_joinFields] using same

theorem splitFields_injective {α : Type u} (widths : List Nat)
    (left right : Bits α widths.sum)
    (h : splitFields widths left = splitFields widths right) : left = right := by
  have same := congrArg (joinFields widths) h
  simpa only [join_splitFields] using same

/-- Independent public contract: each source bit has exactly its old index. -/
def PackingContract {α : Type u} (widths : List Nat)
    (original : Bits α widths.sum) (fields : Fields α widths) : Prop :=
  ∀ bit, joinFields widths fields bit = original bit

theorem split_preserves_every_bit {α : Type u} (widths : List Nat)
    (original : Bits α widths.sum) :
    PackingContract widths original (splitFields widths original) := by
  intro bit
  rw [join_splitFields]

/-- Initialization bank `bank` receives one contiguous range of original rows. -/
def initializeFields {α : Type u} (widths : List Nat) (bankDepth bank address : Nat)
    (initial : Nat → Bits α widths.sum) : Fields α widths :=
  splitFields widths (initial (bank * bankDepth + address))

theorem initialized_bank_row_exact {α : Type u} (widths : List Nat)
    (bankDepth bank address : Nat) (initial : Nat → Bits α widths.sum) :
    joinFields widths (initializeFields widths bankDepth bank address initial) =
      initial (bank * bankDepth + address) := by
  exact join_splitFields widths _

theorem initialization_ranges_disjoint (depth bank₁ bank₂ address₁ address₂ : Nat)
    (positive : 0 < depth) (bound₁ : address₁ < depth) (bound₂ : address₂ < depth)
    (same : bank₁ * depth + address₁ = bank₂ * depth + address₂) :
    bank₁ = bank₂ ∧ address₁ = address₂ := by
  have div₁ : (bank₁ * depth + address₁) / depth = bank₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt bound₁]
    simp
  have div₂ : (bank₂ * depth + address₂) / depth = bank₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt bound₂]
    simp
  have banks : bank₁ = bank₂ := by
    rw [same] at div₁
    exact div₁.symm.trans div₂
  constructor
  · exact banks
  · subst bank₂
    omega

/-- Exact unsigned value for MSB-indexed public data. -/
def unsignedBits : (width : Nat) → Bits Bool width → Nat
  | 0, _ => 0
  | width + 1, word =>
      (if word ⟨0, by omega⟩ then 2 ^ width else 0) +
        unsignedBits width (fun i => word ⟨i.val + 1, by omega⟩)

theorem unsignedBits_bound (width : Nat) (word : Bits Bool width) :
    unsignedBits width word < 2 ^ width := by
  induction width with
  | zero => simp [unsignedBits]
  | succ width ih =>
      have low := ih (fun i => word ⟨i.val + 1, by omega⟩)
      simp only [unsignedBits, Nat.pow_succ]
      split <;> omega

theorem packing_exact_unsigned (widths : List Nat) (word : Bits Bool widths.sum) :
    unsignedBits widths.sum (joinFields widths (splitFields widths word)) =
      unsignedBits widths.sum word := by
  rw [join_splitFields]

theorem msb_order_distinguishing_witness :
    unsignedBits 2 (appendBits (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) = 2 := by
  rfl

theorem short_leading_chunk_witness :
    unsignedBits 5
      (joinFields [1, 4] ((fun _ : Fin 1 => true), ((fun _ : Fin 4 => false), PUnit.unit))) = 16 := by
  rfl

/-- Equal Boolean payloads cannot conceal exchanged provenance labels. -/
theorem identity_order_distinguishing_witness :
    joinFields [1, 1] ((fun _ : Fin 1 => (false, 7)),
      ((fun _ : Fin 1 => (false, 9)), PUnit.unit)) ⟨0, by decide⟩ = (false, 7) ∧
    joinFields [1, 1] ((fun _ : Fin 1 => (false, 7)),
      ((fun _ : Fin 1 => (false, 9)), PUnit.unit)) ⟨1, by decide⟩ = (false, 9) := by
  exact ⟨rfl, rfl⟩

end Casper.BusDualPortRam
