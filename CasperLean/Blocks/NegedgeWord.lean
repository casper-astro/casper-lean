/- Independent finite-word specification for the pinned negedge drawing. -/
import CasperLean.Core.Netlist

namespace Casper.Blocks.Negedge.Spec
open Casper.HW

/-- Pack exactly the first `w` Boolean lanes, with lane zero least significant. -/
def pack (w : Nat) (f : Nat → Bool) : Nat :=
  (List.range w).foldl (fun a i => a + if f i then 2^i else 0) 0

@[simp] theorem pack_zero (f : Nat → Bool) : pack 0 f = 0 := rfl

theorem pack_succ (w : Nat) (f : Nat → Bool) :
    pack (w + 1) f = pack w f + if f w then 2^w else 0 := by
  simp [pack, List.range_succ, List.foldl_append]

/-- Packing fits its stated width, including the zero-width word. -/
theorem pack_lt (w : Nat) (f : Nat → Bool) : pack w f < 2^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pack_succ, pow_succ]
    cases f w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem testBit_pack_lt (w : Nat) (f : Nat → Bool) (i : Nat) (hi : i < w) :
    (pack w f).testBit i = f i := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [pack_succ]
    by_cases heq : i = w
    · subst i
      have hz := Nat.testBit_lt_two_pow (pack_lt w f)
      cases f w <;>
        simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, hz]
    · have hlt : i < w := by omega
      cases f w <;>
        simp [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt, ih hlt]

theorem testBit_pack_ge (w : Nat) (f : Nat → Bool) (i : Nat) (hi : w ≤ i) :
    (pack w f).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le (pack_lt w f) (Nat.pow_le_pow_right (by decide) hi)

/-- Each output bit has its own lane's value; higher bits are absent. -/
theorem testBit_pack (w : Nat) (f : Nat → Bool) (i : Nat) :
    (pack w f).testBit i = (decide (i < w) && f i) := by
  by_cases hi : i < w
  · simp [testBit_pack_lt w f i hi, hi]
  · simp [testBit_pack_ge w f i (by omega), hi]

/-- Independent resolved-word contract. It retains the current input metadata and
packs each conjunction of the past bit with the width-limited arithmetic
complement of the current bits. Natural subtraction also specifies malformed,
out-of-range raw words; the canonical-word theorem below gives falling edges. -/
def word (now past : TV) : TV :=
  ⟨now.ty, pack now.ty.w (fun i =>
    decide (past.bits / 2^i % 2 = 1) &&
    decide ((2^now.ty.w - 1 - now.bits) / 2^i % 2 = 1))⟩

@[simp] theorem word_metadata (now past : TV) : (word now past).ty = now.ty := rfl

theorem word_bounded (now past : TV) : (word now past).bits < 2^now.ty.w :=
  pack_lt _ _

theorem word_testBit (now past : TV) (i : Nat) :
    (word now past).bits.testBit i =
      (decide (i < now.ty.w) &&
        (past.bits.testBit i && (2^now.ty.w - 1 - now.bits).testBit i)) := by
  unfold word
  rw [testBit_pack]
  simp only [Nat.testBit_eq_decide_div_mod_eq]

/-- On a canonical current word, each lane is asserted exactly for a falling
transition in that lane. Past metadata is irrelevant; its raw lane is observed.
No assumption on width, arithmetic type, binary point or Boolean flag is needed. -/
theorem word_falling_bit (now past : TV) (hnow : now.bits < 2^now.ty.w) (i : Nat) :
    (word now past).bits.testBit i =
      (decide (i < now.ty.w) && (past.bits.testBit i && !now.bits.testBit i)) := by
  rw [word_testBit]
  have hc : (2^now.ty.w - 1 - now.bits).testBit i =
      (decide (i < now.ty.w) && !now.bits.testBit i) := by
    simpa [Nat.sub_sub, Nat.add_comm] using Nat.testBit_two_pow_sub_succ hnow i
  rw [hc]
  cases decide (i < now.ty.w) <;> simp

@[simp] theorem word_zero_width (now past : TV) (hw : now.ty.w = 0) :
    (word now past).bits = 0 := by
  simp [word, hw]

theorem word_zero_past (now past : TV) (hpast : past.bits = 0) :
    (word now past).bits = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [word_testBit, hpast]

/-- Every positive-width type has a productive falling transition, independently
of its signedness, binary point and Boolean metadata. -/
theorem word_falling_one (ty : Ty) (hw : 0 < ty.w) :
    word ⟨ty, 0⟩ ⟨ty, 1⟩ = ⟨ty, 1⟩ := by
  suffices h : (word ⟨ty, 0⟩ ⟨ty, 1⟩).bits = 1 by
    exact congrArg (TV.mk ty) h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word_falling_bit _ _ (Nat.two_pow_pos _) i]
  by_cases hi : i = 0
  · subst i
    simp [hw]
  · have hb : Nat.testBit 1 i = false := by
      simpa using (Nat.testBit_two_pow_of_ne (n := 0) (m := i) (by omega))
    simp [hb]

end Casper.Blocks.Negedge.Spec
