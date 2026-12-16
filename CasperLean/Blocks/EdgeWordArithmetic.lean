/-
Exact arithmetic for the fixed `edge` block's two-input XOR primitive.
The specification uses natural-number XOR and modular truncation independently
of the primitive's fold over individual bit positions. It covers all represented
typed words, including zero widths and raw values outside their declared width.
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks
open Casper.HW

/-- Reassembling the low `w` bits is exactly reduction modulo `2^w`. -/
theorem edge_bit_fold (n w : ℕ) :
    (List.range w).foldl (fun a i => a + if n.testBit i then 2^i else 0) 0 = n % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2^w) with h | h <;> simp [h]

/-- Exact two-input primitive refinement, including metadata rejection. The
source's delayed sample is input 1 and its current sample is input 2. -/
theorem edge_xor_eval (past now : TV) :
    (Prim.logical .xor 2 0).evalComb [past,now] =
      if now.ty = past.ty then
        some ⟨past.ty, Nat.xor past.bits now.bits % 2^past.ty.w⟩
      else none := by
  by_cases h : now.ty = past.ty
  · simp only [Prim.evalComb, List.all_cons, List.all_nil, Bool.and_true,
      h, decide_true, ite_true, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Bool.false_xor]
    apply congrArg (fun n => some (⟨past.ty,n⟩ : TV))
    have hf := edge_bit_fold (past.bits ^^^ now.bits) past.ty.w
    simp only [Nat.testBit_xor] at hf
    simpa only [Nat.xor_eq, Nat.testBit_eq_decide_div_mod_eq] using hf
  · simp [Prim.evalComb,h]

/-- Every output bit below the declared width is the input-bit XOR; every bit
at or above that width is false. No canonical-input premise is needed. -/
theorem edge_xor_bit (past now w i : ℕ) :
    (Nat.xor past now % 2^w).testBit i =
      (decide (i < w) && (past.testBit i ^^ now.testBit i)) := by
  simp

/-- Exact retained low-bit behavior. -/
theorem edge_xor_low_bit (past now w i : ℕ) (hi : i < w) :
    (Nat.xor past now % 2^w).testBit i = (past.testBit i ^^ now.testBit i) := by
  simp [edge_xor_bit,hi]

/-- There are no bits above the output width, including for malformed input
representations with arbitrarily large raw natural values. -/
theorem edge_xor_high_bit (past now w i : ℕ) (hi : w ≤ i) :
    (Nat.xor past now % 2^w).testBit i = false := by
  simp [edge_xor_bit,show ¬ i < w by omega]

/-- The raw output always fits the declared width, including width zero. -/
theorem edge_xor_width (past now w : ℕ) :
    Nat.xor past now % 2^w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- On canonical words, the explicit truncation changes nothing. -/
theorem edge_xor_canonical (past now w : ℕ)
    (hp : past < 2^w) (hn : now < 2^w) :
    Nat.xor past now % 2^w = Nat.xor past now := by
  simpa only [Nat.xor_eq] using Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hp hn)

/-- The zero-width case is supported by the executable model and yields zero. -/
theorem edge_xor_zero_width (past now : ℕ) :
    Nat.xor past now % 2^0 = 0 := by simp [Nat.mod_one]

end Casper.Blocks
