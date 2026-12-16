import CasperLean.Core.Netlist

namespace Casper.BusLogical
open Casper.HW

/-!
The user-defined Logical primitive used by `bus_logical` has a fixed output
format. This module defines an executable finite bit-vector model and an
independent relational specification, including signed extension and arbitrary
integer binary points. The source-to-vendor interpretation boundary is explicit:
these are the semantics of this Lean primitive, not a proved SysGen compiler.
-/

/-- An input bit at an integer position relative to its binary point. Below
the least significant input bit the value is zero; above the stored word it
is the sign bit of a signed non-Boolean input, or zero. -/
def sourceBit (v : TV) (j : Int) : Bool :=
  if j < 0 then false
  else if j.toNat < v.ty.w then v.bits.testBit j.toNat
  else v.ty.arith == .signed && !v.ty.bool && v.bits.testBit (v.ty.w - 1)

/-- Finite executable alignment onto the requested output bit grid. -/
def alignedOperand (outTy : Ty) (v : TV) : BitVec outTy.w :=
  (BitVec.ofBoolListLE ((List.range outTy.w).map fun k : Nat =>
    sourceBit v ((k : Int) + v.ty.bp - outTy.bp))).setWidth outTy.w

/-- Whole-word executable logical primitive; the two aligned operands have
the requested width, so complement is confined to exactly those bits. -/
def logicalBits (f : LogicFn) {w : Nat} (a b : BitVec w) : BitVec w :=
  match f with
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .nand => ~~~(a &&& b)
  | .nor => ~~~(a ||| b)
  | .xnor => ~~~(a ^^^ b)

def evalWord (f : LogicFn) (outTy : Ty) (a b : TV) : TV :=
  ⟨outTy, (logicalBits f (alignedOperand outTy a) (alignedOperand outTy b)).toNat⟩

/-- A propositional truth table, independent of the executable word operation. -/
def Truth (f : LogicFn) (a b y : Bool) : Prop :=
  (y = true) ↔ match f with
    | .and => a = true ∧ b = true
    | .or => a = true ∨ b = true
    | .xor => a ≠ b
    | .nand => ¬ (a = true ∧ b = true)
    | .nor => ¬ (a = true ∨ b = true)
    | .xnor => a = b

/-- Public numerical contract: exact output format, canonical width, and the
truth table at every represented binary weight. It never calls `evalWord`,
`logicalBits`, or `alignedOperand`. -/
def WordContract (f : LogicFn) (outTy : Ty) (a b y : TV) : Prop :=
  y.ty = outTy ∧ y.bits < 2 ^ outTy.w ∧
    ∀ k < outTy.w,
      Truth f (sourceBit a ((k : Int) + a.ty.bp - outTy.bp))
        (sourceBit b ((k : Int) + b.ty.bp - outTy.bp)) (y.bits.testBit k)

theorem alignedOperand_bit (outTy : Ty) (v : TV) (k : Nat) (hk : k < outTy.w) :
    (alignedOperand outTy v).getLsbD k =
      sourceBit v ((k : Int) + v.ty.bp - outTy.bp) := by
  simp only [alignedOperand, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofBoolListLE, show decide (k < outTy.w) = true from decide_eq_true hk,
    Bool.true_and]
  simp [List.getD_eq_getElem?_getD, hk]

theorem logicalBits_truth (f : LogicFn) {w : Nat} (a b : BitVec w)
    (k : Nat) (hk : k < w) :
    Truth f (a.getLsbD k) (b.getLsbD k) ((logicalBits f a b).getLsbD k) := by
  cases f <;> cases ha : a[k] <;> cases hb : b[k] <;>
    simp [Truth, logicalBits, hk, ha, hb]

/-- Kernel-checked implementation-to-specification theorem for all six
operations, every output width and binary point, and all signed/unsigned or
Boolean input metadata. Width zero is defined; the source resolver separately
enforces its child primitive's positive-width legality. -/
theorem word_correct (f : LogicFn) (outTy : Ty) (a b : TV) :
    WordContract f outTy a b (evalWord f outTy a b) := by
  refine ⟨rfl, (logicalBits f (alignedOperand outTy a) (alignedOperand outTy b)).isLt, ?_⟩
  intro k hk
  change Truth f _ _ ((logicalBits f (alignedOperand outTy a)
    (alignedOperand outTy b)).toNat.testBit k)
  rw [BitVec.testBit_toNat]
  rw [← alignedOperand_bit outTy a k hk, ← alignedOperand_bit outTy b k hk]
  exact logicalBits_truth f _ _ k hk

theorem truth_unique (f : LogicFn) (a b x y : Bool)
    (hx : Truth f a b x) (hy : Truth f a b y) : x = y := by
  cases x <;> cases y <;> simp_all [Truth]

/-- The public relation uniquely identifies the complete typed word. -/
theorem word_unique (f : LogicFn) (outTy : Ty) (a b x y : TV)
    (hx : WordContract f outTy a b x) (hy : WordContract f outTy a b y) : x = y := by
  have hb : x.bits = y.bits := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < outTy.w
    · exact truth_unique f _ _ _ _ (hx.2.2 k hk) (hy.2.2 k hk)
    · have hp : 2 ^ outTy.w ≤ (2 : Nat) ^ k :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx.2.1 hp),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy.2.1 hp)]
  cases x
  cases y
  simp_all [WordContract]

theorem word_exact (f : LogicFn) (outTy : Ty) (a b : TV) :
    ∃! y, WordContract f outTy a b y := by
  exact ⟨evalWord f outTy a b, word_correct f outTy a b,
    fun y hy => word_unique f outTy a b y _ hy (word_correct f outTy a b)⟩

/-- Signed interpretation is two's complement; no saturating arithmetic,
floating-point approximation, or rounding axiom is used. -/
theorem word_decode (f : LogicFn) (outTy : Ty) (a b : TV) :
    (evalWord f outTy a b).val =
      if outTy.arith = .signed ∧ ¬ outTy.bool ∧
          2 ^ (outTy.w - 1) ≤ (evalWord f outTy a b).bits ∧ 0 < outTy.w
      then ((evalWord f outTy a b).bits : Int) - 2 ^ outTy.w
      else (evalWord f outTy a b).bits := by
  change (if (decide (outTy.arith = .signed ∧ ¬ outTy.bool) = true) ∧
      2 ^ (outTy.w - 1) ≤ (evalWord f outTy a b).bits ∧ 0 < outTy.w
    then ((evalWord f outTy a b).bits : Int) - 2 ^ outTy.w
    else (evalWord f outTy a b).bits) = _
  simp [and_assoc]

/-- A negative bit position never imports an input bit. -/
theorem sourceBit_below (v : TV) (j : Int) (h : j < 0) : sourceBit v j = false := by
  simp [sourceBit, h]

theorem sourceBit_stored (v : TV) (j : Nat) (h : j < v.ty.w) :
    sourceBit v j = v.bits.testBit j := by
  simp [sourceBit, h]

theorem sourceBit_extended (v : TV) (j : Nat) (h : v.ty.w ≤ j) :
    sourceBit v j =
      (v.ty.arith == .signed && !v.ty.bool && v.bits.testBit (v.ty.w - 1)) := by
  simp [sourceBit, show ¬ j < v.ty.w by omega]

/-- Concrete distinguishing witnesses exercise every operation, negative
signed extension, and shifted binary-point alignment. -/
theorem operation_witnesses :
    (evalWord .and {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 8 ∧
    (evalWord .or {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 14 ∧
    (evalWord .xor {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 6 ∧
    (evalWord .nand {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 7 ∧
    (evalWord .nor {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 1 ∧
    (evalWord .xnor {w:=4} ⟨{w:=4},10⟩ ⟨{w:=4},12⟩).bits = 9 ∧
    (evalWord .or {w:=5} ⟨{w:=2,arith:=.signed},2⟩ ⟨{w:=1},0⟩).bits = 30 ∧
    (evalWord .or {w:=4,bp:=2} ⟨{w:=2,bp:=0},3⟩ ⟨{w:=1},0⟩).bits = 12 := by
  decide

end Casper.BusLogical
