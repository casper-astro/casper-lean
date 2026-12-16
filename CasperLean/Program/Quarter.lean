import CasperLean.Generated.UniformWords

namespace Casper.Program
open Casper.Generated

abbrev C18 := BitVec 18 × BitVec 18
def asIQ (x : C18) : IQ := (x.1.toInt,x.2.toInt)

/-- Retained high sign field (two bits after negation, three after rounding).
The mux passes the low 18 bits on all-zero/all-one high fields. -/
def cutClamp (w : ℕ) (x : BitVec w) : BitVec 18 :=
  let high := x.toNat / 2^17
  if high=0 ∨ high=2^(w-17)-1 then x.setWidth 18
  else if x.msb then 131072 else 131071

/-- The HDL sign-extends the input to nineteen before negating it. -/
def cutNeg (x : BitVec 18) : BitVec 18 := cutClamp 19 (-x.signExtend 19)

/-- Arithmetic shift discards the low bit. Add one only on a nonnegative odd
word, then narrow through the actual 20-to-18 saturation mux. -/
def cutHalf (s : BitVec 19) : BitVec 18 :=
  let base := (s.sshiftRight 1).signExtend 20
  let carry : BitVec 20 := if s.toNat%2=1 ∧ !s.msb then 1 else 0
  cutClamp 20 (base+carry)

def cutJoin (add : Bool) (x y : BitVec 18) : BitVec 18 :=
  let a := x.signExtend 19
  let b := y.signExtend 19
  cutHalf (if add then a+b else a-b)

def quarterPins (add : Bool) (a b : C18) : C18 :=
  (cutJoin add a.1 b.2, cutJoin add a.2 (cutNeg b.1))

private theorem clamp_fits (w : ℕ) (hw : w=19 ∨ w=20) (x : BitVec w)
    (h : -131072 ≤ x.toInt ∧ x.toInt < 131072) :
    (cutClamp w x).toInt = x.toInt := by
  have pass : x.toNat / 2^17 = 0 ∨ x.toNat / 2^17 = 2^(w-17)-1 := by
    have hx := x.isLt
    rcases hw with rfl|rfl <;> rw [BitVec.toInt_eq_toNat_cond] at h <;>
      norm_num at * <;> split_ifs at h <;> omega
  simp only [cutClamp,pass,↓reduceIte]
  rcases hw with rfl|rfl <;>
    simp only [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth] at h ⊢ <;>
    norm_num at * <;> split_ifs at * <;> omega

private theorem neg_fits (x : BitVec 18) (h : -65536 ≤ x.toInt ∧ x.toInt ≤ 65535) :
    (cutNeg x).toInt = -x.toInt := by
  have exactNeg : (-(x.signExtend 19)).toInt = -x.toInt := by
    rw [BitVec.toInt_neg, BitVec.toInt_signExtend_of_le (by decide)]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  unfold cutNeg
  rw [clamp_fits 19 (Or.inl rfl) _ (by rw [exactNeg]; omega),exactNeg]

private theorem half_eq (s : BitVec 19) (h : -200000 ≤ s.toInt ∧ s.toInt ≤ 200000) :
    (cutHalf s).toInt = roundD 2 s.toInt := by
  let z := s.toInt
  let carry : BitVec 20 := if s.toNat%2=1 ∧ !s.msb then 1 else 0
  have hb : ((s.sshiftRight 1).signExtend 20).toInt = z/2 := by
    rw [BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_sshiftRight]
    simp [z,Int.shiftRight_eq_div_pow]
  have hp : (s.toNat:ℤ)%2 = z%2 := by
    dsimp [z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> norm_num; omega
  have hc : carry.toInt = (if 0 ≤ z ∧ z%2=1 then 1 else 0) := by
    simp only [carry,BitVec.msb_eq_toInt,z] at *
    split_ifs <;> norm_num at * <;> omega
  have sum : (((s.sshiftRight 1).signExtend 20) + carry).toInt = roundD 2 z := by
    rw [BitVec.toInt_add,hb,hc]
    change -200000 ≤ z ∧ z ≤ 200000 at h
    rw [Int.bmod_eq_of_le (by split_ifs <;> norm_num <;> omega) (by split_ifs <;> norm_num <;> omega)]
    unfold roundD; split_ifs <;> norm_num <;> omega
  change (cutClamp 20 _).toInt = _
  rw [clamp_fits 20 (Or.inr rfl) _ (by rw [sum]; dsimp [z,roundD]; split_ifs <;> omega),sum]

private theorem join_eq (add : Bool) (x y : BitVec 18)
    (hx : -65536 ≤ x.toInt ∧ x.toInt ≤ 65536) (hy : -65536 ≤ y.toInt ∧ y.toInt ≤ 65536) :
    (cutJoin add x y).toInt = roundD 2 (if add then x.toInt+y.toInt else x.toInt-y.toInt) := by
  cases add <;> simp only [cutJoin,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [half_eq _ (by
      first | rw [BitVec.toInt_add] | rw [BitVec.toInt_sub]
      rw [BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_signExtend_of_le (by decide),
        Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
      omega)]
    congr 1
    first | rw [BitVec.toInt_add] | rw [BitVec.toInt_sub]
    rw [BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_signExtend_of_le (by decide)]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- The emitted N8, stage-two, phase-one circuit refines both integer branches. -/
theorem quarter_refines (add : Bool) (a b : C18)
    (ha : ∀ x ∈ [a.1,a.2,b.1,b.2], -65536 ≤ x.toInt ∧ x.toInt ≤ 65535) :
    asIQ (quarterPins add a b) = intButterfly 2 1 add (asIQ a) (asIQ b) := by
  have ar := ha a.1 (by simp)
  have ai := ha a.2 (by simp)
  have br := ha b.1 (by simp)
  have bi := ha b.2 (by simp)
  have hn := neg_fits b.1 br
  have hre := join_eq add a.1 b.2 (by omega) (by omega)
  have him := join_eq add a.2 (cutNeg b.1) (by omega) (by omega)
  cases add <;> simp [asIQ,quarterPins,intButterfly,rotated,roundPair,hre,him,hn] at *

theorem neg_endpoint : cutNeg 131072 = 131071 := by decide
end Casper.Program
