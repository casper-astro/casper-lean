/- General source-to-plan factorization for in-order coefficient tables. -/
import CasperLean.Blocks.CoeffGenTableGenerator
import CasperLean.Blocks.CoeffGenTableRunProofs
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
private theorem ex_cases_ite {α β ε : Type} (c : Prop) [Decidable c]
    (x y : Except ε α) (f : ε → β) (g : α → β) :
    (@Except.casesOn ε α (fun _ => β) (if c then x else y) f g) =
      (if c then (@Except.casesOn ε α (fun _ => β) x f g) else
       (@Except.casesOn ε α (fun _ => β) y f g)) := by
  by_cases h : c <;> simp [h]

set_option linter.auxLemma false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- The complete source frontend, including every error and all RAM layout decisions,
factors through the normalized drawing when its own in-order test is true. -/
theorem coeffGenTableBody_inorder (p : CoeffGenP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (horder : (List.range (p.coeffs.length-3)).all (fun i0 =>
      id p.coeffs[i0+1+1]! - id p.coeffs[i0+1]! == id p.coeffs[i0+1]! - id p.coeffs[i0+1-1]!) = true) :
    coeffGenTableBody p override = do
      let pl ← coeffGenTablePlan p
      return (coeffGenTableDrawing p pl override).clean := by
  simp only [coeffGenTableBody,coeffGenTablePlan,bind,Except.bind,pure,Except.pure,
    throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]
  simp only [horder,↓reduceIte,true_and,not_true_eq_false,false_and] 
  by_cases hd : p.coeffs[p.coeffs.length-1]!+(p.coeffs[1]!-p.coeffs[0]!)-p.coeffs[0]! = 0
  · simp only [hd,↓reduceIte]
  · simp only [hd,↓reduceIte]
    cases hl : log2Pow2 (p.coeffs.length : ℚ) with
    | none => simp only
    | some tb =>
      simp only
      by_cases hz : p.coeffs[0]! = 0
      · simp only [hz,ne_eq,not_true_eq_false,↓reduceIte,Int.cast_zero,zero_div,Rat.den_zero,sub_zero,
          Bool.false_eq_true,false_and,not_false_eq_true,true_or,not_true_eq_false]
        cases hm : log2Pow2 (((2^(p.FFTSize-p.stepPeriod) : ℤ) : ℚ) /
            ((p.coeffs[p.coeffs.length-1]! + p.coeffs[1]!) : ℤ)) with
        | none => simp only
        | some mb =>
          simp only [mul_zero,show (0:ℚ).floor=0 by decide,Int.cast_zero,zero_div,sub_zero,true_and]
          unfold Except.map.match_1
          simp only [ex_cases_ite]
          cases ha : p.async <;> cases hi : p.misc
          all_goals
            simp only [ha,hi,Bool.false_eq_true,↓reduceIte,coeffGenTableDrawing,
              coeffGenTableReverse,coeffGenTableLookup,coeffGenTableCosin,coeffGenTablePack,
              coeffGenStaticPack,List.append_assoc]
            rfl
      · simp only [hz,ne_eq,not_false_eq_true,↓reduceIte]

set_option linter.auxLemma false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- The same exact source factorization when traversal is not in-order, including
bit-reversed lookup and the source's feedback-oscillator error. -/
theorem coeffGenTableBody_notInorder (p : CoeffGenP) (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hf : (List.range (p.coeffs.length - 3)).all (fun i0 =>
      id p.coeffs[i0+1+1]! - id p.coeffs[i0+1]! == id p.coeffs[i0+1]! - id p.coeffs[i0+1-1]!) = false) :
    coeffGenTableBody p override = do
      let pl ← coeffGenTablePlan p
      return (coeffGenTableDrawing p pl override).clean := by
  simp only [coeffGenTableBody,coeffGenTablePlan,bind,Except.bind,pure,Except.pure,
    throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]
  simp only [hf,Bool.false_eq_true,↓reduceIte,false_and,not_false_eq_true]
  by_cases hd : cgBitRev (p.FFTSize-1) p.coeffs[p.coeffs.length-1]! +
      (cgBitRev (p.FFTSize-1) p.coeffs[1]! - cgBitRev (p.FFTSize-1) p.coeffs[0]!) -
      cgBitRev (p.FFTSize-1) p.coeffs[0]! = 0
  · simp only [hd,↓reduceIte]
  · simp only [hd,↓reduceIte]
    cases hl : log2Pow2 (p.coeffs.length : ℚ) with
    | none => simp only
    | some tb =>
      simp only
      by_cases hr : (((cgBitRev (p.FFTSize-1) p.coeffs[0]! : ℤ) : ℚ) / p.coeffs.length).den = 1
      · simp only [hr,ne_eq,not_true_eq_false,↓reduceIte]
        cases hm : log2Pow2 (((2^(p.FFTSize-p.stepPeriod) : ℤ) : ℚ) /
            (cgBitRev (p.FFTSize-1) p.coeffs[p.coeffs.length-1]! +
            (cgBitRev (p.FFTSize-1) p.coeffs[1]! - cgBitRev (p.FFTSize-1) p.coeffs[0]!) -
            cgBitRev (p.FFTSize-1) p.coeffs[0]! : ℤ)) with
        | none => simp only
        | some mb =>
          simp only
          by_cases hb : (List.range (p.coeffs.length - 3)).all (fun i0 =>
            cgBitRev (p.FFTSize-1) p.coeffs[i0+1+1]! - cgBitRev (p.FFTSize-1) p.coeffs[i0+1]! ==
            cgBitRev (p.FFTSize-1) p.coeffs[i0+1]! - cgBitRev (p.FFTSize-1) p.coeffs[i0+1-1]!) = true
          · simp only [hb,not_true_eq_false,true_and,↓reduceIte]
            cases hg : p.coeffGeneration
            · simp only [Bool.false_eq_true,false_and,not_false_eq_true,↓reduceIte]
              unfold Except.map.match_1
              simp only [ex_cases_ite]
              cases ha : p.async <;> cases hi : p.misc
              all_goals
                simp only [ha,hi,Bool.false_eq_true,↓reduceIte,coeffGenTableDrawing,
                  coeffGenTableLookup,coeffGenTableCosin,coeffGenTablePack,
                  coeffGenStaticPack,List.append_assoc]
                rfl
            · by_cases hk : tb.toNat ≤ Nat.log2 (2 * (p.multLatency+p.addLatency+p.convLatency+1)-1) + p.calBits
              · simp only [hk,true_and,↓reduceIte]
                unfold Except.map.match_1
                simp only [ex_cases_ite]
                cases ha : p.async <;> cases hi : p.misc
                all_goals
                  simp only [ha,hi,Bool.false_eq_true,↓reduceIte,coeffGenTableDrawing,
                    coeffGenTableLookup,coeffGenTableCosin,coeffGenTablePack,
                    coeffGenStaticPack,List.append_assoc]
                  rfl
              · simp only [hk,and_false,false_or,not_true_eq_false,not_false_eq_true,↓reduceIte]
          · have hb' : (List.range (p.coeffs.length - 3)).all (fun i0 =>
                cgBitRev (p.FFTSize-1) p.coeffs[i0+1+1]! - cgBitRev (p.FFTSize-1) p.coeffs[i0+1]! ==
                cgBitRev (p.FFTSize-1) p.coeffs[i0+1]! - cgBitRev (p.FFTSize-1) p.coeffs[i0+1-1]!) = false :=
                Bool.eq_false_of_not_eq_true hb
            simp only [hb',true_and,Bool.false_eq_true,not_false_eq_true,↓reduceIte]
      · simp only [hr,ne_eq,not_false_eq_true,↓reduceIte]
/-- Unconditional table-body factorization, preserving every original source error. -/
theorem coeffGenTableBody_eq_plan (p : CoeffGenP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGenTableBody p override = do
      let pl ← coeffGenTablePlan p
      return (coeffGenTableDrawing p pl override).clean := by
  by_cases h : (List.range (p.coeffs.length-3)).all (fun i0 =>
    id p.coeffs[i0+1+1]! - id p.coeffs[i0+1]! == id p.coeffs[i0+1]! - id p.coeffs[i0+1-1]!) = true
  · exact coeffGenTableBody_inorder p override h
  · exact coeffGenTableBody_notInorder p override (Bool.eq_false_of_not_eq_true h)

/-- Actual source frontend for any table list of length at least two, including errors. -/
theorem coeffGen_eq_tablePlan (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen p override = do
      let pl ← coeffGenTablePlan p
      return (coeffGenTableDrawing p pl override).clean := by
  rw [coeffGen_eq_tableBody p a b cs hfft hcs override,coeffGenTableBody_eq_plan p override]

/-- Any successful source-computed table plan produces its exact cleaned graph. -/
theorem coeffGenTable_generate (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan p = .ok plan) :
    coeffGen p override = .ok (coeffGenTableDrawing p plan override) := by
  rw [coeffGen_eq_tablePlan p a b cs hfft hcs override,hp]
  simp only [bind,Except.bind,pure,Except.pure,coeffGenTableDrawing_clean]

/-- Exact generated parent run for every successful lookup plan and all optional streams. -/
theorem coeffGenTable_sem (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan p = .ok plan)
    (fuel T : ℕ) (ins : Array CGTableStream) :
    Netlist.sem fuel (coeffGen p override) ins T = coeffGenTableRunStreams ⟨p,plan,override⟩ ins T := by
  rw [coeffGenTable_generate p a b cs hfft hcs override plan hp]
  exact coeffGenTableDrawing_run ⟨p,plan,override⟩ ins T

/-- Actual generated drawing for any successful in-order source plan. -/
theorem coeffGenTable_inorder_generate (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (horder : (List.range (p.coeffs.length-3)).all (fun i0 =>
      id p.coeffs[i0+1+1]! - id p.coeffs[i0+1]! == id p.coeffs[i0+1]! - id p.coeffs[i0+1-1]!) = true)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan p = .ok plan) :
    coeffGen p override = .ok (coeffGenTableDrawing p plan override) := by
  rw [coeffGen_eq_tableBody p a b cs hfft hcs override,coeffGenTableBody_inorder p override horder,hp]
  simp only [bind,Except.bind,pure,Except.pure,coeffGenTableDrawing_clean]

/-- Original source semantics for any successful in-order table plan, with the
actual cosin child and unrestricted optional/type-changing input streams. -/
theorem coeffGenTable_inorder_sem (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize≠0) (hcs : p.coeffs=a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (horder : (List.range (p.coeffs.length-3)).all (fun i0 =>
      id p.coeffs[i0+1+1]! - id p.coeffs[i0+1]! == id p.coeffs[i0+1]! - id p.coeffs[i0+1-1]!) = true)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan p = .ok plan)
    (fuel T : ℕ) (ins : Array CGTableStream) :
    Netlist.sem fuel (coeffGen p override) ins T =
      coeffGenTableRunStreams ⟨p,plan,override⟩ ins T := by
  rw [coeffGenTable_inorder_generate p a b cs hfft hcs override horder plan hp]
  exact coeffGenTableDrawing_run ⟨p,plan,override⟩ ins T

end Casper.Blocks
