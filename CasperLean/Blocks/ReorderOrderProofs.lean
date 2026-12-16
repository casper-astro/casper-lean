/- The actual compute_order loop for involutive map vectors.
The inner while and outer for are proved directly, including their original fuel. -/
import CasperLean.Blocks.Reorder

namespace Casper.Blocks

private abbrev CycleState := ℕ × ℕ × ℕ
private abbrev OrderState := Option (Option ℕ) × ℕ

private def cycleBody (map : List ℕ) (i : ℕ) (_ : Unit) (s : CycleState) : Id (ForInStep CycleState) :=
  if s.1≠i ∧ s.2.2>0 then pure (.yield (map.getD s.1 0,s.2.1+1,s.2.2-1))
    else pure (.done (s.1,s.2.1,s.2.2))

private def orderBody (map : List ℕ) (i : ℕ) (s : OrderState) : Id (ForInStep OrderState) := do
  let r ← forIn ({} : Lean.Loop) (map.getD i 0,1,map.length) (cycleBody map i)
  if r.1≠i then return .done (some none,s.2)
  return .yield (none,Nat.lcm s.2 r.2.1)

private theorem cycle_fixed (map : List ℕ) (i cur fuel : ℕ) :
    (forIn ({} : Lean.Loop) (i,cur,fuel) (cycleBody map i) : Id CycleState)=(i,cur,fuel) := by
  change Lean.Loop.forIn _ _ _=_
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp [cycleBody]
  rfl

private theorem cycle_involutive (map : List ℕ) (i : ℕ) (hi : i< map.length)
    (hinv : map.getD (map.getD i 0) 0=i) :
    (forIn ({} : Lean.Loop) (map.getD i 0,1,map.length) (cycleBody map i) : Id CycleState)=
      if map.getD i 0=i then (i,1,map.length) else (i,2,map.length-1) := by
  by_cases h : map.getD i 0=i
  · rw [h,cycle_fixed]
    simp
  · rw [ite_eq_right h]
    change Lean.Loop.forIn (m:=Id) {} _ (cycleBody map i)=_
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have hb : cycleBody map i () (map.getD i 0,1,map.length)=
        pure (ForInStep.yield (map.getD (map.getD i 0) 0,2,map.length-1)) := by
      unfold cycleBody
      rw [ite_eq_left (show map.getD i 0≠i ∧ map.length>0 from ⟨h,by omega⟩)]
    rw [hb]
    change (Lean.Loop.forIn (m:=Id) {} (map.getD (map.getD i 0) 0,2,map.length-1) (cycleBody map i))=_
    rw [hinv]
    exact cycle_fixed map i 2 (map.length-1)

private theorem orderBody_involutive (map : List ℕ) (i : ℕ) (s : OrderState)
    (hi : i< map.length) (hinv : map.getD (map.getD i 0) 0=i) :
    orderBody map i s=ForInStep.yield (none,Nat.lcm s.2 (if map.getD i 0=i then 1 else 2)) := by
  unfold orderBody
  rw [cycle_involutive map i hi hinv]
  split_ifs <;> simp [Bind.bind,Pure.pure]

private def orderFold (map : List ℕ) (xs : List ℕ) (order : ℕ) : ℕ :=
  xs.foldl (fun acc i => Nat.lcm acc (if map.getD i 0=i then 1 else 2)) order

private theorem outer_involutive (map : List ℕ) (xs : List ℕ) (order : ℕ)
    (hb : ∀ i∈xs, i< map.length) (hinv : ∀ i< map.length, map.getD (map.getD i 0) 0=i) :
    (forIn xs (none,order) (orderBody map) : Id OrderState)=(none,orderFold map xs order) := by
  induction xs generalizing order with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons,orderBody_involutive map i _ (hb i (by simp)) (hinv i (hb i (by simp)))]
    change (forIn xs (none,_) (orderBody map) : Id OrderState)=_
    rw [ih _ (fun j hj => hb j (by simp [hj]))]
    rfl

private theorem computeOrder_fold (map : List ℕ)
    (hinv : ∀ i< map.length, map.getD (map.getD i 0) 0=i) :
    computeOrder map=some (orderFold map (List.range map.length) 1) := by
  have h := outer_involutive map (List.range map.length) 1 (by simp) hinv
  unfold orderBody cycleBody at h
  unfold computeOrder
  dsimp only
  rw [h]
  rfl

private theorem orderFold_one (map : List ℕ) (xs : List ℕ) (order : ℕ)
    (h : ∀ i∈xs, map.getD i 0=i) : orderFold map xs order=order := by
  induction xs generalizing order with
  | nil => rfl
  | cons i xs ih =>
    simp only [orderFold,List.foldl_cons,h i (by simp),↓reduceIte,Nat.lcm_one_right]
    exact ih order (fun j hj => h j (by simp [hj]))

private theorem orderFold_two (map : List ℕ) (xs : List ℕ) : orderFold map xs 2=2 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change orderFold map xs (Nat.lcm 2 (if map.getD i 0=i then 1 else 2))=2
    split_ifs <;> simpa using ih

private theorem orderFold_nontrivial (map : List ℕ) (xs : List ℕ)
    (h : ∃ i∈xs, map.getD i 0≠i) : orderFold map xs 1=2 := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    change orderFold map xs (Nat.lcm 1 (if map.getD i 0=i then 1 else 2))=2
    by_cases he : map.getD i 0=i
    · simp only [he,↓reduceIte,Nat.lcm_one_right]
      apply ih
      obtain ⟨j,hj,hne⟩ := h
      simp only [List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact False.elim (hne he)
      · exact ⟨j,hj,hne⟩
    · rw [ite_eq_right he]
      simpa using orderFold_two map xs

/-- The original cycle-counting initializer returns one on every identity vector. -/
theorem computeOrder_identity (map : List ℕ) (h : ∀ i< map.length, map.getD i 0=i) :
    computeOrder map=some 1 := by
  rw [computeOrder_fold map (by intro i hi; rw [h i hi,h i hi])]
  rw [orderFold_one map _ 1 (by simpa using h)]

/-- A nonidentity involution makes the original while/LCM loop return exactly two. -/
theorem computeOrder_involution (map : List ℕ)
    (hinv : ∀ i< map.length, map.getD (map.getD i 0) 0=i)
    (hne : ∃ i< map.length, map.getD i 0≠i) : computeOrder map=some 2 := by
  rw [computeOrder_fold map hinv,orderFold_nontrivial map _ (by simpa using hne)]

end Casper.Blocks
