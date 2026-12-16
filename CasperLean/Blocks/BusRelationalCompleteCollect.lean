import CasperLean.Blocks.BusRelationalCompleteGraph

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private def relCollectNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private def relCollectIsOut (k : ℕ) : Prim → Bool
  | .outport m => m=k
  | _ => false

@[simp] private theorem num_split (ls) : relCollectNum (busRelationalCompleteSplit ls)=0 := rfl
@[simp] private theorem num_enSplit (n) : relCollectNum (busRelationalCompleteEnSplit n)=0 := rfl
@[simp] private theorem num_en (r L) : relCollectNum (enabledRelational r L)=0 := rfl
@[simp] private theorem num_pack (n) : relCollectNum (bussifyPrim n)=0 := rfl
@[simp] private theorem out_split (k ls) : relCollectIsOut k (busRelationalCompleteSplit ls)=false := rfl
@[simp] private theorem out_enSplit (k n) : relCollectIsOut k (busRelationalCompleteEnSplit n)=false := rfl
@[simp] private theorem out_en (k r L) : relCollectIsOut k (enabledRelational r L)=false := rfl
@[simp] private theorem out_pack (k n) : relCollectIsOut k (bussifyPrim n)=false := rfl


@[simp] private theorem num_in (k) : relCollectNum (.inport k)=0 := rfl
@[simp] private theorem num_rel (r L) : relCollectNum (.relational r L)=0 := rfl
@[simp] private theorem num_del (L b) : relCollectNum (.delay L b)=0 := rfl
@[simp] private theorem num_out (k) : relCollectNum (.outport k)=k := rfl
@[simp] private theorem out_in (k j) : relCollectIsOut k (.inport j)=false := rfl
@[simp] private theorem out_rel (k r L) : relCollectIsOut k (.relational r L)=false := rfl
@[simp] private theorem out_del (k L b) : relCollectIsOut k (.delay L b)=false := rfl
@[simp] private theorem out_out (k j) : relCollectIsOut k (.outport j)=decide (j=k) := rfl

private theorem relLayout_tail_bounds (l : BusRelationalLayout) (i : ℕ) (hi : l.out ≤ i) :
    i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 2+l.e ∧ i ≠ l.splitA ∧ i ≠ l.splitB ∧ i ≠ l.splitEn ∧
      ¬(l.first ≤ i ∧ i<l.first+l.count) ∧ i ≠ l.delayMisc ∧ i ≠ l.pack := by
  dsimp only [BusRelationalLayout.out,BusRelationalLayout.pack,BusRelationalLayout.first,
    BusRelationalLayout.splitA,BusRelationalLayout.splitB,BusRelationalLayout.splitEn,
    BusRelationalLayout.delayMisc] at *
  omega

private theorem relPrim_tail (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ)
    (hi : (busRelationalCompleteLayout r p).out ≤ i) :
    busRelationalCompletePrim r p i =
      if i=(busRelationalCompleteLayout r p).out then .outport 1 else
        if (busRelationalCompleteLayout r p).misc && decide (i=(busRelationalCompleteLayout r p).miscOut)
        then .outport 2 else .inport 0 := by
  obtain ⟨h0,h1,h2,hm,hA,hB,hE,hR,hD,hP⟩ := relLayout_tail_bounds _ i hi
  unfold busRelationalCompletePrim
  simp only [h0,h1,h2,hm,hA,hB,hE,hR,hD,hP,decide_false,Bool.and_false,
    Bool.false_eq_true,ite_false]

private theorem relPrim_out (r : BusRelationalChecked) (p : BusRelationalP) :
    busRelationalCompletePrim r p (busRelationalCompleteLayout r p).out=.outport 1 := by
  rw [relPrim_tail r p _ (Nat.le_refl _)]
  simp

private theorem relPrim_miscOut (r : BusRelationalChecked) (p : BusRelationalP) (hm : p.misc=true) :
    busRelationalCompletePrim r p (busRelationalCompleteLayout r p).miscOut=.outport 2 := by
  have hi : (busRelationalCompleteLayout r p).out ≤ (busRelationalCompleteLayout r p).miscOut := by
    simp [BusRelationalLayout.out,BusRelationalLayout.miscOut]
  rw [relPrim_tail r p _ hi]
  simp [BusRelationalLayout.out,BusRelationalLayout.miscOut,busRelationalCompleteLayout,hm]

private theorem relCollectPrim_num (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ) :
    relCollectNum (busRelationalCompletePrim r p i) =
      if i=(busRelationalCompleteLayout r p).out then 1 else
        if p.misc && decide (i=(busRelationalCompleteLayout r p).miscOut) then 2 else 0 := by
  by_cases ho : i=(busRelationalCompleteLayout r p).out
  · subst i; rw [relPrim_out]; simp only [num_out,ite_true]
  · by_cases hm : p.misc=true ∧ i=(busRelationalCompleteLayout r p).miscOut
    · obtain ⟨hm,rfl⟩ := hm
      rw [relPrim_miscOut r p hm]
      simp [num_out,ho,hm]
    · unfold busRelationalCompletePrim
      simp only [apply_ite relCollectNum,num_split,num_enSplit,num_en,num_pack,
        num_in,num_rel,num_del,num_out,ho,↓reduceIte]
      have hn : ¬(p.misc && decide (i=(busRelationalCompleteLayout r p).miscOut))=true := by simpa using hm
      have hraw := hn
      change ¬((busRelationalCompleteLayout r p).misc && decide (i=(busRelationalCompleteLayout r p).miscOut))=true at hn
      simp only [hn,hraw,Bool.false_eq_true,ite_false,ite_self]

private theorem relCollectPrim_isOut (r : BusRelationalChecked) (p : BusRelationalP) (i k : ℕ) :
    relCollectIsOut k (busRelationalCompletePrim r p i)=true ↔
      (i=(busRelationalCompleteLayout r p).out ∧ k=1) ∨
        (p.misc=true ∧ i=(busRelationalCompleteLayout r p).miscOut ∧ k=2) := by
  have hd : (busRelationalCompleteLayout r p).out ≠ (busRelationalCompleteLayout r p).miscOut := by
    simp [BusRelationalLayout.out,BusRelationalLayout.miscOut]
  by_cases ho : i=(busRelationalCompleteLayout r p).out
  · subst i
    rw [relPrim_out]
    simp only [out_out,decide_eq_true_eq]
    constructor
    · intro h; exact Or.inl ⟨by trivial,h.symm⟩
    · intro h
      rcases h with ⟨_,h⟩|⟨_,he,_⟩
      · exact h.symm
      · exact False.elim (hd he)
  · by_cases hm : p.misc=true ∧ i=(busRelationalCompleteLayout r p).miscOut
    · obtain ⟨hm,rfl⟩ := hm
      rw [relPrim_miscOut r p hm]
      simp only [out_out,decide_eq_true_eq]
      constructor
      · intro h; exact Or.inr ⟨hm,by trivial,h.symm⟩
      · intro h
        rcases h with ⟨he,_⟩|⟨_,_,h⟩
        · exact False.elim (ho he)
        · exact h.symm
    · unfold busRelationalCompletePrim
      simp only [apply_ite (relCollectIsOut k),out_split,out_enSplit,out_en,out_pack,
        out_in,out_rel,out_del,out_out,ho,↓reduceIte]
      have hn : ¬(p.misc && decide (i=(busRelationalCompleteLayout r p).miscOut))=true := by simpa using hm
      have hraw := hn
      change ¬((busRelationalCompleteLayout r p).misc && decide (i=(busRelationalCompleteLayout r p).miscOut))=true at hn
      simp only [hn,hraw,Bool.false_eq_true,ite_false,ite_self]
      constructor
      · intro h; exact False.elim h
      · intro h
        rcases h with ⟨h,_⟩|⟨h1,h2,_⟩
        · exact False.elim h
        · exact False.elim (hm ⟨h1,h2⟩)

private theorem relCollect_primArray (r : BusRelationalChecked) (p : BusRelationalP) :
    (busRelationalCompleteDrawing r p).blocks.toArray.map Prod.snd=busRelationalCompletePrims r p := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i<(busRelationalCompleteLayout r p).size
  · simp [busRelationalCompleteDrawing,indexedDrawing,busRelationalCompletePrims,
      indexedPrim,hi,Function.comp_def]
  · simp [busRelationalCompleteDrawing,indexedDrawing,busRelationalCompletePrims,
      indexedPrim,hi,Function.comp_def]

private theorem relCollect_nums (r : BusRelationalChecked) (p : BusRelationalP) :
    ((busRelationalCompletePrims r p).toList.map relCollectNum) =
      List.replicate (busRelationalCompleteLayout r p).out 0 ++ [1] ++
        (if p.misc then [2] else []) := by
  let l := busRelationalCompleteLayout r p
  have hp : (List.range l.out).map (fun i => relCollectNum (busRelationalCompletePrim r p i))=
      List.replicate l.out 0 := by
    calc
      _ = (List.range l.out).map (fun _ => 0) := by
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        rw [relCollectPrim_num]
        have hnot : i ≠ l.out := by omega
        have hnotm : i ≠ l.miscOut := by dsimp [BusRelationalLayout.out,BusRelationalLayout.miscOut] at *;omega
        change (if i=l.out then 1 else if p.misc && decide (i=l.miscOut) then 2 else 0)=0
        simp [hnot,hnotm]
      _ = _ := by simp
  have hout : relCollectNum (busRelationalCompletePrim r p l.out)=1 := by
    rw [relCollectPrim_num]
    change (if l.out=l.out then 1 else _)=1
    simp
  have hmore : l.miscOut=l.out+1 := by simp [BusRelationalLayout.miscOut,BusRelationalLayout.out,Nat.add_assoc]
  have hsize : l.size=l.out+1+l.m := by simp [BusRelationalLayout.size,BusRelationalLayout.out,Nat.add_assoc]
  simp only [busRelationalCompletePrims,Array.toList_map,List.toList_toArray,List.map_map]
  change ((List.range l.size).map (fun i => relCollectNum (busRelationalCompletePrim r p i)))=_
  rw [hsize,List.range_add,List.map_append,List.range_succ,List.map_append,hp]
  cases hm : p.misc <;>
    simp [BusRelationalLayout.m,l,busRelationalCompleteLayout,hm,List.range_succ,
      List.map_map,Function.comp_def,relCollectPrim_num,BusRelationalLayout.out,
      BusRelationalLayout.miscOut]

private theorem relCollect_range_find (f : ℕ → Prim) (n k : ℕ) (hk : k<n)
    (pred : Prim → Bool) (hp : ∀ i<n,pred (f i)=true ↔ i=k) :
    ((List.range n).toArray.map f).findIdx? pred=some k := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hk,?_,?_⟩
  · simp only [Array.getElem_map,List.getElem_toArray,List.getElem_range]
    exact (hp k hk).mpr rfl
  · intro j hj
    simp only [Array.getElem_map,List.getElem_toArray,List.getElem_range]
    intro h
    have he := (hp j (by omega)).mp h
    omega

private theorem relCollect_find1 (r : BusRelationalChecked) (p : BusRelationalP) :
    (busRelationalCompletePrims r p).findIdx? (relCollectIsOut 1)=
      some (busRelationalCompleteLayout r p).out := by
  apply relCollect_range_find
  · simp only [BusRelationalLayout.out,BusRelationalLayout.size]
    omega
  · intro i hi
    simpa using relCollectPrim_isOut r p i 1

private theorem relCollect_find2 (r : BusRelationalChecked) (p : BusRelationalP) (hm : p.misc=true) :
    (busRelationalCompletePrims r p).findIdx? (relCollectIsOut 2)=
      some (busRelationalCompleteLayout r p).miscOut := by
  apply relCollect_range_find
  · simp [BusRelationalLayout.miscOut,BusRelationalLayout.size,BusRelationalLayout.m,
      busRelationalCompleteLayout,hm]
  · intro i hi
    simpa [hm] using relCollectPrim_isOut r p i 2

private theorem relCollect_zeroFold (n : ℕ) : (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,List.foldl_cons] using ih

/-- Exact structural public projection for every internal table, including
short/missing node tables. No output correctness, node value, or schedule
assumption is required; the indices are proved from the actual graph. -/
theorem busRelational_complete_collect (r : BusRelationalChecked) (p : BusRelationalP)
    (T : ℕ) (st : RunState) :
    runCollect (busRelationalCompleteDrawing r p) T st =
      if p.misc then
        #[((st[(busRelationalCompleteLayout r p).out]!).bind (·[0]?)).getD (Array.replicate (T+1) none),
          ((st[(busRelationalCompleteLayout r p).miscOut]!).bind (·[0]?)).getD (Array.replicate (T+1) none)]
      else #[((st[(busRelationalCompleteLayout r p).out]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  have hcount : ((busRelationalCompletePrims r p).toList.map relCollectNum).foldl max 0=
      if p.misc then 2 else 1 := by
    rw [relCollect_nums]
    cases hm : p.misc <;> simp [hm,List.foldl_append,relCollect_zeroFold]
  unfold runCollect
  dsimp only
  rw [relCollect_primArray]
  change ((List.range (((busRelationalCompletePrims r p).toList.map relCollectNum).foldl max 0)).toArray.map _) = _
  rw [hcount]
  have hfind1 : (busRelationalCompletePrims r p).findIdx?
      (fun a => match a with | .outport m => decide (m=1) | _ => false)=
      some (busRelationalCompleteLayout r p).out := relCollect_find1 r p
  cases hm : p.misc with
  | false =>
    simp [hm,List.range_succ]
    erw [hfind1]
  | true =>
    have hfind2 : (busRelationalCompletePrims r p).findIdx?
        (fun a => match a with | .outport m => decide (m=2) | _ => false)=
        some (busRelationalCompleteLayout r p).miscOut := relCollect_find2 r p hm
    simp [hm,List.range_succ]
    erw [hfind1,hfind2]
    exact ⟨rfl,rfl⟩

end Casper.Blocks
