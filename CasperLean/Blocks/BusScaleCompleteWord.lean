import CasperLean.Blocks.BusScaleCompleteOptional
namespace Casper.Blocks
open Casper.HW

private theorem scaleSequenceValid (xs : List (Option TV))
    (hx : ∀ x∈xs,match x with | none=>True | some v=>0<v.ty.w ∧ v.bits<2^v.ty.w)
    (vs : List TV) (hs : xs.mapM id=some vs) : BusCreateInputs vs := by
  induction xs generalizing vs with
  | nil => simp at hs;subst vs;simp [BusCreateInputs]
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at hs
    | some v =>
      cases ht : xs.mapM id with
      | none => simp [List.mapM_cons,ht] at hs
      | some tail =>
        simp [List.mapM_cons,ht] at hs
        subst vs
        have hv := hx (some v) (by simp)
        have htail := ih (by intro x hx';exact hx x (by simp [hx'])) tail ht
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hv
        · exact htail z hz

/-- No output premise: the independent extracted optional fields determine
absence or a unique canonical packed word recovering EVERY retained field. -/
theorem busScale_optional_word (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ l∈ls,l.Valid) (misc : Bool) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) :
    let fields := (List.range ls.length).map fun q =>
      scaleOptionalField ls q ((ins[0]?.bind (·[t]?)).getD none)
    match fields.mapM id with
    | none => (((busScaleDrawing ls misc).run ins T)[0]?.bind (·[t]?)).getD none=none
    | some vs => ∃ y, (((busScaleDrawing ls misc).run ins T)[0]?.bind (·[t]?)).getD none=some y ∧
        BusCreateWord vs y := by
  rw [busScale_optional_drawing ls hn hv misc ins T t ht]
  dsimp only
  let fields := (List.range ls.length).map fun q =>
    scaleOptionalField ls q ((ins[0]?.bind (·[t]?)).getD none)
  have hall : ∀ x∈fields,match x with | none=>True | some v=>0<v.ty.w ∧ v.bits<2^v.ty.w := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have hq' : q<ls.length := List.mem_range.mp hq
    have hw := (hv ls[q] (List.getElem_mem hq')).1
    cases hi : (ins[0]?.bind (·[t]?)).getD none with
    | none => trivial
    | some v =>
      simp only [scaleOptionalField,bind,Option.bind,List.getD,List.getElem?_eq_getElem hq',Option.getD_some]
      split_ifs
      · exact ⟨hw,Nat.mod_lt _ (by positivity)⟩
      · trivial

  change match fields.mapM id with
    | none => busPackOptional fields=none
    | some vs => ∃ y,busPackOptional fields=some y ∧ BusCreateWord vs y
  cases hs : fields.mapM id with
  | none => simp [busPackOptional,hs]
  | some vs => exact ⟨_,by simp [busPackOptional,hs],busCreate_word_pack vs (scaleSequenceValid fields hall vs hs)⟩

/-- Every extracted field bit is exactly its original physical input bit,
including wider buses and arbitrary nonuniform component widths. -/
theorem busScale_field_bits (ls : List BusScaleLane) (q : ℕ) (v : TV)
    (hfit : ((ls.map (fun a=>a.input.width)).take q).sum+
      (ls.getD q ⟨⟨0,0,false⟩,0⟩).input.width≤v.ty.w) :
    ∃ y,scaleOptionalField ls q (some v)=some y ∧ ∀ j<y.ty.w,
      y.bits.testBit j=v.bits.testBit
        (v.ty.w-((ls.map (fun a=>a.input.width)).take q).sum-
          (ls.getD q ⟨⟨0,0,false⟩,0⟩).input.width+j) := by
  let w := (ls.getD q ⟨⟨0,0,false⟩,0⟩).input.width
  let offset := ((ls.map (fun a=>a.input.width)).take q).sum
  refine ⟨⟨{w:=w},v.bits/2^(v.ty.w-offset-w)%2^w⟩,?_,?_⟩
  · simp only [scaleOptionalField,bind,Option.bind,if_pos hfit,w,offset]
  · intro j hj
    change (v.bits/2^(v.ty.w-offset-w)%2^w).testBit j=v.bits.testBit (v.ty.w-offset-w+j)
    rw [Nat.testBit_mod_two_pow]
    simp only [show decide (j<w)=true from decide_eq_true hj,Bool.true_and,Nat.testBit_div_two_pow]
    rw [Nat.add_comm]
end Casper.Blocks
