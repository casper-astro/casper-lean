/- Parameter normalization and exact generator correspondence for bus_addsub. -/
import CasperLean.Blocks.BusAddsubStructure
import CasperLean.Blocks.BusParamLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem ba_width_nonzero (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    (lanes.map fun l => (l.a.width : ℤ)) ≠ [0] ∧
    (lanes.map fun l => (l.b.width : ℤ)) ≠ [0] := by
  constructor <;> intro h
  · have hm : (0 : ℤ) ∈ lanes.map (fun l => (l.a.width : ℤ)) := by rw [h]; simp
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
    have hp := (hv l hl).1.1
    omega
  · have hm : (0 : ℤ) ∈ lanes.map (fun l => (l.b.width : ℤ)) := by rw [h]; simp
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
    have hp := (hv l hl).2.1.1
    omega

private abbrev BASState := List (BA × Prim) × List (Wire BA) × Option Arith × Option Quant × Option Ovf × Option Bool

private def baActualStep (lanes : List BusAddsubLane) (L i : ℕ) (s : BASState) :
    Except String (ForInStep BASState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut arith := s.2.2.1
  let mut quant := s.2.2.2.1
  let mut oflow := s.2.2.2.2.1
  let mut sub := s.2.2.2.2.2
  let qs := lanes.map (fun l => l.quant.code)
  if i ≥ qs.length then throw "Index exceeds the number of array elements (quantization)"
  match (lanes.map (·.typeCode)).getD i 0 with
  | 0 => arith := some .unsigned | 1 => arith := some .signed | _ => pure ()
  match qs.getD i 0 with
  | 0 => quant := some .truncate | 1 => quant := some .roundInf | _ => pure ()
  match (lanes.map (·.overflowCode)).getD i 0 with
  | 0 => oflow := some .wrap | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled" | _ => pure ()
  match (lanes.map (·.opCode)).getD i 0 with
  | 0 => sub := some false | 1 => sub := some true | _ => pure ()
  let some a := arith | throw "Unrecognized function or variable 'arith_type'"
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  let some sb := sub | throw "Unrecognized function or variable 'm'"
  blocks := blocks ++ [(.addsub (i+1), .addSub sb a
    (((lanes.map fun l => (l.outputWidth : ℤ)).getD i 0).toNat)
    ((lanes.map (·.outputBp)).getD i 0) q o L)]
  wires := wires ++ [⟨.aDebus,i % lanes.length+1,.addsub (i+1),1⟩,
    ⟨.bDebus,i % lanes.length+1,.addsub (i+1),2⟩]
  return .yield (blocks,wires,arith,quant,oflow,sub)

private def baDrawStep (lanes : List BusAddsubLane) (L i : ℕ) (s : BASState) : BASState :=
  let l := busAddsubAt lanes i
  (s.1 ++ [(.addsub (i+1),l.primitive L)],
    s.2.1 ++ [⟨.aDebus,i+1,.addsub (i+1),1⟩,⟨.bDebus,i+1,.addsub (i+1),2⟩],
    some l.arith, some l.quant.mode, some l.overflow, some l.subtract)

private theorem ba_step_eq (lanes : List BusAddsubLane) (L i : ℕ) (hi : i < lanes.length)
    (s : BASState) : baActualStep lanes L i s = .ok (.yield (baDrawStep lanes L i s)) := by
  cases hs : (lanes[i]'hi).subtract <;> cases ht : (lanes[i]'hi).outputSigned <;>
    cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    simp [baActualStep,baDrawStep,busAddsubAt,busAddsubDefault,BusAddsubLane.typeCode,
      BusAddsubLane.opCode,BusAddsubLane.overflowCode,BusAddsubLane.arith,BusAddsubLane.primitive,
      BusAddsubQuant.code,BusAddsubQuant.mode,List.getElem?_map,List.getElem?_eq_getElem hi,
      Nat.mod_eq_of_lt hi,not_le_of_gt hi,hs,ht,hq,ho] <;> rfl

private theorem ba_forIn (lanes : List BusAddsubLane) (L : ℕ)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length) (s : BASState) :
    forIn xs s (baActualStep lanes L) = .ok (xs.foldl (fun s i => baDrawStep lanes L i s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, ba_step_eq lanes L i (hxs i (by simp)) s]
    simpa [List.foldl_cons,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun j hj => hxs j (by simp [hj])) (baDrawStep lanes L i s)

private theorem ba_fold (lanes : List BusAddsubLane) (L : ℕ) (xs : List ℕ)
    (blocks : List (BA × Prim)) (wires : List (Wire BA))
    (a : Option Arith) (q : Option Quant) (o : Option Ovf) (sb : Option Bool) :
    ∃ a' q' o' sb', xs.foldl (fun s i => baDrawStep lanes L i s) (blocks,wires,a,q,o,sb) =
      (blocks ++ xs.map (fun i => (.addsub (i+1),(busAddsubAt lanes i).primitive L)),
       wires ++ xs.flatMap (fun i => [⟨.aDebus,i+1,.addsub (i+1),1⟩,
                                     ⟨.bDebus,i+1,.addsub (i+1),2⟩]), a',q',o',sb') := by
  induction xs generalizing blocks wires a q o sb with
  | nil => exact ⟨a,q,o,sb, by simp⟩
  | cons i xs ih =>
    let l := busAddsubAt lanes i
    obtain ⟨a',q',o',sb',ho⟩ := ih
      (blocks ++ [(.addsub (i+1),l.primitive L)])
      (wires ++ [⟨.aDebus,i+1,.addsub (i+1),1⟩,⟨.bDebus,i+1,.addsub (i+1),2⟩])
      (some l.arith) (some l.quant.mode) (some l.overflow) (some l.subtract)
    refine ⟨a',q',o',sb', ?_⟩
    simpa [baDrawStep,l,List.append_assoc] using ho


private def baASplit (lanes : List BusAddsubLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.a.width : ℤ))) (lanes.map (·.a.bp))
    (lanes.map (fun l => if l.a.signed then 1 else 0)) bracketNum
private def baBSplit (lanes : List BusAddsubLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.b.width : ℤ))) (lanes.map (·.b.bp))
    (lanes.map (fun l => if l.b.signed then 1 else 0)) bracketNum
private theorem baASplit_eq (lanes : List BusAddsubLane) :
    baASplit lanes = busAddsubSplit (busAddsubInputsA lanes) := by
  simp [baASplit,busAddsubSplit,busAddsubInputsA,List.map_map,Function.comp_def]
private theorem baBSplit_eq (lanes : List BusAddsubLane) :
    baBSplit lanes = busAddsubSplit (busAddsubInputsB lanes) := by
  simp [baBSplit,busAddsubSplit,busAddsubInputsB,List.map_map,Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem busAddsub_generate (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busAddsub (busAddsubParams lanes L m) = .ok (busAddsubDrawing lanes L m) := by
  have hnz := ba_width_nonzero lanes hv
  have he : ([lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,
    lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,lanes.length] : List ℕ).eraseDups =
      [lanes.length] := by simp [List.eraseDups_cons]
  have hr (f : BusAddsubLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have h12 : ¬ ((1 : ℕ) > 2) := by decide
  have hne12 : ¬ ((1 : ℕ) = 2) := by decide
  cases m <;>
    simp only [busAddsub, busAddsubParams, Bool.false_eq_true, ↓reduceIte,
      hnz.1, hnz.2, List.length_map, or_false, List.cons_append,
      List.nil_append, he, List.mergeSort_singleton, List.length_singleton, h12, hne12,
      false_and, Nat.lt_irrefl, List.foldl_cons, List.foldl_nil, Nat.zero_max, max_self,
      Nat.mod_self, Nat.div_self hn, Nat.ne_of_gt hn, ne_eq, not_true_eq_false,
      List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil, hr]
  case false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),
           (.aDebus,baASplit lanes),
           (.bDebus,baBSplit lanes)],
          [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩],none,none,none,none) : BASState)
        (baActualStep lanes L)
      _) = _
    rw [ba_forIn lanes L (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,s,hf⟩ := ba_fold lanes L (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.aDebus,baASplit lanes),(.bDebus,baBSplit lanes)]
      [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] none none none none
    rw [hf, ← busAddsubDrawing_clean lanes L false]
    simp [Bind.bind,Except.bind,pure,Except.pure,busAddsubDrawing,baASplit_eq,baBSplit_eq,
      List.append_assoc]
    all_goals rfl
  case true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),
           (.aDebus,baASplit lanes),(.bDebus,baBSplit lanes)],
          [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩],none,none,none,none) : BASState)
        (baActualStep lanes L)
      _) = _
    rw [ba_forIn lanes L (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,s,hf⟩ := ba_fold lanes L (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.aDebus,baASplit lanes),(.bDebus,baBSplit lanes)]
      [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] none none none none
    rw [hf, ← busAddsubDrawing_clean lanes L true]
    simp [Bind.bind,Except.bind,pure,Except.pure,busAddsubDrawing,baASplit_eq,baBSplit_eq,
      List.append_assoc]
    all_goals rfl

end Casper.Blocks
